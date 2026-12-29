#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Read-only Layer 1 Lean 4.36.0 verifier across 3 independent proof kernels in 4 runs:
#   Run 1: lake --wfail build PESPLibCert
#   Gate 2: Strict #print axioms check (all 9 theorems <= {propext, Quot.sound}, ZERO Classical.choice)
#   Platform: macOS arm64 (Apple Silicon) binaries pinned by SHA-256 in tools.tsv (override via LEAN_TOOLCHAIN_BIN)
#   Run 2: leanchecker --fresh -v PESPLibCert
#   Run 3: nanoda_bin (independent Rust kernel, permitted_axioms = [propext, Quot.sound])
#   Run 4: con-ron --verified --jobs=2 (independent verified Rust kernel)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
BUNDLE_ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
PYTHON_BIN="${PYTHON_BIN:-python3}"

export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-2}"

resolve_toolchain() {
  if [ -n "${LEAN_TOOLCHAIN_BIN:-}" ] && [ -x "$LEAN_TOOLCHAIN_BIN/lean" ]; then
    echo "$LEAN_TOOLCHAIN_BIN"
    return 0
  fi
  local tc="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
  if [ -x "$tc/lean" ]; then
    echo "$tc"
    return 0
  fi
  echo "ERROR: Could not locate Lean 4.36.0 toolchain bin directory." >&2
  exit 1
}

TOOLCHAIN="$(resolve_toolchain)"

echo "=== [0/5] Pinned tools.tsv verification & source hygiene scan ==="
"$PYTHON_BIN" -I -S -O -B - "$SCRIPT_DIR/tools.tsv" "$TOOLCHAIN" "$SCRIPT_DIR" << 'PYHYG'
import hashlib, os, re, sys

tools_tsv, tc_dir, lean_dir = sys.argv[1], sys.argv[2], sys.argv[3]
lines = [ln.strip() for ln in open(tools_tsv, "r", encoding="utf-8") if ln.strip()]
if len(lines) < 7 or lines[0] != "tool\tversion\tsha256\tupstream":
    raise RuntimeError(f"Malformed tools.tsv header or row count: {len(lines)}")
required_bins = {"lean", "lake", "leanchecker", "leanexport", "nanoda_bin", "con-ron"}
seen_bins = set()
for ln in lines[1:]:
    tool, ver, expected_sha, upstream = ln.split("\t")
    seen_bins.add(tool)
    p = os.path.join(tc_dir, tool)
    if not os.path.isfile(p) or not os.access(p, os.X_OK):
        raise RuntimeError(f"Missing required executable tool: {p}")
    actual_sha = hashlib.sha256(open(p, "rb").read()).hexdigest()
    if actual_sha != expected_sha:
        raise RuntimeError(f"tools.tsv SHA-256 mismatch for {tool}: got {actual_sha}, expected {expected_sha}")
if seen_bins != required_bins:
    raise RuntimeError(f"tools.tsv tool set mismatch: {seen_bins} != {required_bins}")

# Source hygiene scan across all .lean files
forbidden = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\baxiom\b"), "custom axiom"),
    (re.compile(r"\bFloat\b"), "Float"),
    (re.compile(r"\bimport\s+Mathlib\b"), "Mathlib import"),
    (re.compile(r"\bClassical\b"), "Classical reference"),
]
lean_files = []
for dp, dn, fn in os.walk(lean_dir):
    if ".lake" in dn:
        dn.remove(".lake")
    for f in sorted(fn):
        if f.endswith(".lean"):
            lean_files.append(os.path.join(dp, f))
if len(lean_files) < 7:
    raise RuntimeError(f"Expected >= 7 Lean files, got {len(lean_files)}")
for lf in lean_files:
    raw = open(lf, "r", encoding="utf-8").read()
    # Strip block comments /- ... -/ and line comments -- ...
    cleaned = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    cleaned = re.sub(r"--[^\n]*", "", cleaned)
    for pat, label in forbidden:
        if pat.search(cleaned):
            raise RuntimeError(f"Forbidden token ({label}) in {lf}")
print(f"HYGIENE_AND_TOOLS_OK: {len(seen_bins)} tools verified via SHA-256, {len(lean_files)} Lean files clean.")
PYHYG

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/pesplib_lean_verify.XXXXXX")"
trap 'rm -rf "$TMP_WORK"' EXIT

# Copy Lean source tree to temp workdir so release tree remains 100% read-only
WORK="$TMP_WORK/lean_work"
OUT="$TMP_WORK/logs"
mkdir -p "$WORK" "$OUT"
(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_before.sha256"
cp -R "$SCRIPT_DIR/PESPLibCert" "$WORK/"
cp "$SCRIPT_DIR/PESPLibCert.lean" "$SCRIPT_DIR/CheckAxioms.lean" "$SCRIPT_DIR/lakefile.toml" "$SCRIPT_DIR/lake-manifest.json" "$SCRIPT_DIR/lean-toolchain" "$WORK/"

echo "=== [1/5] Run 1 — lake --wfail build PESPLibCert ==="
(cd "$WORK" && "$TOOLCHAIN/lake" --wfail build PESPLibCert) 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_WFAIL_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/5] Strict axiom allowlist (<= {propext, Quot.sound}, ZERO Classical.choice) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" CheckAxioms.lean) 2>&1 | tee "$OUT/axioms.log"
"$PYTHON_BIN" -I -S -O -B "$BUNDLE_ROOT/verifiers/check_axioms_output.py" "$OUT/axioms.log"
echo "GATE_2_AXIOMS_STRICT: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/5] Run 2 — Fresh official Lean 4.36.0 kernel replay (leanchecker --fresh) ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v PESPLibCert) 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS" | tee -a "$OUT/summary.log"

TARGETS=(
  PESPLibCert.circulation_mod_T
  PESPLibCert.flip_ineq_sound
  PESPLibCert.box_term_le
  PESPLibCert.exact_dual_bound
  PESPLibCert.checkCut_sound
  PESPLibCert.verifyCert_sound
  PESPLibCert.concrete_slice_feasible
  PESPLibCert.concrete_cert_checks
  PESPLibCert.concrete_slice_lower_bound
)

echo "=== Exporting declarations via leanexport & checking Name-tuple coverage ==="
(cd "$WORK" && "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" PESPLibCert -- "${TARGETS[@]}") > "$TMP_WORK/pesplib_cert.ndjson"
"$PYTHON_BIN" -I -S -O -B "$BUNDLE_ROOT/verifiers/check_ndjson_export.py" "$TMP_WORK/pesplib_cert.ndjson" "${TARGETS[@]}" | tee "$OUT/ndjson_check.log"

echo "=== [4/5] Run 3 — Independent Rust kernel (nanoda_bin, ZERO Classical.choice) ==="
cat > "$TMP_WORK/nanoda.json" <<JSONEOF
{
  "export_file_path": "$TMP_WORK/pesplib_cert.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSONEOF
"$TOOLCHAIN/nanoda_bin" "$TMP_WORK/nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
grep -q "with no errors" "$OUT/nanoda.log" || { echo "ERROR: nanoda_bin did not report zero errors" >&2; exit 1; }
echo "GATE_4_NANODA_RUST_KERNEL: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/5] Run 4 — Independent verified Rust kernel (con-ron --verified --jobs=2) ==="
"$TOOLCHAIN/con-ron" --verified --jobs=2 "$TMP_WORK/pesplib_cert.ndjson" 2>&1 | tee "$OUT/con_ron.log"
grep -q "accepted .* declarations (--verified)" "$OUT/con_ron.log" || { echo "ERROR: con-ron --verified did not accept declarations" >&2; exit 1; }
echo "GATE_5_CON_RON_VERIFIED_KERNEL: PASS" | tee -a "$OUT/summary.log"

# Verify exact declaration count consistency across leanexport, nanoda_bin, and con-ron
"$PYTHON_BIN" -I -S -O -B - "$OUT/ndjson_check.log" "$OUT/nanoda.log" "$OUT/con_ron.log" << 'PYCNT'
import re, sys
nd = open(sys.argv[1], encoding="utf-8").read()
na = open(sys.argv[2], encoding="utf-8").read()
cr = open(sys.argv[3], encoding="utf-8").read()
m_nd = re.search(r"unique_decls=(\d+), top_level=(\d+), ctors=(\d+), recs=(\d+), quots=(\d+)", nd)
m_na = re.search(r"Checked\s+(\d+)\s+declarations", na)
m_cr = re.search(r"accepted\s+(\d+)\s+declarations", cr)
if not (m_nd and m_na and m_cr):
    raise RuntimeError(f"KERNEL_COUNT_PARSE_ERROR: nd={nd!r} na={na!r} cr={cr!r}")
u_decls, top_lvl, ctors, recs, quots = map(int, m_nd.groups())
n_na = int(m_na.group(1))
n_cr = int(m_cr.group(1))
if n_na != u_decls:
    raise RuntimeError(f"nanoda count mismatch: {n_na} != {u_decls}")
if n_cr != top_lvl:
    raise RuntimeError(f"con-ron count mismatch: {n_cr} != {top_lvl}")
if n_na - n_cr != ctors + recs + quots:
    raise RuntimeError(f"kernel count decomposition mismatch: {n_na}-{n_cr} != {ctors}+{recs}+{quots}")
print(f"KERNEL_COUNT_OK: nanoda={n_na}, con-ron={n_cr}, diff={n_na-n_cr} == ctors({ctors})+recs({recs})+quots({quots})")
PYCNT

(cd "$SCRIPT_DIR" && find . -maxdepth 4 -not -path './.lake/*' -not -path './.lake' -type f | LC_ALL=C sort | xargs shasum -a 256) > "$TMP_WORK/src_after.sha256"
cmp -s "$TMP_WORK/src_before.sha256" "$TMP_WORK/src_after.sha256" || { echo "ERROR: Lean source tree was mutated during verification!" >&2; exit 1; }
echo "POST_CHECK_LEAN_TREE_IMMUTABLE: PASS"
echo "=== ALL 3 INDEPENDENT LEAN KERNELS ACROSS 4 RUNS PASSED ==="
