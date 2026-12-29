#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
#
# Complete read-only clean-room verification pipeline for pesplib-railway-bounds v1.0.0:
#   0. Pre-run MANIFEST.sha256 LF-only framing, canonical sorting, O_NONBLOCK|O_NOFOLLOW
#      exact regular-file & directory inventory, safe permissions, optional
#      EXPECTED_MANIFEST_SHA256 anchor, and strict SHA-256 verification.
#   1. Layer 1: Pure Zero-Mathlib Lean 4.36.0 across 3 independent proof kernels in 4 runs
#               (lake --wfail build, leanchecker --fresh, nanoda_bin, con-ron --verified --jobs=2),
#               no axioms outside {propext, Quot.sound} (ZERO Classical.choice), pinned in lean/tools.tsv.
#   2. Upstream PESPlib Raw Instance Acquisition & Hash Verification:
#               Uses $PESPLIB_DATA_DIR if provided and hash-verified, otherwise fetches official
#               set-01/02/03 tarballs into a temporary directory and verifies all 3 tarball SHA-256s
#               and all 22 raw instance SHA-256s against data/pesplib_instances.tsv.
#   3. Layer 2: Dual Independent Solver-Free Exact Verifiers on all 22 raw PESPlib instances:
#               (a) C++20 -O3 == C++20 ASan/UBSan == receipts/verify_cpp_receipt.json
#               (b) Isolated Python -I -S -B == Python -I -S -O -B == receipts/verify_py_receipt.json
#               (c) Cross-verifier exact 22-instance byte-for-byte payload parity
#   4. Layer 3: 52-control Adversarial Tamper, Zero-Assert/Zero-Pickle, & Paper/PDF Hygiene Suite
#               (run under BOTH python3 -I -S -B and python3 -I -S -O -B)
#   5. Layer 4: 2/2 bit-exact deterministic Tectonic PDF reproducibility & 0-warning/0-bad-box check
#   6. Post-run MANIFEST.sha256 inventory & INIT==FINAL immutability check.
set -euo pipefail

export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-2}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export PYTHONDONTWRITEBYTECODE=1

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"

if [ -n "${PYTHON_BIN:-}" ] && [ -x "$PYTHON_BIN" ]; then
  PY="$PYTHON_BIN"
elif [ -x "$HOME/.local/bin/python3" ]; then
  PY="$HOME/.local/bin/python3"
else
  PY="$(command -v python3)"
fi

resolve_cxx() {
  if [ -n "${CXX_BIN:-}" ] && [ -x "$CXX_BIN" ]; then
    echo "$CXX_BIN"
    return 0
  fi
  if command -v clang++ >/dev/null 2>&1; then
    command -v clang++
    return 0
  fi
  if command -v g++ >/dev/null 2>&1; then
    command -v g++
    return 0
  fi
  echo "ERROR: Could not locate C++20 compiler (clang++ or g++)." >&2
  exit 1
}

resolve_tectonic() {
  if [ -n "${TECTONIC_BIN:-}" ] && [ -x "$TECTONIC_BIN" ]; then
    echo "$TECTONIC_BIN"
    return 0
  fi
  if command -v tectonic >/dev/null 2>&1; then
    command -v tectonic
    return 0
  fi
  if [ -x "$HOME/.local/bin/tectonic" ]; then
    echo "$HOME/.local/bin/tectonic"
    return 0
  fi
  echo "ERROR: Could not locate tectonic binary." >&2
  exit 1
}

CXX="$(resolve_cxx)"
TECTONIC="$(resolve_tectonic)"

verify_manifest_and_inventory() {
  local target_root="$1"
  "$PY" -I -S -O -B - "$target_root" << 'PYEOF'
import hashlib, os, pathlib, re, stat, sys

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def check_safe_mode(st_mode, path_obj, is_dir):
    perm = stat.S_IMODE(st_mode)
    require((perm & 0o7002) == 0,
            f"Unsafe world-writable or special mode ({oct(perm)}) on {path_obj}")
    if is_dir:
        require((perm & 0o500) == 0o500, f"Directory lacks owner r/x bits: {path_obj}")
    else:
        require((perm & 0o400) == 0o400, f"File lacks owner r bit: {path_obj}")

def read_regular(path_obj):
    lst = os.lstat(path_obj)
    require(stat.S_ISREG(lst.st_mode) and not stat.S_ISLNK(lst.st_mode),
            f"Not a regular non-symlink file: {path_obj}")
    check_safe_mode(lst.st_mode, path_obj, is_dir=False)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), f"Opened fd is not regular file: {path_obj}")
        chunks = []
        while True:
            ch = os.read(fd, 65536)
            if not ch:
                break
            chunks.append(ch)
        return b"".join(chunks), st.st_size
    finally:
        os.close(fd)

lexical_root = os.path.normpath(os.path.abspath(sys.argv[1]))
rst = os.lstat(lexical_root)
require(stat.S_ISDIR(rst.st_mode) and not stat.S_ISLNK(rst.st_mode),
        f"Target root is not a real non-symlink directory: {lexical_root}")
check_safe_mode(rst.st_mode, lexical_root, is_dir=True)
root = pathlib.Path(lexical_root)

mpath = root / "MANIFEST.sha256"
mbytes, msize = read_regular(mpath)
msha = hashlib.sha256(mbytes).hexdigest()

anchor = os.environ.get("EXPECTED_MANIFEST_SHA256")
if anchor is not None:
    require(re.fullmatch(r"[0-9a-f]{64}", anchor) is not None,
            f"Malformed EXPECTED_MANIFEST_SHA256: {anchor!r}")
    require(msha == anchor, f"MANIFEST.sha256 anchor mismatch: {msha} != {anchor}")

require(len(mbytes) > 0, "Empty MANIFEST.sha256")
require(b"\r" not in mbytes, "CR character forbidden in MANIFEST.sha256")
require(mbytes.endswith(b"\n"), "MANIFEST.sha256 must be LF-terminated")

mtext = mbytes.decode("utf-8")
lines = mtext[:-1].split("\n")
pat = re.compile(r"^([0-9a-f]{64})  ([^\x00-\x1f\x7f]+)$")
listed = []
expected = {}
expected_dirs = set()
for i, ln in enumerate(lines, 1):
    m = pat.match(ln)
    require(m is not None, f"Malformed MANIFEST.sha256 line {i}: {ln!r}")
    dig, rel = m.group(1), m.group(2)
    require(not rel.startswith("/") and not rel.endswith("/") and "//" not in rel,
            f"Unsafe path in MANIFEST.sha256 line {i}: {rel!r}")
    parts = pathlib.PurePosixPath(rel).parts
    require(len(parts) > 0 and all(c not in (".", "..", "-") and not c.startswith("-") for c in parts),
            f"Unsafe path component in MANIFEST.sha256 line {i}: {rel!r}")
    require(rel != "MANIFEST.sha256", "MANIFEST.sha256 must not list itself")
    require(rel not in expected, f"Duplicate MANIFEST.sha256 entry: {rel!r}")
    listed.append(rel)
    expected[rel] = dig
    for k in range(1, len(parts)):
        expected_dirs.add("/".join(parts[:k]))

require(listed == sorted(listed), "MANIFEST.sha256 is not canonically sorted")

actual = []
actual_dirs = set()
total_bytes = msize
for dp, dn, fn in os.walk(root, followlinks=False):
    dp_p = pathlib.Path(dp)
    if dp_p == root and ".git" in dn:
        dn.remove(".git")
    for d in list(dn):
        fd = dp_p / d
        dst = os.lstat(fd)
        require(stat.S_ISDIR(dst.st_mode) and not stat.S_ISLNK(dst.st_mode), f"Symlink dir: {fd}")
        check_safe_mode(dst.st_mode, fd, is_dir=True)
        actual_dirs.add(fd.relative_to(root).as_posix())
    for f in fn:
        ff = dp_p / f
        fst = os.lstat(ff)
        require(stat.S_ISREG(fst.st_mode) and not stat.S_ISLNK(fst.st_mode), f"Non-regular file: {ff}")
        check_safe_mode(fst.st_mode, ff, is_dir=False)
        rel = ff.relative_to(root).as_posix()
        if rel == "MANIFEST.sha256":
            continue
        actual.append(rel)
        total_bytes += fst.st_size

require(total_bytes < 25_000_000, f"Release bundle exceeds 25 MB safety cap: {total_bytes} bytes")
unexp_dirs = sorted(actual_dirs - expected_dirs)
require(not unexp_dirs, f"Unexpected empty/unlisted directories: {unexp_dirs}")
actual.sort()
require(listed == actual, f"Inventory mismatch: extra={sorted(set(actual)-set(listed))} missing={sorted(set(listed)-set(actual))}")

for rel in listed:
    raw, _ = read_regular(root / rel)
    got = hashlib.sha256(raw).hexdigest()
    require(got == expected[rel], f"SHA-256 mismatch on {rel}: got {got}, expected {expected[rel]}")

print(f"MANIFEST_OK: {len(listed)} files, {total_bytes} bytes, manifest_sha256={msha}")
PYEOF
}

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/pesplib_verify_all.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== [0/6] Pre-run MANIFEST.sha256 & inventory integrity ==="
INIT_MANIFEST="$(verify_manifest_and_inventory "$ROOT")"
echo "$INIT_MANIFEST"

echo "=== [1/6] Layer 1 — Pure Lean 4.36.0 across 3 kernels in 4 runs ==="
PYTHON_BIN="$PY" "$ROOT/lean/verify_lean.sh"

echo "=== [2/6] Upstream PESPlib raw instance hash verification (zero redistribution) ==="
if [ -n "${PESPLIB_DATA_DIR:-}" ]; then
  RAW_DATA="$PESPLIB_DATA_DIR"
  "$PY" -I -S -O -B "$ROOT/scripts/fetch_pesplib.py" --verify-only "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA"
else
  RAW_DATA="$TMP_DIR/pesplib_raw"
  "$PY" -I -S -O -B "$ROOT/scripts/fetch_pesplib.py" "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA"
fi

echo "=== [3/6] Layer 2 — Dual Independent Solver-Free Exact Verifiers (22/22 instances) ==="
CPP_O3="$TMP_DIR/verify_pesplib_cpp_o3"
CPP_SAN="$TMP_DIR/verify_pesplib_cpp_san"
"$CXX" -std=c++20 -O3 -Wall -Wextra -Werror "$ROOT/verifiers/verify_pesplib_cpp.cpp" -lz -o "$CPP_O3"
"$CXX" -std=c++20 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer -Wall -Wextra -Werror \
  "$ROOT/verifiers/verify_pesplib_cpp.cpp" -lz -o "$CPP_SAN"

"$CPP_O3"  --batch "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA" "$ROOT/certs" --out "$TMP_DIR/cpp_o3_receipt.json"
"$CPP_SAN" --batch "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA" "$ROOT/certs" --out "$TMP_DIR/cpp_san_receipt.json"
cmp -s "$TMP_DIR/cpp_o3_receipt.json" "$TMP_DIR/cpp_san_receipt.json"
cmp -s "$TMP_DIR/cpp_o3_receipt.json" "$ROOT/receipts/verify_cpp_receipt.json"
echo "CPP20_PARITY_OK: -O3 == ASan/UBSan == receipts/verify_cpp_receipt.json (byte-identical)"

"$PY" -I -S -B    "$ROOT/verifiers/verify_pesplib_py.py" --batch "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA" "$ROOT/certs" --out "$TMP_DIR/py_b_receipt.json"
"$PY" -I -S -O -B "$ROOT/verifiers/verify_pesplib_py.py" --batch "$ROOT/data/pesplib_instances.tsv" "$RAW_DATA" "$ROOT/certs" --out "$TMP_DIR/py_ob_receipt.json"
cmp -s "$TMP_DIR/py_b_receipt.json" "$TMP_DIR/py_ob_receipt.json"
cmp -s "$TMP_DIR/py_b_receipt.json" "$ROOT/receipts/verify_py_receipt.json"
echo "PYTHON_PARITY_OK: -I -S -B == -I -S -O -B == receipts/verify_py_receipt.json (byte-identical)"

"$PY" -I -S -O -B - "$TMP_DIR/cpp_o3_receipt.json" "$TMP_DIR/py_b_receipt.json" << 'PYPAR'
import json, sys
c = json.load(open(sys.argv[1], encoding="utf-8"))
p = json.load(open(sys.argv[2], encoding="utf-8"))
if c["results"] != p["results"] or len(c["results"]) != 22:
    raise RuntimeError("Cross-verifier mismatch between C++20 and Python receipts!")
print("CROSS_VERIFIER_EXACT_PARITY_OK: C++20 and Python stdlib agree 100% identically on all 22/22 instances.")
PYPAR

echo "=== [4/6] Layer 3 — 52-Control Adversarial Tamper & Hygiene Suite (-B and -O -B) ==="
CXX_BIN="$CXX" "$PY" -I -S -B    "$ROOT/audit/run_tamper_suite.py" "$ROOT" "$RAW_DATA" "$CPP_O3" "$CPP_SAN" "$PY"
CXX_BIN="$CXX" "$PY" -I -S -O -B "$ROOT/audit/run_tamper_suite.py" "$ROOT" "$RAW_DATA" "$CPP_O3" "$CPP_SAN" "$PY"

echo "=== [5/6] Layer 4 — 2/2 Bit-Exact Deterministic Tectonic PDF Reproducibility ==="
PDF1_DIR="$TMP_DIR/pdf1"
PDF2_DIR="$TMP_DIR/pdf2"
mkdir -p "$PDF1_DIR" "$PDF2_DIR"
cp "$ROOT/paper/pesplib_railway_bounds.tex" "$PDF1_DIR/"
cp "$ROOT/paper/pesplib_railway_bounds.tex" "$PDF2_DIR/"

TZ=UTC SOURCE_DATE_EPOCH=1700000000 "$TECTONIC" -X compile --keep-logs "$PDF1_DIR/pesplib_railway_bounds.tex" > "$TMP_DIR/tec1.log" 2>&1
TZ=UTC SOURCE_DATE_EPOCH=1700000000 "$TECTONIC" -X compile --keep-logs "$PDF2_DIR/pesplib_railway_bounds.tex" > "$TMP_DIR/tec2.log" 2>&1

cmp -s "$PDF1_DIR/pesplib_railway_bounds.pdf" "$PDF2_DIR/pesplib_railway_bounds.pdf"
cmp -s "$PDF1_DIR/pesplib_railway_bounds.pdf" "$ROOT/paper/pesplib_railway_bounds.pdf"

"$PY" -I -S -O -B - "$PDF1_DIR/pesplib_railway_bounds.log" "$TMP_DIR/tec1.log" "$PDF2_DIR/pesplib_railway_bounds.log" "$TMP_DIR/tec2.log" << 'PYTEX'
import re, sys
bad_pats = [
    r"LaTeX Warning:",
    r"Package .* Warning:",
    r"Missing character:",
    r"Overfull \\hbox",
    r"Underfull \\hbox",
    r"Overfull \\vbox",
    r"Underfull \\vbox",
    r"warning:",
]
for log_path in sys.argv[1:]:
    txt = open(log_path, encoding="utf-8", errors="ignore").read()
    for pat in bad_pats:
        m = re.search(pat, txt, flags=re.I)
        if m:
            raise RuntimeError(f"TeX/Tectonic warning, missing char, or bad box in {log_path} matched {pat!r}: {m.group(0)!r}")
print("TECTONIC_PDF_OK: 2/2 bit-exact deterministic match with shipped PDF, 0 warnings, 0 missing chars, 0 bad boxes (both builds scanned).")
PYTEX

echo "=== [6/6] Post-run MANIFEST.sha256 & INIT==FINAL immutability ==="
FINAL_MANIFEST="$(verify_manifest_and_inventory "$ROOT")"
echo "$FINAL_MANIFEST"
if [ "$INIT_MANIFEST" != "$FINAL_MANIFEST" ]; then
  echo "ERROR: Release tree mutated during verification!" >&2
  exit 1
fi
echo "=== ALL 6 LAYERS PASSED (EXIT=0, ZERO MUTATIONS) ==="
