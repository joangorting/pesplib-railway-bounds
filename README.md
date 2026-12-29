# `pesplib-railway-bounds` v1.0.0

**Exact, Solver-Free Dual Lower-Bound Certificates and Pure Lean 4.36.0 Verification for All 22 Official PESPlib Railway & Bus Timetabling Benchmarks**

- **Version:** `1.0.0`
- **Author:** Anders Houlberg (`anders@ainders.dk`, ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))
- **License:** MIT (see `LICENSE`; upstream PESPlib raw instances are **not** redistributed—they are fetched and SHA-256 verified directly from TimPassLib via `scripts/fetch_pesplib.py` against `data/pesplib_instances.tsv`).

---

## Summary of Results (All 22 Official PESPlib Instances)

Across all 22 PESPlib instances (`BL1`–`BL4`, `R1L1`–`R4L4`, `R1L1v`, `R4L4v`), this release provides **22/22 exact, solver-free rational dual lower-bound certificates** (`109,258` exact flip cuts, `3,411,333` nonzeros, `71,957` flipped arc terms, `92` multi-cycle `|gamma|=2` terms).

Compared against the **maximum published dual bound from all inspected published literature as of 29 December 2026** (see `PRIOR_ART.md`, including direct inspection of Masing 2025 Table 8.2 in the DNB archival PDF `https://d-nb.info/1402926596/34`, which reproduces the 14 `MLE23` bounds and adds no stronger full-instance PESPlib dual bounds), our exact certificates **improve all 22 of the 22 published dual bounds (`22/22`)**—all four bus instances (`BL1`–`BL4`, by `+12.40%` to `+13.93%`), all sixteen railway instances (`R1L1`–`R4L4`, by `+1.16%` to `+16.87%`), and both vehicle-augmented railway instances (`R1L1v` by `+5.21%` and `R4L4v` by `+11.36%`)—relative to 4–24 hour published floating-point MIP and split-closure bounds (`R1L1` = 24 h in Lindner–Liebchen–Masing 2021; `R4L4` = 12 h in Lindner–Liebchen 2020; `R1L2`–`R4L3` = 6 h in Masing–Lindner–Ebert 2023; `BL1`–`BL4` and `R4L4v` = 4 h in Lindner–Masing 2025). Optimality gaps to the best known primal incumbents remain `22.04%`–`41.52%`; none of the 22 instances is closed to optimality.

| Instance | Events | Activities | Cuts | CPU LB | Certified LB | Best Published LB | Source | Delta | Primal Gap | Status |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|---|
| `BL1` | 2,688 | 7,985 | 1,919 | 4,584,103 | **4,780,172** | 4,252,778 | LM25 | +12.40% | 22.07% | **New Record** |
| `BL2` | 2,606 | 7,485 | 1,850 | 4,699,778 | **4,898,308** | 4,299,517 | LM25 | +13.93% | 22.04% | **New Record** |
| `BL3` | 3,044 | 9,308 | 2,081 | 4,624,797 | **4,870,910** | 4,290,946 | LM25 | +13.52% | 23.14% | **New Record** |
| `BL4` | 3,816 | 13,499 | 2,203 | 4,276,440 | **4,434,121** | 3,923,974 | LM25 | +13.00% | 23.22% | **New Record** |
| `R1L1` | 3,664 | 6,385 | 3,339 | 20,957,867 | **21,144,554** | 20,901,883 | LLM21 | +1.16% | 29.10% | **New Record** |
| `R1L2` | 3,668 | 6,543 | 3,457 | 20,819,286 | **21,000,219** | 19,886,799 | MLE23 | +5.60% | 30.13% | **New Record** |
| `R1L3` | 4,184 | 7,031 | 3,386 | 20,001,361 | **20,129,029** | 19,323,821 | MLE23 | +4.17% | 28.97% | **New Record** |
| `R1L4` | 4,760 | 8,528 | 4,324 | 17,155,070 | **18,125,807** | 17,283,850 | MLE23 | +4.87% | 29.96% | **New Record** |
| `R2L1` | 4,156 | 7,361 | 3,741 | 26,343,224 | **26,926,527** | 25,929,643 | MLE23 | +3.84% | 32.59% | **New Record** |
| `R2L2` | 4,204 | 7,563 | 3,890 | 25,593,571 | **26,532,179** | 25,642,692 | MLE23 | +3.47% | 31.59% | **New Record** |
| `R2L3` | 5,048 | 8,286 | 3,739 | 24,191,771 | **24,829,519** | 23,941,492 | MLE23 | +3.71% | 32.47% | **New Record** |
| `R2L4` | 7,660 | 13,173 | 6,209 | 17,314,526 | **21,194,998** | 19,793,447 | MLE23 | +7.08% | 32.71% | **New Record** |
| `R3L1` | 4,516 | 9,145 | 5,350 | 24,142,223 | **28,228,910** | 26,825,864 | MLE23 | +5.23% | 32.93% | **New Record** |
| `R3L2` | 4,452 | 9,251 | 5,534 | 24,069,514 | **28,757,424** | 27,178,406 | MLE23 | +5.81% | 33.56% | **New Record** |
| `R3L3` | 5,724 | 11,169 | 6,133 | 19,700,899 | **24,674,489** | 23,007,043 | MLE23 | +7.25% | 34.47% | **New Record** |
| `R3L4` | 8,180 | 15,657 | 8,250 | 15,666,294 | **20,373,691** | 17,432,725 | MLE23 | +16.87% | 35.43% | **New Record** |
| `R4L1` | 4,932 | 10,262 | 6,071 | 25,899,072 | **30,925,087** | 29,174,444 | MLE23 | +6.00% | 33.27% | **New Record** |
| `R4L2` | 5,048 | 10,735 | 6,392 | 25,162,397 | **30,327,744** | 28,664,399 | MLE23 | +5.80% | 34.16% | **New Record** |
| `R4L3` | 6,368 | 13,238 | 7,679 | 21,454,890 | **27,102,495** | 24,293,621 | MLE23 | +11.56% | 37.33% | **New Record** |
| `R4L4` | 8,384 | 17,754 | 10,103 | 15,928,380 | **20,934,844** | 17,961,400 | LL20 | +16.55% | 41.52% | **New Record** |
| `R1L1v` | 3,664 | 6,495 | 3,310 | 30,304,908 | **31,164,614** | 29,620,775 | PESP21 | +5.21% | 26.48% | **New Record** |
| `R4L4v` | 8,384 | 18,020 | 10,298 | 30,385,278 | **42,661,486** | 38,307,814 | LM25 | +11.36% | 29.01% | **New Record** |

*Sources:* `LM25` = Lindner & Masing (*Mathematical Programming*, 2025, 4 h runs); `MLE23` = Masing, Lindner & Ebert (*OR Forum* 2023 / ZIB-Report 23-05, 6 h runs); `LLM21` = Lindner, Liebchen & Masing (ATMOS 2021, 24 h run for `R1L1`); `LL20` = Lindner & Liebchen (ATMOS 2020, 12 h run for `R4L4`); `PESP21` = PESPlib web table (Lindner, Liebchen & Masing entry, 06/07/2021; cited as Goerigk 2022 in Lindner–Masing 2025).

---

## Offline Generation Scope, Combined GPU-Feedback Pipeline & Ablation

- **Verification Bundle vs. Offline Generator:** This repository ships the complete clean-room verification pipeline, exact certificates (`certs/`, `8.3 MB` / `8,292,870` bytes), receipts, pure Lean 4.36.0 soundness formalization, and exploratory ablation data (`data/ablation_results.json`). The offline C++20 separator (`flipsep_v2`/`flipsep_v3`) and Colab GPU scripts used to discover cut pools are not bundled; no certified bound depends on trusting the generator or any floating-point LP/MIP solver.
- **Combined GPU-Feedback + Polishing Attribution:** Relative to the 4–6 minute CPU-only cutting-plane baseline (`CPU LB` column above), our iterative GPU-feedback cutting-plane pipeline (`cupdlpx 0.4.1` on a single Colab Tesla T4 paired with C++20 `flipsep_v3` separation, Kelley/EMA stabilization, active-set pruning, and periodic master-pool re-pricing: `54.6` wall minutes total across all 22 instances, `1.21` Colab compute units, verified `0.00/hr` upon shutdown) plus exact HiGHS dual-simplex polishing (`8.8` CPU minutes) raises certified bounds across all 22 instances by `+127,668` (`+0.64%`, `R1L3`) to `+12,276,208` (`+40.40%`, `R4L4v`). These deltas measure the combined iterative GPU-feedback and simplex-polishing pipeline rather than an isolated LP-solver swap.
- **Exploratory 60 s CPU Ablation (`data/ablation_results.json`):** Single-seed exploratory comparison on two instances (`BL1` and `R1L1`, one 60 s wall-clock run per mode, 2 HiGHS threads). Mode `m1` (multi-tree + 2-cycle XOR) improves over single-MST (`m0`) by `+13.8%` on `BL1` and `+7.4%` on `R1L1`, while full v2 (`m15`) differs from `m1` by `-0.47%` on `BL1` and `+0.24%` on `R1L1` in this exploratory 60 s window.

---

## 6-Layer Verification Architecture

1. **Manifest & Inventory Integrity (`MANIFEST.sha256`):** LF-only, canonically sorted SHA-256 manifest verified pre-run and post-run with `O_NONBLOCK|O_NOFOLLOW`, ensuring zero mutations during verification.
2. **Layer 1 — Pure Lean 4.36.0 (`lean/PESPLibCert/`):**
   - `import Init` only (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, **zero `Classical.choice`** — no axioms outside `{propext, Quot.sound}`).
   - Proves the end-to-end executable verifier soundness theorem `PESPLibCert.verifyCert_sound` (from vertex flow conservation through flip-inequality validity and box-dual repair to integer ceiling lower bound for integer timetables; the extension to real-valued potentials follows outside Lean by total unimodularity of the node-arc incidence matrix).
   - Certifies a **synthetic** 4-vertex, 6-arc periodic railway instance (`concreteInst`, NOT a raw PESPlib subgraph) inside the kernel via `decide +kernel`: proves non-vacuity (`concrete_slice_feasible`, existence of a feasible timetable; off-Lean brute-force enumeration confirms 4 feasible timetables as distinct duration vectors—equivalently, integer potentials modulo 60 with vertex 0 pinned to 0—with minimum objective `113,325`) and certifies `concreteClaimedLB = 3088` (`concrete_slice_lower_bound`) using unflipped, flipped, and `|gamma|=2` cuts.
   - Checked in 4 runs across 3 independent kernels pinned by SHA-256 in `lean/tools.tsv`: `lake --wfail build`, `leanchecker --fresh`, `nanoda_bin` (`1,828` declarations), and `con-ron --verified --jobs=2` (`1,648` top-level declarations; exact count decomposition `1,828 - 1,648 = 95 ctors + 81 recs + 4 quots`), covering all 9 exported theorems.
   - **Platform & Install Note (`lean/tools.tsv`):** `lean/tools.tsv` pins **macOS arm64 (Apple Silicon)** SHA-256 hashes for `lean`/`lake`/`leanchecker` (`v4.36.0`, via `elan`: `elan toolchain install leanprover/lean4:v4.36.0`), `lean4export` (`v3.1.0`), `nanoda_bin` (`v0.4.17`), and `con-ron` (`v0.1.0`). Because `MANIFEST.sha256` covers `lean/tools.tsv`, users relocating identical binaries only need to pass `LEAN_TOOLCHAIN_BIN=/path/to/bin`. On another OS or architecture, building the same upstream commits from `lean/tools.tsv` and re-pinning `lean/tools.tsv` changes a manifest-covered file and will fail the preflight manifest gate on the unmodified release; cross-platform users should therefore verify in a separate locally re-manifested copy (recording its own local manifest digest and exact tool revisions) while preserving the original authenticated `MANIFEST.sha256` digest.
   - **Trust Boundary:** Lean formally proves the verification algorithm sound for all PESP instances with integer potentials and executes it inside the kernel on the synthetic concrete slice; the full 22-instance certificates (`109,258` cuts) are executed by the two independent compiled/interpreted verifiers below.
3. **Layer 2 — Dual Independent Solver-Free Exact Verifiers (`verifiers/`):**
   - `verify_pesplib_cpp.cpp`: C++20 (`-O3` and ASan/UBSan with `-fno-sanitize-recover=all` in routine batch verification, plus `-O0` on `T49`, `-Wall -Wextra -Werror`), guarded `__int128`, standalone FIPS 180-4 SHA-256, strict JSON parser with `[A-Za-z0-9_]+` instance-name validation and escaped JSON output, reads raw PESPlib `.txt` (strict 6-field ASCII input grammar, space/tab trimming only, rejecting 7th fields and non-ASCII on non-comment lines) and `.cert.json.gz` directly via `zlib`.
   - `verify_pesplib_py.py`: isolated Python (`-I -S -B` and `-I -S -O -B`), stdlib-only exact `int`/`Fraction`, **zero `assert`**, **zero `pickle`**, **zero floating-point operations**, strict `zlib` gzip decoding rejecting trailing bytes including NUL padding, `fullmatch` `[A-Za-z0-9_]+` instance-name validation, and identical strict 6-field ASCII line/integer parsing (space/tab trimming only).
   - Both implementations produce **identical per-instance results, with byte-identical receipts within each implementation** matching `receipts/verify_cpp_receipt.json` and `receipts/verify_py_receipt.json`.
4. **Layer 3 — 52-Control Adversarial Tamper & Hygiene Suite (`audit/run_tamper_suite.py`):**
   - Tests 38 certificate/instance tamper classes across all 4 verifier modes (plus C++ `-O0` on `T49`, NUL-padded gzip trailing-byte rejection in `T28`, standalone trailing-LF instance name `"Test\n"` in `T50`, 7th-field / non-ASCII raw-line rejection in `T51`, and form-feed / vertical-tab / stray-CR whitespace parity in `T52`) with explicit expected error substrings/tags (including the non-cycle cut attack under `python3 -O` in `T04`, a genuine `__int128` multiplication overflow payload in `T33`, and the `INT64_MIN` negation forgery in `T49`), AST zero-`assert`/zero-`pickle`/zero-`float` scans (`T35`–`T38`), Lean axiom/NDJSON tamper tests (`T39`–`T45`), and TeX/PDF content verification (`T46`–`T48`).
5. **Layer 4 — Deterministic 2/2 Tectonic PDF (`paper/pesplib_railway_bounds.pdf`):**
   - Compiled twice with `TZ=UTC SOURCE_DATE_EPOCH=1700000000`, verified bit-exact with 0 warnings and 0 bad boxes.
6. **Zero Upstream Redistribution (`scripts/fetch_pesplib.py` + `data/pesplib_instances.tsv`):**
   - Fetches official `set-01.tar.gz`, `set-02.tar.gz`, `set-03.tar.gz` into a temporary directory during verification and checks all 3 tarball SHA-256s and all 22 `.txt` SHA-256s. When `PESPLIB_DATA_DIR` is supplied by the user, `fetch_pesplib.py --verify-only` verifies offline and **fails closed** on any missing or mismatched file without touching the user's directory.

---

## One-Command Clean-Room Verification

```bash
OMP_NUM_THREADS=2 ./verify_all.sh
```

To verify offline using a pre-downloaded directory of the 22 official PESPlib `.txt` files (strict fail-closed mode, zero network writes):

```bash
PESPLIB_DATA_DIR=/path/to/pesplib_txt OMP_NUM_THREADS=2 ./verify_all.sh
```
