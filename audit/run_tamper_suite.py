#!/usr/bin/env python3
"""
52-Control Adversarial Tamper, Security & Hygiene Suite for pesplib-railway-bounds v1.0.0.
Runs under BOTH `python3 -I -S -B` and `python3 -I -S -O -B` (ZERO `assert` statements!).
"""
import ast
import copy
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import zlib


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def write_gz_json(path, obj_or_raw):
    if isinstance(obj_or_raw, (bytes, bytearray)):
        raw = bytes(obj_or_raw)
    elif isinstance(obj_or_raw, str):
        raw = obj_or_raw.encode("utf-8")
    else:
        raw = (json.dumps(obj_or_raw, separators=(",", ":")) + "\n").encode("utf-8")
    with open(path, "wb") as fobj:
        with gzip.GzipFile(filename="", mode="wb", fileobj=fobj, compresslevel=6, mtime=0) as gz:
            gz.write(raw)


def run_cmd(cmd):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=60)


def expect_all_reject(label, runners, inst_path, cert_path, cpp_err, py_err=None):
    if py_err is None:
        py_err = cpp_err
    for rname, base_cmd in runners:
        res = run_cmd(base_cmd + [inst_path, cert_path])
        if res.returncode == 0:
            raise RuntimeError(
                f"TAMPER FAILURE [{label}]: runner '{rname}' WRONGLY ACCEPTED tampered input!\n"
                f"stdout={res.stdout[:300]}"
            )
        combined = res.stderr + "\n" + res.stdout
        pat = cpp_err if rname.startswith("cpp_") else py_err
        pats = (pat,) if isinstance(pat, str) else tuple(pat)
        if not any(p in combined for p in pats):
            raise RuntimeError(
                f"TAMPER FAILURE [{label}]: runner '{rname}' rejected with unexpected reason!\n"
                f"expected={pats!r}, got={combined[:400]!r}"
            )


def extract_pdf_text_bytes(pdf_path):
    """Pure-stdlib PDF text extractor supporting xdvipdfmx/Tectonic /ToUnicode CMaps & TJ arrays."""
    raw = open(pdf_path, "rb").read()
    objs = {}
    for m in re.finditer(rb"(\d+)\s+0\s+obj\b(.*?)\bendobj\b", raw, flags=re.S):
        objs[int(m.group(1))] = m.group(2)

    def get_stream(obj_bytes):
        sm = re.search(rb"stream\r?\n(.*?)\r?\nendstream", obj_bytes, flags=re.S)
        if not sm:
            return b""
        body = sm.group(1)
        try:
            return zlib.decompress(body)
        except zlib.error:
            return body

    # Unpack PDF 1.5 /Type /ObjStm compressed object streams
    for oid, ob in list(objs.items()):
        if b"/ObjStm" in ob:
            fm = re.search(rb"/First\s+(\d+)", ob)
            nm = re.search(rb"/N\s+(\d+)", ob)
            if fm and nm:
                first, n_sub = int(fm.group(1)), int(nm.group(1))
                st = get_stream(ob)
                hdr = st[:first].decode("ascii", errors="ignore").split()
                pairs = [(int(hdr[2 * i]), int(hdr[2 * i + 1])) for i in range(n_sub)]
                body = st[first:]
                for idx, (sub_id, off) in enumerate(pairs):
                    end = pairs[idx + 1][1] if idx + 1 < n_sub else len(body)
                    objs[sub_id] = body[off:end]

    cmaps = {}
    for oid, ob in objs.items():
        st = get_stream(ob)
        if b"beginbfchar" in st or b"beginbfrange" in st:
            txt = st.decode("latin-1", errors="ignore")
            cmap = {}
            for blk in re.findall(r"beginbfchar(.*?)endbfchar", txt, flags=re.S):
                for src, dst in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                    cmap[src.upper()] = bytes.fromhex(dst).decode("utf-16-be", errors="ignore")
            for blk in re.findall(r"beginbfrange(.*?)endbfrange", txt, flags=re.S):
                for lo, hi, dst in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                    w = len(lo)
                    d0 = int(dst, 16)
                    for code in range(int(lo, 16), int(hi, 16) + 1):
                        cmap[f"{code:0{w}X}"] = chr(d0 + (code - int(lo, 16)))
            cmaps[oid] = cmap

    font_cmaps = {}
    for oid, ob in objs.items():
        if b"/ToUnicode" in ob:
            um = re.search(rb"/ToUnicode\s+(\d+)\s+0\s+R", ob)
            if um:
                tu_id = int(um.group(1))
                if tu_id in cmaps:
                    font_cmaps[oid] = cmaps[tu_id]

    name_to_cmap = {}
    for ob in objs.values():
        for fn, fobj in re.findall(rb"/(F\d+)\s+(\d+)\s+0\s+R", ob):
            foid = int(fobj)
            if foid in font_cmaps:
                name_to_cmap[fn.decode("ascii")] = font_cmaps[foid]

    out_pieces = []
    for ob in objs.values():
        st = get_stream(ob)
        if b"BT" not in st or (b"TJ" not in st and b"Tj" not in st):
            continue
        cs = st.decode("latin-1", errors="ignore")
        cur_font = None
        for tok in re.finditer(r"/(F\d+)\s+[0-9.]+\s+Tf|\[(.*?)\]\s*TJ|<([0-9A-Fa-f]+)>\s*Tj|\(([^()\\]*(?:\\.[^()\\]*)*)\)\s*Tj", cs, flags=re.S):
            if tok.group(1):
                cur_font = tok.group(1)
            elif tok.group(2) is not None:
                arr = tok.group(2)
                cmap = name_to_cmap.get(cur_font, {})
                for item in re.finditer(r"<([0-9A-Fa-f]+)>|\(([^()\\]*(?:\\.[^()\\]*)*)\)|(-?\d+(?:\.\d+)?)", arr):
                    if item.group(1):
                        hx = item.group(1).upper()
                        step = 4 if (len(hx) % 4 == 0 and any(len(k) == 4 for k in cmap)) else 2
                        for i in range(0, len(hx), step):
                            out_pieces.append(cmap.get(hx[i:i+step], ""))
                    elif item.group(2) is not None:
                        out_pieces.append(item.group(2).replace(r"\(", "(").replace(r"\)", ")"))
                    elif item.group(3):
                        if float(item.group(3)) < -150.0:
                            out_pieces.append(" ")
                out_pieces.append(" ")
            elif tok.group(3):
                hx = tok.group(3).upper()
                cmap = name_to_cmap.get(cur_font, {})
                step = 4 if (len(hx) % 4 == 0 and any(len(k) == 4 for k in cmap)) else 2
                for i in range(0, len(hx), step):
                    out_pieces.append(cmap.get(hx[i:i+step], ""))
                out_pieces.append(" ")
            elif tok.group(4) is not None:
                out_pieces.append(tok.group(4))
    return "".join(out_pieces)


def main():
    if len(sys.argv) != 6:
        sys.stderr.write(
            "Usage: run_tamper_suite.py <release_root> <raw_data_dir> <cpp_o3_bin> <cpp_san_bin> <python_bin>\n"
        )
        raise SystemExit(2)

    release_root, raw_dir, cpp_o3, cpp_san, py_bin = sys.argv[1:6]
    py_ver = os.path.join(release_root, "verifiers", "verify_pesplib_py.py")
    certs_dir = os.path.join(release_root, "certs")

    runners = [
        ("cpp_o3", [cpp_o3]),
        ("cpp_san", [cpp_san]),
        ("py_B", [py_bin, "-I", "-S", "-B", py_ver]),
        ("py_OB", [py_bin, "-I", "-S", "-O", "-B", py_ver]),
    ]

    bl1_inst = os.path.join(raw_dir, "BL1.txt")
    bl1_cert_path = os.path.join(certs_dir, "BL1.cert.json.gz")
    r1l1_cert_path = os.path.join(certs_dir, "R1L1.cert.json.gz")
    require(os.path.isfile(bl1_inst) and os.path.isfile(bl1_cert_path) and os.path.isfile(r1l1_cert_path),
            "Missing BL1/R1L1 baseline files for tamper suite")

    base_cert = json.loads(gzip.open(bl1_cert_path, "rb").read().decode("utf-8"))
    require(len(base_cert["cuts"]) >= 2, "Baseline BL1 certificate must have >= 2 cuts")

    passed = 0

    def record(tag, desc):
        nonlocal passed
        passed += 1
        print(f"  [PASS {passed:02d}] {tag}: {desc}")

    with tempfile.TemporaryDirectory(prefix="pesplib_tamper_") as tmp:
        for rname, base_cmd in runners:
            res = run_cmd(base_cmd + [bl1_inst, bl1_cert_path])
            require(res.returncode == 0, f"Baseline failed on {rname}: {res.stderr}")

        def test_cert_mut(tag, desc, mut_fn, cpp_err, py_err=None):
            c = copy.deepcopy(base_cert)
            out_obj = mut_fn(c)
            p = os.path.join(tmp, f"{tag}.cert.json.gz")
            write_gz_json(p, out_obj if out_obj is not None else c)
            expect_all_reject(tag, runners, bl1_inst, p, cpp_err, py_err)
            record(tag, desc)

        # T01..T28: Certificate mathematical & schema tampers (all 4 runners incl. python -O)
        test_cert_mut("T01", "claimed_lb inflated by +1",
                      lambda c: c.__setitem__("claimed_lb", c["claimed_lb"] + 1),
                      "exceeds certified exact bound")
        test_cert_mut("T02", "flow conservation broken (drop edge from cut 0)",
                      lambda c: (c["cuts"][0][1].pop(), c["cuts"][0][2].pop(), c["cuts"][0][3].pop(), None)[-1],
                      "flow conservation violated")
        test_cert_mut("T03", "flow conservation broken (negate gamma[0])",
                      lambda c: c["cuts"][0][2].__setitem__(0, -c["cuts"][0][2][0]),
                      "flow conservation violated")
        # T04: Non-cycle single-edge cut attack under python -O (single edge with huge k)
        def t04(c):
            c["cuts"] = [[10**9, [0], [1], [0]]]
            c["num_cuts"] = 1
            c["claimed_lb"] = 1
        test_cert_mut("T04", "fake non-cycle single-edge cut (non-cycle cut attack under python -O)",
                      t04, "flow conservation violated")
        test_cert_mut("T05", "negative dual multiplier k=-1",
                      lambda c: c["cuts"][0].__setitem__(0, -1),
                      "k must be > 0")
        test_cert_mut("T06", "zero dual multiplier k=0",
                      lambda c: c["cuts"][0].__setitem__(0, 0),
                      "k must be > 0")
        def t07(c):
            e0 = c["cuts"][0][1][0]
            c["cuts"][0][1].append(e0)
            c["cuts"][0][2].append(1)
            c["cuts"][0][3].append(0)
        test_cert_mut("T07", "duplicate edge index within a single cut", t07,
                      "duplicate edge index")
        test_cert_mut("T08", "out-of-range edge index ei=999999",
                      lambda c: c["cuts"][0][1].__setitem__(0, 999999),
                      "out of range")
        test_cert_mut("T09", "negative edge index ei=-1",
                      lambda c: c["cuts"][0][1].__setitem__(0, -1),
                      "out of range")
        test_cert_mut("T10", "zero circulation weight gamma=0",
                      lambda c: c["cuts"][0][2].__setitem__(0, 0),
                      "zero gamma")
        test_cert_mut("T11", "invalid flip bit f=2",
                      lambda c: c["cuts"][0][3].__setitem__(0, 2),
                      "flip bit not in {0,1}", "flip bit must be 0 or 1")
        test_cert_mut("T12", "invalid flip bit f=-1",
                      lambda c: c["cuts"][0][3].__setitem__(0, -1),
                      "flip bit not in {0,1}", "flip bit must be 0 or 1")
        test_cert_mut("T13", "mismatched gammas length",
                      lambda c: c["cuts"][0][2].append(1),
                      "invalid/mismatched array lengths", "invalid or mismatched array lengths")
        def t14(c):
            c["cuts"][0] = [10, [], [], []]
        test_cert_mut("T14", "empty cut edge list", t14,
                      "invalid/mismatched array lengths", "invalid or mismatched array lengths")

        # T15: Degenerate alpha = 0 valid circulation (tiny synthetic instance with sum l = 60)
        tiny_inst_p = os.path.join(tmp, "tiny_alpha0.txt")
        tiny_raw = b"# tiny\n1; 1; 2; 20; 25; 10\n2; 2; 3; 20; 25; 10\n3; 3; 1; 20; 25; 10\n"
        open(tiny_inst_p, "wb").write(tiny_raw)
        tiny_sha = hashlib.sha256(tiny_raw).hexdigest()
        t15_cert = {
            "format": "pesplib-flip-cert-v1",
            "instance": "tiny",
            "instance_sha256": tiny_sha,
            "T": 60,
            "scale": 100,
            "claimed_lb": 0,
            "num_cuts": 1,
            "cuts": [[10, [0, 1, 2], [1, 1, 1], [0, 0, 0]]],
        }
        t15_p = os.path.join(tmp, "T15.cert.json.gz")
        write_gz_json(t15_p, t15_cert)
        expect_all_reject("T15", runners, tiny_inst_p, t15_p, "degenerate alpha=0")
        record("T15", "degenerate alpha == 0 circulation rejected")

        test_cert_mut("T16", "wrong period T=59", lambda c: c.__setitem__("T", 59),
                      "Expected T=60", "Expected standard PESPlib period T=60")
        test_cert_mut("T17", "zero scale S=0", lambda c: c.__setitem__("scale", 0),
                      "Scale must be positive", "Scale S must be positive")
        test_cert_mut("T18", "negative scale S=-1000", lambda c: c.__setitem__("scale", -1000),
                      "Scale must be positive", "Scale S must be positive")
        test_cert_mut("T19", "mismatched num_cuts count",
                      lambda c: c.__setitem__("num_cuts", c["num_cuts"] + 1),
                      "num_cuts does not match", "!= num_cuts=")
        test_cert_mut("T20", "corrupted instance_sha256",
                      lambda c: c.__setitem__("instance_sha256", "0" * 64),
                      "does not match raw instance SHA-256", "!= raw instance SHA-256")
        test_cert_mut("T21", "unknown format version",
                      lambda c: c.__setitem__("format", "pesplib-flip-cert-v999"),
                      "Unsupported certificate format")
        test_cert_mut("T22", "missing required JSON key (scale removed)",
                      lambda c: c.pop("scale") and None,
                      "Missing required certificate JSON keys", "Certificate keys mismatch")
        test_cert_mut("T23", "unexpected extra JSON key",
                      lambda c: c.__setitem__("extra_key", 123),
                      "Unexpected JSON key", "Certificate keys mismatch")

        # Raw JSON string tampers T24..T28
        raw_ok = json.dumps(base_cert, separators=(",", ":"))
        t24_raw = raw_ok[:-1] + ',"claimed_lb":0}'
        p24 = os.path.join(tmp, "T24.cert.json.gz")
        write_gz_json(p24, t24_raw)
        expect_all_reject("T24", runners, bl1_inst, p24, "Duplicate JSON key")
        record("T24", "duplicate JSON key rejected")

        t25_raw = raw_ok.replace('"scale":1000000000', '"scale":1000000000.0', 1)
        p25 = os.path.join(tmp, "T25.cert.json.gz")
        write_gz_json(p25, t25_raw)
        expect_all_reject("T25", runners, bl1_inst, p25, "Floating-point literal forbidden")
        record("T25", "floating-point literal in JSON rejected")

        def t26(c):
            c["cuts"][0][3][0] = True
        test_cert_mut("T26", "JSON boolean disguised as integer flip bit rejected", t26,
                      "Expected exact JSON integer", "Expected exact integer")

        p27 = os.path.join(tmp, "T27.cert.json.gz")
        write_gz_json(p27, raw_ok + " trailing_junk")
        expect_all_reject("T27", runners, bl1_inst, p27,
                          "Trailing garbage after JSON root object", "Extra data")
        record("T27", "trailing garbage after JSON root rejected")

        p28 = os.path.join(tmp, "T28.cert.json.gz")
        open(p28, "wb").write(b"\x1f\x8b\x08\x00corrupted_gzip_bytes_not_valid")
        expect_all_reject("T28", runners, bl1_inst, p28,
                          "Gzip decompression error", "Gzip decompression error")
        bl1_gz_bytes = open(bl1_cert_path, "rb").read()
        p28_trail = os.path.join(tmp, "T28_trailing.cert.json.gz")
        open(p28_trail, "wb").write(bl1_gz_bytes + b"junk")
        expect_all_reject("T28-trailing", runners, bl1_inst, p28_trail,
                          "Gzip decompression error", "Gzip decompression error")
        p28_nul1 = os.path.join(tmp, "T28_nul1.cert.json.gz")
        open(p28_nul1, "wb").write(bl1_gz_bytes + b"\x00")
        expect_all_reject("T28-nul1", runners, bl1_inst, p28_nul1,
                          "Gzip decompression error", "Gzip decompression error")
        p28_nul512 = os.path.join(tmp, "T28_nul512.cert.json.gz")
        open(p28_nul512, "wb").write(bl1_gz_bytes + b"\x00" * 512)
        expect_all_reject("T28-nul512", runners, bl1_inst, p28_nul512,
                          "Gzip decompression error", "Gzip decompression error")
        record("T28", "corrupted gzip archive, trailing non-gzip bytes, and trailing NUL padding rejected")

        # T29..T32: Raw PESPlib .txt tampers
        bl1_raw = open(bl1_inst, "r", encoding="utf-8").read()
        p29_inst = os.path.join(tmp, "BL1_mod.txt")
        open(p29_inst, "w", encoding="utf-8").write(bl1_raw + "\n# tampered\n")
        expect_all_reject("T29", runners, p29_inst, bl1_cert_path,
                          "does not match raw instance SHA-256", "!= raw instance SHA-256")
        record("T29", "tampered raw PESPlib file fails SHA-256 binding")

        def make_bad_inst_and_cert(tag, desc, txt_content, cpp_err, py_err=None):
            ip = os.path.join(tmp, f"{tag}.txt")
            b = txt_content.encode("utf-8")
            open(ip, "wb").write(b)
            cp = os.path.join(tmp, f"{tag}.cert.json.gz")
            write_gz_json(cp, {
                "format": "pesplib-flip-cert-v1",
                "instance": tag,
                "instance_sha256": hashlib.sha256(b).hexdigest(),
                "T": 60, "scale": 10, "claimed_lb": 0, "num_cuts": 0, "cuts": [],
            })
            expect_all_reject(tag, runners, ip, cp, cpp_err, py_err)
            record(tag, desc)

        make_bad_inst_and_cert("T30", "raw PESPlib self-loop (O == T) rejected",
                               "1; 1; 1; 5; 10; 100\n", "Self-loop")
        make_bad_inst_and_cert("T31", "raw PESPlib invalid bounds (L > U) rejected",
                               "1; 1; 2; 20; 10; 100\n",
                               "Invalid bounds lo > hi", "Invalid arc bounds")
        make_bad_inst_and_cert("T32", "raw PESPlib duplicate activity ID rejected",
                               "1; 1; 2; 5; 10; 100\n1; 2; 3; 5; 10; 100\n",
                               "Duplicate activity ID")

        # T33: Genuine __int128 overflow guard test in C++ (and exact int bound check in Python)
        t33_inst_p = os.path.join(tmp, "T33_overflow.txt")
        t33_raw = b"# overflow test\n1; 1; 2; 19; 24; 10\n2; 2; 3; 19; 24; 10\n3; 3; 1; 19; 24; 10\n"
        open(t33_inst_p, "wb").write(t33_raw)
        t33_sha = hashlib.sha256(t33_raw).hexdigest()
        t33_cert = {
            "format": "pesplib-flip-cert-v1",
            "instance": "T33_overflow",
            "instance_sha256": t33_sha,
            "T": 60,
            "scale": 100,
            "claimed_lb": 1,
            "num_cuts": 1,
            "cuts": [[
                9000000000000000000,
                [0, 1, 2],
                [9000000000000000001, 9000000000000000001, 9000000000000000001],
                [0, 0, 0],
            ]],
        }
        t33_p = os.path.join(tmp, "T33.cert.json.gz")
        write_gz_json(t33_p, t33_cert)
        expect_all_reject("T33", runners, t33_inst_p, t33_p,
                          "i128 multiplication overflow", "exceeds certified exact bound")
        record("T33", "genuine __int128 multiplication overflow guard triggered in C++ & exact bound rejected in Python")

        # T34: Cross-instance certificate swap
        expect_all_reject("T34", runners, bl1_inst, r1l1_cert_path,
                          "does not match raw instance SHA-256", "!= raw instance SHA-256")
        record("T34", "cross-instance certificate swap (BL1.txt vs R1L1 cert) rejected")

        # T35..T38: Source-code AST & hygiene gates (ZERO assert, ZERO pickle, ZERO solver imports)
        py_files = []
        for dp, dn, fn in os.walk(release_root):
            for f in sorted(fn):
                if f.endswith(".py"):
                    py_files.append(os.path.join(dp, f))
        require(len(py_files) >= 5, f"Expected >= 5 Python files in release tree, got {len(py_files)}")

        for pf in py_files:
            tree = ast.parse(open(pf, "r", encoding="utf-8").read(), filename=pf)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    raise RuntimeError(f"T35 FAILURE: Forbidden `assert` statement in {pf}:{node.lineno}")
        record("T35", f"AST scan verified ZERO assert statements across all {len(py_files)} Python files")

        for pf in py_files:
            tree = ast.parse(open(pf, "r", encoding="utf-8").read(), filename=pf)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        if alias.name == "pickle" or alias.name.startswith("pickle.") or alias.name == "_pickle":
                            raise RuntimeError(f"T36 FAILURE: Forbidden pickle import in {pf}")
                elif isinstance(node, ast.ImportFrom):
                    if node.module and (node.module == "pickle" or node.module.startswith("pickle.") or node.module == "_pickle"):
                        raise RuntimeError(f"T36 FAILURE: Forbidden pickle from-import in {pf}")
        record("T36", "AST scan verified ZERO pickle imports across entire release tree")

        allowed_ver_imports = {"fractions", "hashlib", "json", "math", "os", "re", "sys", "zlib"}
        vtree = ast.parse(open(py_ver, "r", encoding="utf-8").read(), filename=py_ver)
        found_imports = set()
        for node in ast.walk(vtree):
            if isinstance(node, ast.Import):
                for a in node.names:
                    found_imports.add(a.name.split(".")[0])
            elif isinstance(node, ast.ImportFrom) and node.module:
                found_imports.add(node.module.split(".")[0])
            elif isinstance(node, ast.Name) and node.id == "float":
                raise RuntimeError(f"T37 FAILURE: Forbidden float reference in verify_pesplib_py.py:{node.lineno}")
            elif isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise RuntimeError(f"T37 FAILURE: Forbidden float literal in verify_pesplib_py.py:{node.lineno}")
        bad_imp = found_imports - allowed_ver_imports
        require(not bad_imp, f"T37 FAILURE: Unexpected import(s) in verify_pesplib_py.py: {bad_imp}")
        record("T37", f"verify_pesplib_py.py stdlib-only & zero-float verified: {sorted(found_imports)}")

        cpp_src = open(os.path.join(release_root, "verifiers", "verify_pesplib_cpp.cpp"), "r", encoding="utf-8").read()
        cpp_clean = re.sub(r"//[^\n]*", "", cpp_src)
        cpp_clean = re.sub(r"/\*.*?\*/", "", cpp_clean, flags=re.S)
        require("assert(" not in cpp_clean and "double" not in cpp_clean and "float" not in cpp_clean,
                "T38 FAILURE: Forbidden assert/float/double found in verify_pesplib_cpp.cpp")
        record("T38", "verify_pesplib_cpp.cpp verified ZERO assert(), ZERO float/double")

        # T39..T45: Lean axiom & NDJSON export checker tamper controls
        chk_ax = os.path.join(release_root, "verifiers", "check_axioms_output.py")
        chk_nd = os.path.join(release_root, "verifiers", "check_ndjson_export.py")
        valid_ax_lines = [
            "'PESPLibCert.circulation_mod_T' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.flip_ineq_sound' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.box_term_le' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.exact_dual_bound' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.checkCut_sound' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.verifyCert_sound' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.concrete_slice_feasible' depends on axioms: [propext, Quot.sound]",
            "'PESPLibCert.concrete_cert_checks' depends on axioms: [propext]",
            "'PESPLibCert.concrete_slice_lower_bound' depends on axioms: [propext, Quot.sound]",
        ]

        def test_ax_tamper(tag, desc, lines, expected_err):
            p = os.path.join(tmp, f"{tag}.log")
            open(p, "w", encoding="utf-8").write("\n".join(lines) + "\n")
            res = run_cmd([py_bin, "-I", "-S", "-O", "-B", chk_ax, p])
            require(res.returncode != 0, f"{tag} FAILURE: check_axioms_output.py accepted bad log!")
            combined = res.stderr + "\n" + res.stdout
            require(expected_err in combined,
                    f"{tag} FAILURE: expected {expected_err!r}, got {combined!r}")
            record(tag, desc)

        test_ax_tamper("T39", "check_axioms_output rejects Classical.choice",
                       [valid_ax_lines[0].replace("Quot.sound", "Classical.choice, Quot.sound")] + valid_ax_lines[1:],
                       "Forbidden axiom(s)")
        test_ax_tamper("T40", "check_axioms_output rejects sorryAx",
                       [valid_ax_lines[0].replace("Quot.sound", "sorryAx")] + valid_ax_lines[1:],
                       "Forbidden axiom(s)")
        test_ax_tamper("T41", "check_axioms_output rejects Lean.ofReduceBool (native_decide)",
                       [valid_ax_lines[0].replace("Quot.sound", "Lean.ofReduceBool")] + valid_ax_lines[1:],
                       "Forbidden axiom(s)")
        test_ax_tamper("T42", "check_axioms_output rejects missing required theorem",
                       valid_ax_lines[:-1],
                       "Missing required theorems")
        test_ax_tamper("T43", "check_axioms_output rejects duplicate theorem report",
                       valid_ax_lines + [valid_ax_lines[0]],
                       "Duplicate axiom report")

        p44 = os.path.join(tmp, "T44.ndjson")
        open(p44, "w", encoding="utf-8").write('{"in":1,"str":{"pre":0,"str":"Foo"}}\n{"axiom":{"name":1,"type":0,"levelParams":[]}}\n')
        res44 = run_cmd([py_bin, "-I", "-S", "-O", "-B", chk_nd, p44, "PESPLibCert.verifyCert_sound"])
        require(res44.returncode != 0 and "Required target missing" in (res44.stderr + res44.stdout),
                f"T44 FAILURE: unexpected result: rc={res44.returncode}, err={res44.stderr}")
        record("T44", "check_ndjson_export rejects missing target theorem")

        p45 = os.path.join(tmp, "T45.ndjson")
        open(p45, "w", encoding="utf-8").write(
            '{"in":1,"str":{"pre":0,"str":"Classical"}}\n'
            '{"in":2,"str":{"pre":1,"str":"choice"}}\n'
            '{"in":3,"str":{"pre":0,"str":"PESPLibCert"}}\n'
            '{"in":4,"str":{"pre":3,"str":"verifyCert_sound"}}\n'
            '{"axiom":{"name":2,"type":0,"levelParams":[]}}\n'
            '{"thm":{"name":4,"type":0,"value":0,"levelParams":[]}}\n'
        )
        res45 = run_cmd([py_bin, "-I", "-S", "-O", "-B", chk_nd, p45, "PESPLibCert.verifyCert_sound"])
        require(res45.returncode != 0 and "Classical.choice unexpectedly present" in (res45.stderr + res45.stdout),
                f"T45 FAILURE: unexpected result: rc={res45.returncode}, err={res45.stderr}")
        record("T45", "check_ndjson_export rejects Classical.choice in NDJSON")

        # T46..T47: Paper TeX & PDF hygiene + numerical consistency with verified receipts
        tex_path = os.path.join(release_root, "paper", "pesplib_railway_bounds.tex")
        pdf_path = os.path.join(release_root, "paper", "pesplib_railway_bounds.pdf")
        rec_cpp_path = os.path.join(release_root, "receipts", "verify_cpp_receipt.json")
        require(os.path.isfile(tex_path) and os.path.isfile(pdf_path) and os.path.isfile(rec_cpp_path),
                "Missing paper tex/pdf or verify_cpp_receipt.json")

        tex_src = open(tex_path, "r", encoding="utf-8").read()
        for needle in ("Anders Houlberg", "0009-0001-5943-3957", "anders@ainders.dk",
                       r"\paragraph{Author and AI-Use Disclosure.}"):
            require(needle in tex_src, f"T46 FAILURE: Missing {needle!r} in {tex_path}")
        rec_cpp = json.loads(open(rec_cpp_path, "r", encoding="utf-8").read())
        require(rec_cpp["instances_verified"] == 22, "Expected 22 instances in verify_cpp_receipt.json")
        tex_digits = tex_src.replace(r"\,", "").replace(",", "")
        for row in rec_cpp["results"]:
            lb_str = str(row["certified_lb"])
            require(lb_str in tex_digits,
                    f"T46 FAILURE: Certified bound {lb_str} for {row['instance']} missing from TeX paper!")
        record("T46", "TeX paper author/ORCID/AI-disclosure & all 22 certified bounds verified")

        pdf_txt = extract_pdf_text_bytes(pdf_path)
        pdf_norm = re.sub(r"\s+", " ", pdf_txt)
        for needle in ("Anders Houlberg", "0009-0001-5943-3957", "Author and AI-Use Disclosure"):
            require(needle in pdf_norm, f"T47 FAILURE: Visible text {needle!r} not found in compiled PDF!")
        pdf_digits = re.sub(r"\s+", "", pdf_norm)
        for row in rec_cpp["results"]:
            lb_str = str(row["certified_lb"])
            require(lb_str in pdf_digits,
                    f"T47 FAILURE: Certified bound {lb_str} for {row['instance']} missing from rendered PDF text!")
        record("T47", "Compiled PDF visible text verified (Anders Houlberg, ORCID, AI-Use Disclosure, all 22 bounds)")

        # T48: Verify receipts parity (verify_cpp_receipt.json vs verify_py_receipt.json)
        rec_py_path = os.path.join(release_root, "receipts", "verify_py_receipt.json")
        rec_py = json.loads(open(rec_py_path, "r", encoding="utf-8").read())
        require(rec_cpp["results"] == rec_py["results"],
                "T48 FAILURE: C++20 and Python receipt results differ!")
        record("T48", "C++20 and Python 22-instance receipts match 100% identically")

        # T49: Exact BL1 INT64_MIN negation forgery (INT64_MIN negation regression control across -O3, -O0, ASan/UBSan, Python)
        t49_cert = {
            "format": "pesplib-flip-cert-v1",
            "instance": "BL1",
            "instance_sha256": base_cert["instance_sha256"],
            "T": 60,
            "scale": 1000000000,
            "claimed_lb": 1000000000,
            "num_cuts": 1,
            "cuts": [[
                1736111111111112,
                [0, 2771, 302, 301, 300, 299, 298, 297, 296, 2624, 2, 1],
                [-9223372036854775808] * 12,
                [0] * 12,
            ]],
        }
        p49 = os.path.join(tmp, "T49.cert.json.gz")
        write_gz_json(p49, t49_cert)
        t49_runners = list(runners)
        cxx_bin = os.environ.get("CXX_BIN")
        if not cxx_bin:
            for d in os.environ.get("PATH", "/usr/bin:/bin").split(os.pathsep):
                for cand in ("clang++", "g++"):
                    cp = os.path.join(d, cand)
                    if os.path.isfile(cp) and os.access(cp, os.X_OK):
                        cxx_bin = cp
                        break
                if cxx_bin:
                    break
        require(bool(cxx_bin), "T49 FAILURE: Could not locate C++ compiler for -O0 regression build")
        cpp_o0 = os.path.join(tmp, "verify_pesplib_cpp_o0")
        c_res = run_cmd([cxx_bin, "-std=c++20", "-O0", "-Wall", "-Wextra", "-Werror",
                         os.path.join(release_root, "verifiers", "verify_pesplib_cpp.cpp"), "-lz", "-o", cpp_o0])
        require(c_res.returncode == 0, f"T49 FAILURE: -O0 compilation failed: {c_res.stderr}")
        t49_runners.append(("cpp_o0", [cpp_o0]))
        expect_all_reject("T49", t49_runners, bl1_inst, p49, "Certified LB overflows int64", "exceeds certified exact bound")
        record("T49", "BL1 INT64_MIN negation forgery rejected across C++ (-O3, -O0, ASan/UBSan) and Python")

        # T50: Standalone instance name with trailing LF ("Test\n") rejected by both C++ and Python (fullmatch parity)
        t50_inst = os.path.join(tmp, "T50.txt")
        t50_raw = b"1; 1; 2; 5; 10; 100\n"
        open(t50_inst, "wb").write(t50_raw)
        t50_cert = os.path.join(tmp, "T50.cert.json.gz")
        write_gz_json(t50_cert, {
            "format": "pesplib-flip-cert-v1",
            "instance": "Test\n",
            "instance_sha256": hashlib.sha256(t50_raw).hexdigest(),
            "T": 60, "scale": 10, "claimed_lb": 0, "num_cuts": 0, "cuts": [],
        })
        expect_all_reject("T50", runners, t50_inst, t50_cert, "Invalid instance name")
        record("T50", "standalone instance name with trailing LF rejected by both C++ and Python")

        # T51: Strict 6-field ASCII input grammar (7th field, trailing semicolon, and non-ASCII on non-comment line rejected)
        make_bad_inst_and_cert("T51", "7th field in raw PESPlib line rejected",
                               "1; 1; 2; 5; 10; 100; 999\n", "Malformed PESPlib line")
        t51_semi_inst = os.path.join(tmp, "T51_semi.txt")
        t51_semi_raw = b"1; 1; 2; 5; 10; 100;\n"
        open(t51_semi_inst, "wb").write(t51_semi_raw)
        t51_semi_cert = os.path.join(tmp, "T51_semi.cert.json.gz")
        write_gz_json(t51_semi_cert, {
            "format": "pesplib-flip-cert-v1",
            "instance": "T51_semi",
            "instance_sha256": hashlib.sha256(t51_semi_raw).hexdigest(),
            "T": 60, "scale": 10, "claimed_lb": 0, "num_cuts": 0, "cuts": [],
        })
        expect_all_reject("T51-trailing-semi", runners, t51_semi_inst, t51_semi_cert, "Malformed PESPlib line")
        t51_nonascii_inst = os.path.join(tmp, "T51_nonascii.txt")
        t51_nonascii_raw = "1; 1; 2; 5; 10; 100; caf\u00e9\n".encode("utf-8")
        open(t51_nonascii_inst, "wb").write(t51_nonascii_raw)
        t51_nonascii_cert = os.path.join(tmp, "T51_nonascii.cert.json.gz")
        write_gz_json(t51_nonascii_cert, {
            "format": "pesplib-flip-cert-v1",
            "instance": "T51_nonascii",
            "instance_sha256": hashlib.sha256(t51_nonascii_raw).hexdigest(),
            "T": 60, "scale": 10, "claimed_lb": 0, "num_cuts": 0, "cuts": [],
        })
        expect_all_reject("T51-nonascii", runners, t51_nonascii_inst, t51_nonascii_cert, "Non-ASCII")

        # T52: Form-feed (\f), vertical-tab (\v), and stray CR (\r) whitespace parity across C++ and Python
        make_bad_inst_and_cert("T52", "form-feed whitespace around integer field rejected by both C++ and Python",
                               "1; 1; 2; 5; \x0c10; 100\n", "Non-integer token", "Non-integer field")
        for subtag, content, cpp_pat, py_pat in [
            ("T52-vtab", "1; 1; 2; 5; \x0b10; 100\n", "Non-integer token", "Non-integer field"),
            ("T52-stray-cr", "1; 1; 2; 5; \r10; 100\n", "Non-integer token", "Non-integer field"),
            ("T52-ff-blank", "\x0c\n1; 1; 2; 5; 10; 100\n", "Malformed PESPlib line", "Malformed PESPlib line"),
        ]:
            sub_inst = os.path.join(tmp, f"{subtag}.txt")
            sub_raw = content.encode("utf-8")
            open(sub_inst, "wb").write(sub_raw)
            sub_cert = os.path.join(tmp, f"{subtag}.cert.json.gz")
            write_gz_json(sub_cert, {
                "format": "pesplib-flip-cert-v1",
                "instance": subtag.replace("-", "_"),
                "instance_sha256": hashlib.sha256(sub_raw).hexdigest(),
                "T": 60, "scale": 10, "claimed_lb": 0, "num_cuts": 0, "cuts": [],
            })
            expect_all_reject(subtag, runners, sub_inst, sub_cert, cpp_pat, py_pat)

    print(f"TAMPER_SUITE_OK: {passed}/52 adversarial tamper & hygiene controls PASSED.")


if __name__ == "__main__":
    main()
