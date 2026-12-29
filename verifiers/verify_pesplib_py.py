#!/usr/bin/env python3
"""
Clean-Room Isolated Pure-Python Exact PESP Dual-Certificate Verifier.
- Designed for `python3 -I -S -B` AND `python3 -I -S -O -B`.
- ZERO third-party imports (stdlib only: fractions, hashlib, json, math, os, re, sys, zlib).
- ZERO `assert` statements (every check raises ValueError explicitly).
- ZERO `pickle` usage, ZERO floating-point operations (100% exact int / Fraction).
- Strict zlib gzip decoding rejecting trailing bytes (including NUL padding).
- Reads raw PESPlib `.txt` instances directly, re-derives every flip inequality from
  first principles using exact Python arbitrary-precision `int` and `Fraction`, checks
  exact vertex flow conservation on every cut, checks exact dual feasibility with box
  repair, and certifies `claimed_lb <= ceil(B / S)`.
"""
from fractions import Fraction
import hashlib
import json
import math
import os
import re
import sys
import zlib

INT_RE = re.compile(r"^[+-]?[0-9]+$")
INST_NAME_RE = re.compile(r"^[A-Za-z0-9_]+$")


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def check_exact_int(val, name):
    # Reject bool (which is a subclass of int in Python!) and floats/strings
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Expected exact integer for {name}, got {type(val).__name__}")
    return val


def parse_strict_ascii_int(tok, lineno, inst_path):
    if not INT_RE.fullmatch(tok):
        raise ValueError(f"Non-integer field {tok!r} at line {lineno} in {inst_path}")
    return int(tok, 10)


def decompress_gzip_strict(raw_bytes):
    """Strict RFC 1952 gzip decompression supporting concatenated members and rejecting any trailing bytes (including NULs)."""
    require(len(raw_bytes) > 0, "Gzip decompression error: empty gzip file")
    out_chunks = []
    buf = raw_bytes
    while buf:
        dec = zlib.decompressobj(16 + zlib.MAX_WBITS)
        try:
            chunk = dec.decompress(buf)
            tail = dec.flush()
        except zlib.error as exc:
            raise ValueError(f"Gzip decompression error: {exc}") from exc
        if not dec.eof:
            raise ValueError("Gzip decompression error: truncated gzip stream")
        out_chunks.append(chunk)
        if tail:
            out_chunks.append(tail)
        buf = dec.unused_data
    return b"".join(out_chunks)


def parse_json_no_dups(raw_text):
    def hook(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON key: {k!r}")
            obj[k] = v
        return obj

    def reject_float(s):
        raise ValueError(f"Floating-point literal forbidden in exact certificate: {s!r}")

    def reject_const(s):
        raise ValueError(f"Non-finite constant forbidden in exact certificate: {s!r}")

    return json.loads(
        raw_text,
        object_pairs_hook=hook,
        parse_float=reject_float,
        parse_constant=reject_const,
    )


def parse_pesplib_instance(inst_path):
    raw_bytes = open(inst_path, "rb").read()
    inst_sha = hashlib.sha256(raw_bytes).hexdigest()
    edges = []
    seen_ids = set()
    text = raw_bytes.decode("utf-8")
    for lineno, raw_line in enumerate(text.split("\n"), 1):
        if raw_line.endswith("\r"):
            raw_line = raw_line[:-1]
        line = raw_line.strip(" \t")
        if not line or line.startswith("#"):
            continue
        for ch in line:
            require(ord(ch) < 0x80, f"Non-ASCII byte on PESPlib line {lineno} in {inst_path}")
        parts = [p.strip(" \t") for p in line.split(";")]
        require(len(parts) == 6, f"Malformed PESPlib line {lineno} in {inst_path}")
        aid = parse_strict_ascii_int(parts[0], lineno, inst_path)
        src = parse_strict_ascii_int(parts[1], lineno, inst_path)
        dst = parse_strict_ascii_int(parts[2], lineno, inst_path)
        lo = parse_strict_ascii_int(parts[3], lineno, inst_path)
        hi = parse_strict_ascii_int(parts[4], lineno, inst_path)
        w = parse_strict_ascii_int(parts[5], lineno, inst_path)
        require(aid > 0, f"Non-positive activity ID {aid} at line {lineno}")
        require(aid not in seen_ids, f"Duplicate activity ID {aid} at line {lineno}")
        seen_ids.add(aid)
        require(src != dst, f"Self-loop on vertex {src} at line {lineno}")
        require(lo <= hi, f"Invalid arc bounds lo={lo} > hi={hi} at line {lineno}")
        edges.append((src, dst, lo, hi, hi - lo, w))
    require(len(edges) > 0, f"Empty instance file: {inst_path}")
    verts = sorted({e[0] for e in edges} | {e[1] for e in edges})
    return inst_sha, len(verts), edges


def verify_single_instance(inst_path, cert_path, expected_inst_sha=None):
    inst_sha, n_verts, edges = parse_pesplib_instance(inst_path)
    m = len(edges)
    if expected_inst_sha is not None:
        require(inst_sha == expected_inst_sha,
                f"Instance SHA-256 mismatch for {inst_path}: got {inst_sha}, expected {expected_inst_sha}")

    if cert_path.endswith(".gz"):
        raw_gz = open(cert_path, "rb").read()
        raw_json = decompress_gzip_strict(raw_gz).decode("utf-8")
    else:
        raw_json = open(cert_path, "r", encoding="utf-8").read()

    cert = parse_json_no_dups(raw_json)
    require(isinstance(cert, dict), "Certificate root must be a JSON object")

    expected_keys = {"format", "instance", "instance_sha256", "T", "scale", "claimed_lb", "num_cuts", "cuts"}
    require(set(cert.keys()) == expected_keys,
            f"Certificate keys mismatch: got {sorted(cert.keys())}, expected {sorted(expected_keys)}")
    require(cert["format"] == "pesplib-flip-cert-v1", f"Unsupported certificate format: {cert['format']!r}")
    require(isinstance(cert["instance"], str) and bool(INST_NAME_RE.fullmatch(cert["instance"])),
            "Invalid instance name (must match [A-Za-z0-9_]+)")
    require(cert["instance_sha256"] == inst_sha,
            f"Certificate instance_sha256 ({cert['instance_sha256']}) != raw instance SHA-256 ({inst_sha})")

    T = check_exact_int(cert["T"], "T")
    S = check_exact_int(cert["scale"], "scale")
    claimed_lb = check_exact_int(cert["claimed_lb"], "claimed_lb")
    num_cuts = check_exact_int(cert["num_cuts"], "num_cuts")
    require(T == 60, f"Expected standard PESPlib period T=60, got {T}")
    require(S > 0, f"Scale S must be positive, got {S}")
    require(num_cuts >= 0, f"num_cuts must be non-negative, got {num_cuts}")

    cuts = cert["cuts"]
    require(isinstance(cuts, list), "cuts must be a JSON list")
    require(len(cuts) == num_cuts, f"len(cuts)={len(cuts)} != num_cuts={num_cuts}")

    red = [edges[i][5] * S for i in range(m)]
    B = 0
    total_nnz = 0
    flipped_terms = 0
    multi_gamma_terms = 0

    for c_idx, entry in enumerate(cuts):
        require(isinstance(entry, list) and len(entry) == 4,
                f"Cut {c_idx}: expected 4-element list [k, edges, gammas, flipped]")
        k = check_exact_int(entry[0], f"cut[{c_idx}].k")
        ed_list, g_list, f_list = entry[1], entry[2], entry[3]
        require(k > 0, f"Cut {c_idx}: dual multiplier k must be > 0, got {k}")
        require(isinstance(ed_list, list) and isinstance(g_list, list) and isinstance(f_list, list),
                f"Cut {c_idx}: edges, gammas, flipped must be lists")
        L = len(ed_list)
        require(L > 0 and len(g_list) == L and len(f_list) == L,
                f"Cut {c_idx}: invalid or mismatched array lengths")

        flow = {}
        seen_e = set()
        sum_bound = 0
        parsed_terms = []
        for j in range(L):
            ei = check_exact_int(ed_list[j], f"cut[{c_idx}].edges[{j}]")
            gi = check_exact_int(g_list[j], f"cut[{c_idx}].gammas[{j}]")
            fi = check_exact_int(f_list[j], f"cut[{c_idx}].flipped[{j}]")
            require(0 <= ei < m, f"Cut {c_idx}: edge index {ei} out of range [0, {m})")
            require(ei not in seen_e, f"Cut {c_idx}: duplicate edge index {ei}")
            seen_e.add(ei)
            require(gi != 0, f"Cut {c_idx}: zero gamma on edge {ei}")
            require(fi == 0 or fi == 1, f"Cut {c_idx}: flip bit must be 0 or 1, got {fi}")

            src, dst, lo, hi, span, _w = edges[ei]
            flow[dst] = flow.get(dst, 0) + gi
            flow[src] = flow.get(src, 0) - gi
            sum_bound += gi * (hi if fi == 1 else lo)
            if fi == 1:
                flipped_terms += 1
            if abs(gi) > 1:
                multi_gamma_terms += 1
            parsed_terms.append((ei, gi, fi, span))

        for v, net in flow.items():
            require(net == 0, f"Cut {c_idx}: flow conservation violated at vertex {v} (net={net})")

        alpha = (-sum_bound) % T
        require(0 < alpha < T, f"Cut {c_idx}: degenerate alpha={alpha}")

        rhs = alpha * (T - alpha)
        for ei, gi, fi, span in parsed_terms:
            if fi == 0:
                ca = (T - alpha) * gi if gi > 0 else alpha * (-gi)
            else:
                if gi > 0:
                    mag = alpha * gi
                    ca = -mag
                    rhs -= mag * span
                else:
                    mag = (T - alpha) * (-gi)
                    ca = -mag
                    rhs -= mag * span
            red[ei] -= k * ca
        B += k * rhs
        total_nnz += L

    box_repair_arcs = 0
    for i in range(m):
        if red[i] < 0:
            B += red[i] * edges[i][4]
            box_repair_arcs += 1

    # Exact Fraction verification (double-checking integer division ceiling; zero floating-point)
    frac_lb = Fraction(B, S)
    cert_lb_frac = math.ceil(frac_lb)
    cert_lb_int = (B + S - 1) // S
    if cert_lb_frac != cert_lb_int:
        raise ValueError(f"Internal ceiling mismatch: ceil(Fraction)={cert_lb_frac} != int={cert_lb_int}")
    if claimed_lb > cert_lb_int:
        raise ValueError(
            f"Claimed LB {claimed_lb} exceeds certified exact bound {cert_lb_int} (exact B/S = {B}/{S})"
        )

    return {
        "instance": cert["instance"],
        "instance_sha256": inst_sha,
        "events": n_verts,
        "activities": m,
        "T": T,
        "scale": S,
        "num_cuts": num_cuts,
        "total_nnz": total_nnz,
        "flipped_terms": flipped_terms,
        "multi_gamma_terms": multi_gamma_terms,
        "box_repair_arcs": box_repair_arcs,
        "exact_B": str(B),
        "claimed_lb": claimed_lb,
        "certified_lb": cert_lb_int,
    }


def main():
    args = sys.argv[1:]
    if len(args) == 2 and not args[0].startswith("--"):
        res = verify_single_instance(args[0], args[1])
        print(json.dumps(res, indent=2, sort_keys=True))
        return

    if len(args) >= 4 and args[0] == "--batch":
        tsv_path, raw_dir, certs_dir = args[1], args[2], args[3]
        out_path = None
        if len(args) == 6 and args[4] == "--out":
            out_path = args[5]
        elif len(args) != 4:
            raise ValueError("Usage: --batch <instances.tsv> <raw_dir> <certs_dir> [--out <receipt.json>]")

        lines = [ln.rstrip("\n") for ln in open(tsv_path, "r", encoding="utf-8") if ln.strip()]
        require(len(lines) == 23, f"Expected 23 lines in {tsv_path}, got {len(lines)}")
        results = []
        for ln in lines[1:]:
            parts = ln.split("\t")
            inst = parts[0]
            expected_sha = parts[4]
            inst_path = os.path.join(raw_dir, f"{inst}.txt")
            cert_path = os.path.join(certs_dir, f"{inst}.cert.json.gz")
            res = verify_single_instance(inst_path, cert_path, expected_inst_sha=expected_sha)
            require(res["instance"] == inst, f"Instance name mismatch: {res['instance']} != {inst}")
            results.append(res)
        payload = {
            "verifier": "pesplib_exact_python_stdlib",
            "format": "pesplib-flip-cert-v1",
            "instances_verified": len(results),
            "results": results,
        }
        out_str = json.dumps(payload, indent=2, sort_keys=True) + "\n"
        if out_path is not None:
            with open(out_path, "w", encoding="utf-8", newline="\n") as f:
                f.write(out_str)
        print(f"PYTHON_VERIFIER_OK: verified {len(results)}/22 PESPlib instances (exact int/Fraction, zero solver).")
        return

    sys.stderr.write("Usage: verify_pesplib_py.py <inst.txt> <cert.json[.gz]> | --batch <tsv> <raw_dir> <certs_dir> [--out <json>]\n")
    raise SystemExit(2)


if __name__ == "__main__":
    main()
