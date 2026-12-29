#!/usr/bin/env python3
"""
Hash-verified upstream PESPlib instance fetcher (ZERO redistribution, ZERO assert).
Downloads set-01.tar.gz, set-02.tar.gz, set-03.tar.gz from TimPassLib/PESPlib,
verifies every tarball SHA-256 and every one of the 22 extracted .txt SHA-256 hashes
against data/pesplib_instances.tsv, or verifies an existing local PESPLIB_DATA_DIR offline.
"""
import hashlib
import os
import sys
import tarfile
import tempfile
import urllib.request


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def load_tsv(tsv_path):
    rows = []
    with open(tsv_path, "r", encoding="utf-8") as f:
        lines = [ln.rstrip("\n") for ln in f if ln.strip()]
    require(len(lines) == 23, f"Expected header + 22 rows in {tsv_path}, got {len(lines)}")
    hdr = lines[0].split("\t")
    require(hdr[:5] == ["instance", "set", "url", "tarball_sha256", "file_sha256"],
            f"Unexpected TSV header: {hdr}")
    for ln in lines[1:]:
        parts = ln.split("\t")
        require(len(parts) == 10, f"Malformed TSV row: {ln!r}")
        rows.append({
            "instance": parts[0],
            "set": parts[1],
            "url": parts[2],
            "tarball_sha256": parts[3],
            "file_sha256": parts[4],
        })
    return rows


def verify_dir(rows, out_dir):
    for r in rows:
        p = os.path.join(out_dir, f"{r['instance']}.txt")
        if not os.path.isfile(p):
            return False, f"Missing {p}"
        got = sha256_file(p)
        if got != r["file_sha256"]:
            return False, f"SHA-256 mismatch for {r['instance']}.txt: got {got}, expected {r['file_sha256']}"
    return True, "OK"


def main():
    args = sys.argv[1:]
    verify_only = False
    if len(args) == 3 and args[0] == "--verify-only":
        verify_only = True
        tsv_path, target_dir = args[1], args[2]
    elif len(args) == 2:
        tsv_path, target_dir = args[0], args[1]
    else:
        sys.stderr.write("Usage: fetch_pesplib.py [--verify-only] <pesplib_instances.tsv> <target_dir>\n")
        raise SystemExit(2)
    rows = load_tsv(tsv_path)

    if verify_only:
        require(os.path.isdir(target_dir), f"User-supplied PESPLIB_DATA_DIR does not exist: {target_dir}")
        ok, msg = verify_dir(rows, target_dir)
        require(ok, f"User-supplied PESPLIB_DATA_DIR failed offline hash verification (refusing to overwrite): {msg}")
        print(f"PESPLIB_DATA_VERIFIED_OFFLINE: all 22 SHA-256 digests match in {target_dir}")
        return

    os.makedirs(target_dir, exist_ok=True)
    ok, msg = verify_dir(rows, target_dir)
    if ok:
        print(f"PESPLIB_DATA_VERIFIED_OFFLINE: all 22 SHA-256 digests match in {target_dir}")
        return

    tarballs = {}
    for r in rows:
        tarballs[r["set"]] = (r["url"], r["tarball_sha256"])

    with tempfile.TemporaryDirectory(prefix="pesplib_fetch_") as tmp:
        for st in sorted(tarballs):
            url, expected_sha = tarballs[st]
            tb_path = os.path.join(tmp, f"{st}.tar.gz")
            req = urllib.request.Request(url, headers={"User-Agent": "pesplib-railway-bounds/1.0"})
            with urllib.request.urlopen(req, timeout=60) as resp, open(tb_path, "wb") as out:
                while True:
                    buf = resp.read(65536)
                    if not buf:
                        break
                    out.write(buf)
            got_sha = sha256_file(tb_path)
            require(got_sha == expected_sha,
                    f"Tarball SHA-256 mismatch for {st}: got {got_sha}, expected {expected_sha}")
            with tarfile.open(tb_path, "r:gz") as tf:
                for member in tf.getmembers():
                    require(member.isfile(), f"Non-file member in {st}: {member.name}")
                    base = os.path.basename(member.name)
                    require(base == member.name and base.endswith(".txt") and "/" not in base,
                            f"Unsafe tar member name in {st}: {member.name!r}")
                    data = tf.extractfile(member).read()
                    with open(os.path.join(target_dir, base), "wb") as out:
                        out.write(data)

    ok2, msg2 = verify_dir(rows, target_dir)
    require(ok2, f"Post-fetch verification failed: {msg2}")
    print(f"PESPLIB_DATA_FETCHED_AND_VERIFIED: all 3 tarballs & 22 SHA-256 digests verified in {target_dir}")


if __name__ == "__main__":
    main()
