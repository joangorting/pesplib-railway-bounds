#!/usr/bin/env python3
"""Verify structural Name-tuple coverage and declaration counts of leanexport NDJSON (ZERO assert)."""
import json
import sys


def fail(msg):
    sys.stderr.write(f"NDJSON_CHECK_FAIL: {msg}\n")
    raise SystemExit(1)


def main():
    if len(sys.argv) < 3:
        fail("Usage: check_ndjson_export.py <file.ndjson> <target1> [target2 ...]")
    ndjson_path = sys.argv[1]
    targets = sys.argv[2:]
    names = {0: ()}
    decl_names = set()
    top_level = 0
    ctors = 0
    recs = 0
    quots = 0
    for lineno, raw in enumerate(open(ndjson_path, "r", encoding="utf-8"), 1):
        raw = raw.strip()
        if not raw:
            continue
        o = json.loads(raw)
        if "in" in o:
            if "str" in o:
                pre = names.get(o["str"]["pre"], ())
                names[o["in"]] = pre + (o["str"]["str"],)
            elif "num" in o:
                pre = names.get(o["num"]["pre"], ())
                names[o["in"]] = pre + (str(o["num"]["i"]),)
        elif "axiom" in o:
            nm = names.get(o["axiom"]["name"], ())
            decl_names.add(nm)
            top_level += 1
        elif "def" in o:
            nm = names.get(o["def"]["name"], ())
            decl_names.add(nm)
            top_level += 1
        elif "thm" in o:
            nm = names.get(o["thm"]["name"], ())
            decl_names.add(nm)
            top_level += 1
        elif "opaque" in o:
            nm = names.get(o["opaque"]["name"], ())
            decl_names.add(nm)
            top_level += 1
        elif "inductive" in o:
            ind = o["inductive"]
            top_level += 1
            for t in ind.get("types", []):
                decl_names.add(names.get(t["name"], ()))
            for c in ind.get("ctors", []):
                decl_names.add(names.get(c["name"], ()))
                ctors += 1
            for r in ind.get("recs", []):
                decl_names.add(names.get(r["name"], ()))
                recs += 1
        elif "quot" in o:
            quots += 1
            for qn in (("Quot",), ("Quot", "mk"), ("Quot", "lift"), ("Quot", "ind")):
                decl_names.add(qn)
    for tgt in targets:
        tup = tuple(tgt.split("."))
        if tup not in decl_names:
            fail(f"Required target missing from NDJSON export: {tgt}")
    if ("Classical", "choice") in decl_names:
        fail("Classical.choice unexpectedly present in NDJSON export!")
    print(
        f"NDJSON_EXPORT_OK: targets={len(targets)} unique_decls={len(decl_names)}, "
        f"top_level={top_level}, ctors={ctors}, recs={recs}, quots={quots}"
    )


if __name__ == "__main__":
    main()
