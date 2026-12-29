#!/usr/bin/env python3
"""Strict axiom checker for Lean 4.36.0 #print axioms output (ZERO assert)."""
import re
import sys

ALLOWED_AXIOMS = {"propext", "Quot.sound"}
REQUIRED_THEOREMS = [
    "PESPLibCert.circulation_mod_T",
    "PESPLibCert.flip_ineq_sound",
    "PESPLibCert.box_term_le",
    "PESPLibCert.exact_dual_bound",
    "PESPLibCert.checkCut_sound",
    "PESPLibCert.verifyCert_sound",
    "PESPLibCert.concrete_slice_feasible",
    "PESPLibCert.concrete_cert_checks",
    "PESPLibCert.concrete_slice_lower_bound",
]


def fail(msg):
    sys.stderr.write(f"AXIOM_CHECK_FAIL: {msg}\n")
    raise SystemExit(1)


def main():
    if len(sys.argv) != 2:
        fail("Usage: check_axioms_output.py <axioms.log>")
    text = open(sys.argv[1], "r", encoding="utf-8").read()
    pat_dep = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
    pat_none = re.compile(r"^'([^']+)' does not depend on any axioms$")
    seen = {}
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        m1 = pat_dep.match(line)
        m2 = pat_none.match(line)
        if m1:
            name = m1.group(1)
            axs = [a.strip() for a in m1.group(2).split(",") if a.strip()]
        elif m2:
            name = m2.group(1)
            axs = []
        else:
            fail(f"Unexpected line in CheckAxioms output: {line!r}")
        if name in seen:
            fail(f"Duplicate axiom report for theorem: {name}")
        bad = [a for a in axs if a not in ALLOWED_AXIOMS]
        if bad:
            fail(f"Forbidden axiom(s) {bad} in {name} (allowed: {sorted(ALLOWED_AXIOMS)})")
        seen[name] = axs
    missing = [t for t in REQUIRED_THEOREMS if t not in seen]
    extra = [t for t in seen if t not in REQUIRED_THEOREMS]
    if missing:
        fail(f"Missing required theorems in CheckAxioms output: {missing}")
    if extra:
        fail(f"Unexpected extra theorems in CheckAxioms output: {extra}")
    print(f"AXIOMS_STRICT_OK: verified {len(seen)} theorems; no axioms outside {sorted(ALLOWED_AXIOMS)}")


if __name__ == "__main__":
    main()
