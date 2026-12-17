#!/usr/bin/env python3
"""Fail unless a `lake check --json` / `lake comparator --json` report says:
sandboxed, accepted, every step successful, and every expected kernel ran."""
import json
import sys

REQUIRED_KERNELS = ["default", "paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]


def main() -> int:
    path = sys.argv[1]
    comparator = "--comparator" in sys.argv[2:]
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    # The report is the last JSON object on stdout.
    start = text.index('{"version"')
    data = json.loads(text[start:])

    errors = []
    if data.get("sandboxed") is not True:
        errors.append("run was not sandboxed")
    if data.get("judgement") != "accepted":
        errors.append(f"judgement is {data.get('judgement')!r}")

    report = data.get("report", {})
    kernels = report.get("kernel_reports", {})
    for name, entry in kernels.items():
        if entry.get("judgement") != "success":
            errors.append(f"kernel {name!r}: {entry.get('judgement')!r}")
    names = [n.lower() for n in kernels]
    for req in REQUIRED_KERNELS:
        if not any(req in n for n in names):
            errors.append(f"no report for kernel {req!r}")

    for step, entry in report.items():
        if isinstance(entry, dict) and "judgement" in entry and entry["judgement"] != "success":
            errors.append(f"step {step!r}: {entry['judgement']!r}")

    required_steps = ["check_axioms"]
    if comparator:
        required_steps += ["compare_statements", "build_challenge", "build_solution"]
    for step in required_steps:
        if report.get(step, {}).get("judgement") != "success":
            errors.append(f"step {step!r} missing or not successful")

    if comparator:
        with open("comparator.json", encoding="utf-8") as fh:
            expected = json.load(fh)
        cfg = report.get("config", {})
        for key in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms"):
            if cfg.get(key) != expected.get(key):
                errors.append(f"config {key!r} differs from comparator.json")
        if sorted(expected["permitted_axioms"]) != ["Classical.choice", "Quot.sound", "propext"]:
            errors.append("comparator.json permits non-standard axioms")
        if len(expected["theorem_names"]) < 17:
            errors.append("comparator.json lists fewer theorems than expected")

    print("kernels:", ", ".join(f"{k}={v.get('judgement')}" for k, v in kernels.items()))
    axioms = report.get("check_axioms", {}).get("output", {}).get("str", {}).get("string", "")
    if axioms:
        print(axioms)
    if errors:
        for e in errors:
            print(f"::error::{e}")
        return 1
    print("report OK: sandboxed, accepted, all kernels successful")
    return 0


if __name__ == "__main__":
    sys.exit(main())
