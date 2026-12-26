#!/usr/bin/env python3
"""Check consistency of the recorded local outputs with the project files.

This script checks evidence integrity. It cannot certify Lean proofs.
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

project = Path(__file__).resolve().parents[1]
record = project / "verification"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read(name):
    return (record / name).read_text(encoding="utf-8")


def sha(name):
    return hashlib.sha256((project / name).read_bytes()).hexdigest()


def main():
    subprocess.run([sys.executable, "scripts/audit.py", "verification/axioms.txt"],
                   cwd=project, check=True)
    for output, files in [
        ("metadata.txt", ["Solution.lean", "Challenge.lean", "formalization.yaml"]),
        ("schema.txt", ["formalization.yaml"]),
        ("versions.txt", ["lean-toolchain", "lake-manifest.json"]),
        ("workflow.txt", [".github/workflows/lean.yml", ".github/workflows/palomar.yml",
                          "scripts/fetch_cache.sh", "scripts/compare.sh"]),
        ("sandbox.txt", ["Challenge.lean", "Solution.lean", "comparator.json"]),
    ]:
        for path in files:
            require(sha(path) in read(output), f"Digest mismatch for {path} in {output}")
    print("Hashes of the target files, metadata, workflow inputs, and toolchain agree with the reports.")
    report = read("supplement.txt")
    wanted = re.findall(r"^#print axioms (\S+)$", (project/"Supplement.lean").read_text(), re.M)
    actual = re.findall(r"^'([^']+)' depends on axioms: \[(.*)\]$", report, re.M)
    require([name for name, _ in actual] == wanted and wanted, "Supplementary report mismatch")
    for name, axioms in actual:
        require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                f"Unexpected axiom in supplementary declaration {name}")
    print(f"Matched {len(wanted)} supplementary axiom reports.")
    for name in ("build", "axioms", "comparator", "supplement", "workflow"):
        require(read(name + ".txt").endswith("exit code 0\n"), f"Nonzero exit for {name}")
    require("Your solution is okay!" in read("comparator.txt"), "Missing Comparator result")
    require("Sandbox disabled" in read("comparator.txt"), "Revisit the isolation disclosure")
    require("exit code 1" in read("sandbox.txt"), "Revisit the recorded sandbox limitation")
    print("Local Comparator accepted the targets. Sandbox startup failed as documented.")
    replay = read("paranoid.txt")
    checkers = ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"]
    for checker in checkers:
        require(f"{checker} kernel accepts the solution" in replay, f"Missing acceptance by {checker}")
    require(replay.endswith("exit code 0\n"), "Extended Comparator did not exit successfully")
    print("All six kernel verdicts are present in the extended Comparator record.")
    require(read("reexport.txt").endswith("exit code 0\n"), "Fresh export check failed")
    for line in read("exports.sha256").splitlines():
        value = line.split()[0]
        require(value in read("inventory.txt") and value in read("reexport.txt"), "Export hash mismatch")
    print("The export hashes agree across runs.")


if __name__ == "__main__":
    main()
