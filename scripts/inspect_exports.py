#!/usr/bin/env python3
"""Inventory axioms and target declarations in Lean 4.35.0 Comparator exports.

Run with paths to the Challenge and Solution NDJSON exports, in that order.
This is a supplementary inventory, not a proof-term checker.
"""
import hashlib
import json
from pathlib import Path
import sys

config = json.loads((Path(__file__).resolve().parents[1] / 'comparator.json').read_text())
targets = set(config['theorem_names'])
allowed = set(config['permitted_axioms'])


def inspect(role, path):
    names = {0: ""}
    axioms = set()
    seen = set()
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":', b'{"meta":')):
                continue
            obj = json.loads(line)
            if "meta" in obj:
                print(role, obj["meta"]["lean"])
            elif "in" in obj:
                piece = obj.get("str", obj.get("num"))
                if not piece:
                    continue
                prev = names.get(piece["pre"], "?")
                token = str(piece.get("str", piece.get("num", "?")))
                names[obj["in"]] = f"{prev}.{token}" if prev else token
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            elif "thm" in obj:
                name = names.get(obj["thm"]["name"])
                if name in targets:
                    seen.add(name)
    print("SHA256", digest.hexdigest())
    print("Named theorems", sorted(seen))
    print("Axiom declarations", sorted(axioms))
    expected = allowed | ({"sorryAx"} if role == "Challenge" else set())
    if seen != targets or axioms != expected:
        raise SystemExit(f"Unexpected {role} inventory")


if len(sys.argv) != 3:
    raise SystemExit("usage: python3 scripts/inspect_exports.py CHALLENGE.ndjson SOLUTION.ndjson")
inspect("Challenge", sys.argv[1])
inspect("Solution", sys.argv[2])
print("The reference placeholder axiom is absent from the solution export.")
