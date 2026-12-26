#!/usr/bin/env python3
"""Compare two local Lean builds. Pass the second checkout as the argument."""
from pathlib import Path
import sys
import hashlib

first = Path(__file__).resolve().parents[1]
other = Path(sys.argv[1]).resolve(strict=True)
sources = [Path(name) for name in ('Solution.lean', 'Challenge.lean', 'Wavelets.lean')]
sources += sorted(p.relative_to(first) for p in (first / "Wavelets").glob("*.lean"))
config = [Path(name) for name in ('lean-toolchain','lakefile.toml','lake-manifest.json','comparator.json','Axioms.lean')]

def digest(path):
    return hashlib.sha256(path.read_bytes()).digest()

def compare(group, paths):
    changed = [str(p) for p in paths if digest(first/p) != digest(other/p)]
    if changed:
        raise SystemExit(f"{group} differ in {changed}")
    print(f"{group}: {len(paths)} files matched byte for byte")

compare("Lean inputs and configuration",sources+config)
compare("Public Lean objects", [Path(".lake/build/lib/lean") / p.with_suffix(".olean") for p in sources])
compare("Private Lean objects", [Path(".lake/build/lib/lean") / p.with_suffix(".olean.private") for p in sources])
