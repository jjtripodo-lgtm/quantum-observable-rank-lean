#!/usr/bin/env python3
"""Replay all local theorem modules from source with Lean's kernel checks.

Run via 'lake env python3 replay.py' after fetching the pinned mathlib
dependency artifacts (or building them from source). Local objects go into
a fresh temporary directory, never into the dependency cache.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

cwd = Path(__file__).resolve().parent
sources = {p.stem: p for p in cwd.glob("*.lean") if p.stem != "lakefile"}
dependencies = {
    m: set(re.findall(r"^import (\w+)", p.read_text(), re.M)) & sources.keys()
    for m, p in sources.items()
}
done = set()
with tempfile.TemporaryDirectory(prefix="theorem-a-replay-") as build:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        filter(None, [build, os.environ.get("LEAN_PATH", "")])
    ))
    while len(done) < len(sources):
        ready = sorted(m for m in sources.keys()-done if dependencies[m] <= done)
        if not ready:
            raise SystemExit("Unresolved local import cycle")
        for m in ready:
            result = subprocess.run(
                ["lean", "--trust=0", "-DwarningAsError=true", "--root=" + str(cwd),
                 "-o", str(Path(build)/(m+".olean")), str(sources[m])],
                cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
            )
            print(result.stdout, end="", flush=True)
            if result.returncode or re.search(r"\bsorryAx\b|\bLean\.ofReduceBool\b", result.stdout):
                raise SystemExit(f"Replay failed: {m} ({result.returncode})")
            done.add(m)
            print("PASS", m, flush=True)
print("ALL PASS", len(done))
