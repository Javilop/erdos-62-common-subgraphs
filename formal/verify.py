#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Tagged.fresh
Tagged.palette_bound
Tagged.in_palette
Tagged.select
Tagged.seen_mem
Tagged.seen_earlier
Tagged.signature
Tagged.obstruction
Pin.earlier
Pin.inactive
Pin.unique
Pin.own
Audit.finite
Audit.identify
Audit.before'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(set(s.split(", ")) != (standard - {"Classical.choice"} if n in {"Pin.unique", "Audit.identify"} else standard) for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ("colour", "b t w = b t v", "b t w ≠ b t v"),
    ("count", "∃ t v, m ≤", "∃ t v, m + 1 ≤"),
    ("edge", "E w v ∧ b", "E v w ∧ b"),
    ("window", "u = x ∧ r = W", "u = x ∧ r = W + 1"),
    ("low", "2 * (W : ℤ) - 1 ≤", "2 * (W : ℤ) - 2 ≤"),
    ("high", "2 * (W : ℤ) + 1))", "2 * (W : ℤ) + 2))"),
    ("order", "j < k", "j ≤ k"),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
