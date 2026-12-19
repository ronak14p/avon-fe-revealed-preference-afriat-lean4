"""Check dependency identities, coverage and transitive Lean dependencies."""
from pathlib import Path
from subprocess import check_output
import csv
import json
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
sources = sorted(Path("Papers").glob("*.lean"))
names = {}
for p in sources:
    text = p.read_text()
    if text.count("namespace RP") != 1 or text.count("end RP") != 1:
        raise SystemExit(f"unexpected namespace in {p}")
    for n in re.findall(r"^theorem (\w+)", text, re.M):
        if n in names:
            raise SystemExit(f"duplicate theorem {n}")
        names[n] = p.stem
    if len(re.findall(r"\b(?:theorem|lemma)\b", text)) != sum(m == p.stem for m in names.values()):
        raise SystemExit(f"unindexed proof in {p}")

if sys.argv[1:] == ["prepare"]:
    for pkg in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        loc = Path(".lake/packages") / pkg["name"]
        head = check_output(["git", "-C", str(loc), "rev-parse", "HEAD"], text=True).strip()
        if head != pkg["rev"]:
            raise SystemExit(f"cache revision mismatch for {loc}")
    for target, command in [("Audit", "#print axioms"), ("Statements", "#check")]:
        Path(target+".lean").write_text("import Papers\n\n" +
            "".join(f"{command} RP.{n}\n" for n in names))
    bad = r"\b(sorry|admit|axiom|native_decide|unsafe|opaque|implemented_by|extern)\b"
    for p in [*sources, *Path(".").glob("*.lean")]:
        if re.search(bad, p.read_text()):
            raise SystemExit(f"forbidden construct in {p}")
    print(f"Cache pinned. Indexed {len(names)} theorem declarations.")
    sys.exit()

lines = Path("axioms.txt").read_text().splitlines()
if not names or len(lines) != len(names):
    raise SystemExit("audit length mismatch")
used = set()
for n, line in zip(names, lines, strict=True):
    match = re.fullmatch(r"'RP\.(\w+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
    if not match or match[1] != n:
        raise SystemExit(f"unexpected output for {n}: {line}")
    if match[2]:
        used.update(match[2].split(", "))
if used - allowed:
    raise SystemExit(f"disallowed dependencies {used - allowed}")
with open("assumptions.tsv", newline="") as f:
    ledger = list(csv.DictReader(f, delimiter="\t"))
if len(ledger) != len(names) or {r["theorem"]: r["module"] for r in ledger} != names:
    raise SystemExit("assumption ledger is incomplete")
if any(not all(row.values()) for row in ledger):
    raise SystemExit("blank ledger field")
signatures = dict(re.findall(r"^RP\.(\w+) (.*?)(?=^RP\.|\Z)",
                             Path("statements.txt").read_text(), re.S | re.M))
if set(signatures) != set(names) or any(
        " ".join(signatures[r["theorem"]].split()) != r["lean_signature"] for r in ledger):
    raise SystemExit("formal signature mismatch in ledger")
print(f"PASS | {len(names)} proofs | {len(ledger)} ledger entries | {', '.join(sorted(used))}")
