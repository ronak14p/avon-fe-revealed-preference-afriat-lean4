#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
if [[ ! -e .lake/packages && ! -L .lake/packages ]]; then
    cache=${MATHLIB_PACKAGES:-../mathlib-cache}
    if [[ ! -d "$cache/mathlib/.lake/build/lib/lean" ]]; then
        echo 'Point MATHLIB_PACKAGES to the compiled packages directory.' >&2
        exit 1
    fi
    if [[ "$cache" != /* ]]; then cache="../$cache"; fi
    ln -s "$cache" .lake/packages
fi
source ./env.sh
lean --version | grep -F 'version 4.33.1,'
python3 audit.py prepare
for name in Core Utility Frontier Certificates Examples Staircase Representation; do
    lean -DautoImplicit=false -DwarningAsError=true \
        -o ".lake/build/lib/lean/Papers/$name.olean" "Papers/$name.lean"
done
lean -DautoImplicit=false -DwarningAsError=true -o .lake/build/lib/lean/Papers.olean Papers.lean
lean -DwarningAsError=true Audit.lean > axioms.txt
lean -DwarningAsError=true Statements.lean > statements.txt
python3 audit.py
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
    tail -35 .lake/typeset.log >&2
    exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' .lake/main.log; then
    exit 1
fi
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
[[ "$pages" == 12 ]]
echo "PDF pages $pages"
pdftotext main.pdf .lake/manuscript.txt
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
import re
files = sorted([p for p in Path('.').iterdir() if p.is_file() and p.name != 'SHA256SUMS.txt']
               + list(Path('Papers').glob('*.lean')))
for p in files + [Path('.lake/manuscript.txt')]:
    data = p.read_bytes()
    if re.search(rb'(?:/(?:home|Users)/[A-Za-z0-9_-]+|\bD-\d{4}\b|[\w.+-]+@[\w.-]+\.[a-z]{2,})', data):
        raise SystemExit(f"private identifier in {p}")
Path('SHA256SUMS.txt').write_text(''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p}\n' for p in files))
PY
sha256sum --check SHA256SUMS.txt
