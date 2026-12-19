#!/usr/bin/env bash
# Rebuild using only authored sources and the shared dependency cache.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS.txt
mkdir -p .lake
stage=$(mktemp -d .lake/rebuild.XXXXXXXX)
trap 'rm -rf -- "$stage"' EXIT
mkdir "$stage/Papers"
cp Papers/*.lean "$stage/Papers/"
cp .gitignore README.md Papers.lean assumptions.tsv audit.py build.sh env.sh \
    lake-manifest.json lakefile.toml lean-toolchain main.tex reproduce.sh verify.py "$stage/"
export MATHLIB_PACKAGES="$PWD/.lake/packages"
"$stage/build.sh"
cmp SHA256SUMS.txt "$stage/SHA256SUMS.txt"
while read -r digest path; do
    cmp "$path" "$stage/$path"
done < SHA256SUMS.txt
echo "PASS | source-only rebuild | $(wc -l < SHA256SUMS.txt) files and manifest byte-identical"
sha256sum main.pdf axioms.txt verification.txt SHA256SUMS.txt
