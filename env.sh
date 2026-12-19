export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
export LEAN_NUM_THREADS=3 SOURCE_DATE_EPOCH=1704067200
export TZ=UTC LC_ALL=C.UTF-8
mkdir -p .lake/build/lib/lean/Papers
export LEAN_PATH=".lake/build/lib/lean"
for d in .lake/packages/*; do
    LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
