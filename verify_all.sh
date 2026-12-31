#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

case "$#:$*" in
    0:) mode=full ;;
    1:--quick) mode=quick ;;
    *) echo "Usage: ./verify_all.sh [--quick]" >&2; exit 1 ;;
esac

export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798675200 PYTHONUTF8=1
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}" MKL_NUM_THREADS="${MKL_NUM_THREADS:-1}"
export VECLIB_MAXIMUM_THREADS="${VECLIB_MAXIMUM_THREADS:-1}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
export TAMPER_WORKERS="${TAMPER_WORKERS:-4}" PYTHONDONTWRITEBYTECODE=1
unset PYTHONHOME PYTHONPATH PYTHONOPTIMIZE LEAN_PATH LEAN_SRC_PATH

check_sha256_manifest() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 -c "$1"
    elif command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c "$1"
    else
        echo "ERROR: neither shasum nor sha256sum found on PATH" >&2
        return 127
    fi
}
export ASAN_OPTIONS=halt_on_error=1:abort_on_error=1:quarantine_size_mb=16:malloc_context_size=1
export UBSAN_OPTIONS=halt_on_error=1:abort_on_error=1

toolchain="leanprover--lean4---v4.36.0"
for d in "${LEAN_BIN:-}" "$HOME/.elan/toolchains/$toolchain/bin"; do
    if [[ -n "$d" && -x "$d/nanoda_bin" ]]; then
        export PATH="$(cd "$d" && pwd):$PATH"
        break
    fi
done

export KAURU_DATA_DIR="${KAURU_DATA_DIR:-$HOME/.cache/kauru_miplib}"
out="$(mktemp -d "${TMPDIR:-/tmp}/kauru.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT

echo "kauru-clustering-bounds v1.0.0 ($mode)"
python3 -IB audit/guard.py inventory .
cp MANIFEST.sha256 "$out/original.manifest"
scripts/fetch_miplib.sh --offline --dir "$KAURU_DATA_DIR"
audit/build.sh "$out" "$mode"
python3 -IB scripts/check_cayley_menger.py --lean-data lean/KauruData.lean --out-json "$out/cayley_menger.json" >"$out/cayley_menger.log"

if [[ "$mode" == "full" ]]; then
    audit/kernels.sh "$out" >"$out/kernels.log" 2>&1 &
    kernel_pid=$!
    audit/typeset.sh "$out" >"$out/typeset.log" 2>&1 &
    typeset_pid=$!

    "$out/verify_A" --data-dir "$KAURU_DATA_DIR" --lean-data lean/KauruData.lean \
        --pins data/upstream_sha256.tsv --out-json "$out/verify_A.json" >"$out/verify_A.log"
    python3 -IB verify/verify_py.py --data-dir "$KAURU_DATA_DIR" --lean-data lean/KauruData.lean \
        --pins data/upstream_sha256.tsv --out-json "$out/verify_B.json" >"$out/verify_B.log" &
    py_pid=$!
    "$out/verify_SA" --data-dir "$KAURU_DATA_DIR" --lean-data lean/KauruData.lean \
        --pins data/upstream_sha256.tsv --out-json "$out/verify_SA.json" >"$out/verify_SA.log" &
    sa_pid=$!

    wait "$py_pid"
    wait "$sa_pid"
    wait "$kernel_pid" || { cat "$out/kernels.log"; exit 1; }
    wait "$typeset_pid" || { cat "$out/typeset.log"; exit 1; }
    cat "$out/kernels.log" "$out/typeset.log"

    python3 -IB audit/tamper.py . "$out" "$KAURU_DATA_DIR" >"$out/tamper_std.log" &
    t_std=$!
    python3 -O -IB audit/tamper.py . "$out" "$KAURU_DATA_DIR" >"$out/tamper_opt.log" &
    t_opt=$!
    wait "$t_std" || { cat "$out/tamper_std.log"; exit 1; }
    wait "$t_opt" || { cat "$out/tamper_opt.log"; exit 1; }
    cat "$out/tamper_std.log" "$out/tamper_opt.log"
else
    "$out/verify_A" --data-dir "$KAURU_DATA_DIR" --lean-data lean/KauruData.lean \
        --pins data/upstream_sha256.tsv --out-json "$out/verify_A.json" >"$out/verify_A.log"
    python3 -IB verify/verify_py.py --data-dir "$KAURU_DATA_DIR" --lean-data lean/KauruData.lean \
        --pins data/upstream_sha256.tsv --out-json "$out/verify_B.json" >"$out/verify_B.log"
fi

if [[ "$mode" == "full" ]]; then
    python3 -IB audit/guard.py parity . "$out" "$mode" --require-tamper-receipts
else
    python3 -IB audit/guard.py parity . "$out" "$mode"
fi
cmp "$out/original.manifest" MANIFEST.sha256
check_sha256_manifest MANIFEST.sha256 >"$out/manifest.check"
echo "PASS $mode"
