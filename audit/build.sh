#!/usr/bin/env bash
set -euo pipefail
out="$1"
mode="${2:-full}"
cxx="${CXX:-clang++}"
flags=(-std=c++20 -O2 -Wall -Wextra -Werror)
gmp=()
if [[ -n "${GMP_INCLUDE:-}" ]]; then
    gmp+=("-I${GMP_INCLUDE}")
    if [[ -n "${GMP_LIB_DIR:-}" ]]; then
        gmp+=("-L${GMP_LIB_DIR}" "-Wl,-rpath,${GMP_LIB_DIR}")
    fi
else
    for prefix in "$HOME/.local" /opt/homebrew /usr/local; do
        if [[ -f "$prefix/include/gmp.h" ]]; then
            gmp+=("-I$prefix/include" "-L$prefix/lib" "-Wl,-rpath,$prefix/lib")
            break
        fi
    done
fi
gmp+=("${GMP_LIB:--lgmp}" -lz)
"$cxx" "${flags[@]}" -ftrapv verify/verify_gmp.cpp "${gmp[@]}" -o "$out/verify_A" &
pid_a=$!
if [[ "$mode" == "full" ]]; then
    "$cxx" "${flags[@]}" -DKAURU_VERIFIER_TAG=\"SA_cpp_gmp_asan_ubsan_exact_Q\" \
        -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer \
        verify/verify_gmp.cpp "${gmp[@]}" -o "$out/verify_SA" &
    pid_sa=$!
    wait "$pid_sa"
fi
wait "$pid_a"
