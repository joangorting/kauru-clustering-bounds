#!/usr/bin/env bash
set -euo pipefail
export SOURCE_DATE_EPOCH=1798675200 TZ=UTC
tectonic --version | grep -Fx "Tectonic 0.17.0"
for n in 1 2; do
    dest="$1/print$n"
    mkdir -p "$dest"
    cp paper/main.tex "$dest/"
    (
        cd "$dest"
        tectonic -C --keep-logs main.tex >transcript 2>&1 || { cat transcript; exit 1; }
        test -s main.log
        if grep -Ei "warning:|latex warning|package .*warning|missing char|missing glyph|notdef|overfull|underfull|bad box|^!" main.log transcript; then
            exit 1
        fi
    )
    cmp paper/main.pdf "$dest/main.pdf"
done
cmp "$1/print1/main.pdf" "$1/print2/main.pdf"
hash_sha256() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1"
    elif command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1"
    else
        echo "ERROR: neither shasum nor sha256sum found on PATH" >&2
        return 127
    fi
}
hash_sha256 paper/main.pdf
