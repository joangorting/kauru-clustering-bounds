#!/usr/bin/env bash
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
TSV="$ROOT/data/upstream_sha256.tsv"

offline=0
dest="${KAURU_DATA_DIR:-$HOME/.cache/kauru_miplib}"
while [[ $# -gt 0 ]]; do
    case "$1" in
        --offline) offline=1; shift ;;
        --dir) dest="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: $0 [--offline] [--dir DIR]" >&2
            exit 0
            ;;
        *)
            echo "Unknown argument: $1" >&2
            exit 1
            ;;
    esac
done

mkdir -p "$dest"
sha_cmd() {
    if command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | awk '{print $1}'
    elif command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | awk '{print $1}'
    else
        echo "ERROR: neither shasum nor sha256sum found on PATH" >&2
        return 127
    fi
}

tail -n +2 "$TSV" | while IFS=$'\t' read -r fname expected url; do
    target="$dest/$fname"
    if [[ -f "$target" ]]; then
        actual="$(sha_cmd "$target")"
        if [[ "$actual" == "$expected" ]]; then
            echo "OK (cached) $fname $actual"
            continue
        fi
        if [[ $offline -eq 1 ]]; then
            echo "ERROR: SHA-256 mismatch for $target: got $actual expected $expected" >&2
            exit 1
        fi
        rm -f "$target"
    elif [[ $offline -eq 1 ]]; then
        echo "ERROR: missing offline cached file $target (run scripts/fetch_miplib.sh --dir \"$dest\")" >&2
        exit 1
    fi
    tmp="$target.tmp.$$"
    trap 'rm -f "$tmp"' EXIT
    curl -fsSL --retry 3 --connect-timeout 20 -o "$tmp" "$url"
    actual="$(sha_cmd "$tmp")"
    if [[ "$actual" != "$expected" ]]; then
        rm -f "$tmp"
        echo "ERROR: downloaded $fname SHA-256 mismatch: got $actual expected $expected" >&2
        exit 1
    fi
    mv "$tmp" "$target"
    trap - EXIT
    echo "OK (fetched) $fname $actual"
done
