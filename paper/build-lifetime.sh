#!/bin/sh
set -eu
paper_dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
paper_fonts=$(python3 -c 'from matplotlib import get_data_path; print(get_data_path()+"/fonts/ttf")')
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
if ! rst2pdf --date-invariant -c "$paper_dir/lifetime-observable.rst" \
    -s "$paper_dir/paper.yaml" --font-path="$paper_fonts" \
    -o "$build_dir/paper.pdf" > "$build_dir/typeset.log" 2>&1; then
    cat "$build_dir/typeset.log" >&2
    exit 1
fi
cat "$build_dir/typeset.log" >&2
if grep -Eiq '\[(warning|error|critical)\]|\((warning|error|severe)/[0-9]\)' "$build_dir/typeset.log"; then
    exit 1
fi
cp "$build_dir/paper.pdf" "${1:-$paper_dir/lifetime-observable.pdf}"
