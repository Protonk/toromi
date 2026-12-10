#!/bin/sh
set -eu
paper_dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
paper_fonts=$(python3 -c 'from matplotlib import get_data_path; print(get_data_path()+"/fonts/ttf")')
exec rst2pdf --date-invariant -c "$paper_dir/lifetime-observable.rst" \
    -s "$paper_dir/paper.yaml" --font-path="$paper_fonts" \
    -o "${1:-$paper_dir/lifetime-observable.pdf}"
