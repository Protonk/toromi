#!/bin/sh
# The RST title, author field, math roles and hyperlinks become native article elements.
set -eu
paper_dir=$(CDPATH='' cd "$(dirname "$0")" && pwd)
source_file="$paper_dir/lifetime-observable.rst"
output=${1:-"$paper_dir/lifetime-observable.pdf"}
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
export SOURCE_DATE_EPOCH=1796747665 FORCE_SOURCE_DATE=1 TZ=UTC
identity=$(shasum -a 256 "$source_file" | cut -c1-32)
job="paper-$identity"

(
    cd "$build_dir"
    # TeX searches this directory first. Without an override, use installed TeX fonts.
    if [ -n "${DEJAVU_FONT_DIR:-}" ]; then
        for face in DejaVuSansMono.ttf DejaVuSansMono-Bold.ttf DejaVuSansMono-Oblique.ttf DejaVuSansMono-BoldOblique.ttf; do
            cp "$DEJAVU_FONT_DIR/$face" .
        done
    fi
    pandoc --from=rst --to=latex --standalone --pdf-engine=xelatex --fail-if-warnings --lua-filter="$paper_dir/lean-links.lua" \
        -V papersize=letter -V geometry=margin=0.85in -V fontsize=11pt \
        -V 'header-includes=\usepackage{float}' \
        -V 'header-includes=\makeatletter\renewcommand{\@maketitle}{\begin{center}{\LARGE\@title\par}\vspace{.5em}{\normalfont\normalsize\@author\par}\end{center}\vspace{.5em}}\makeatother' \
        -V monofont=DejaVuSansMono.ttf \
        -V 'monofontoptions=Scale=0.85,BoldFont=DejaVuSansMono-Bold.ttf,ItalicFont=DejaVuSansMono-Oblique.ttf,BoldItalicFont=DejaVuSansMono-BoldOblique.ttf' \
        -V colorlinks=true -V urlcolor=blue -V linkcolor=blue -V filecolor=blue \
        -V "pdf-trailer-id=<$identity> <$identity>" "$source_file" -o "$job.tex"
    for pass in 1 2; do
        if ! xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode "$job.tex" > run.log 2>&1; then
            tail -80 run.log >&2
            exit 1
        fi
        if grep -En -A4 'Missing character:|Overfull \\[hv]box' "$job.log" >&2; then
            exit 1
        fi
    done
    if grep -E 'undefined references|Reference .* undefined|Rerun to get' "$job.log" >&2; then
        exit 1
    fi
    pdffonts "$job.pdf" > fonts.txt
    awk 'NR > 2 && $(NF-4) != "yes" { print "Unembedded PDF font: " $0; bad=1 } END { exit (bad || NR < 3) }' fonts.txt >&2
)
cp "$build_dir/$job.pdf" "$output"
