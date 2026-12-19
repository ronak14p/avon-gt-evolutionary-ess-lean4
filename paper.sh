#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 TZ=UTC
mkdir -p .typeset
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=.typeset main.tex > .typeset/build.log || { tail -40 .typeset/build.log; exit 1; }
done
cp .typeset/main.pdf main.pdf
pdfinfo main.pdf | grep -E 'Title|Pages|File size'
grep -E 'Warning|Overfull|Underfull' .typeset/main.log || true
