#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export PYTHONDONTWRITEBYTECODE=1
python3 generate.py
lake build
python3 audit.py
python3 verify.py | tee verification.txt
bash paper.sh
[ "$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')" = 11 ]
if grep -Eq 'Warning|Overfull|Underfull' .typeset/main.log; then exit 1; fi
pdftotext main.pdf .typeset/plain.txt
pdfinfo main.pdf > .typeset/meta.txt
if grep -aiE '(/home/|/mnt/|d0[0-9]{3}|[A-Za-z0-9]+_[0-9]{4}|[A-Za-z]:[\\/])' .typeset/{meta,plain}.txt; then exit 1; fi
