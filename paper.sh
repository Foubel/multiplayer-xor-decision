#!/bin/sh
set -eu
cd "$(dirname "$0")/article"
export SOURCE_DATE_EPOCH=1797984000 FORCE_SOURCE_DATE=1
d=$(mktemp -d)
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$d" XorGeneral.tex > "$d/build.txt" || { tail -32 "$d/build.txt"; exit 1; }
done
if grep -E 'undefined|multiply defined|Overfull|Rerun to get' "$d/XorGeneral.log"; then exit 1; fi
cp "$d/XorGeneral.pdf" XorGeneral.pdf
echo "Build log in $d"
