#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${MATHLIB:?Set MATHLIB to a populated checkout at the pinned revision}"
exec python3 -B tools/clean.py "$MATHLIB" "${1:?Supply a fresh build directory}" --jobs "${JOBS:-3}" --checkers --xz
