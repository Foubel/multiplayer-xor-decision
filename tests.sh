#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c verification/inputs.sha256
(cd verification && sha256sum --quiet -c reports.sha256)
python3 -B examples/two_games.py
python3 -B tools/expansion.py
python3 -B tools/inspect_terms.py
