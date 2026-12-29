#!/usr/bin/env bash
# Run from the repository root with the haskell-ci version in REGENDATA.
set -euo pipefail

haskell-ci regenerate
python3 - <<'PY'
from pathlib import Path

path = Path(".github/workflows/haskell-ci.yml")
text = path.read_text()
events = "on:\n  - push\n  - pull_request\n"
if text.count(events) != 1:
    raise SystemExit("Haskell-CI triggers have changed. Check the generated workflow.")
text = text.replace(events, "on: workflow_call\n")
text = text.replace("#   haskell-ci regenerate\n", "#   bash .github/scripts/regenerate-ci.sh\n")
path.write_text(text)
PY
