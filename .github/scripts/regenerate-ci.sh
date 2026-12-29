#!/usr/bin/env bash
# Keep the compiler jobs at the top level so branch protection sees their names.
set -euo pipefail

python3 - <<'PY'
import subprocess
from pathlib import Path

path = Path(".github/workflows/haskell-ci.yml")
workflow = path.read_text()
settings = workflow[workflow.index("\nname: "):workflow.index("\njobs:\n")]
release = workflow[workflow.index("\n  # Release checks and publication\n"):]

cabal, = Path(".").glob("*.cabal")
generated = subprocess.check_output(["haskell-ci", "github", cabal, "--stdout"], text=True)
header = generated[:generated.index("\nname: Haskell-CI\n")]
header = header.replace("#   haskell-ci regenerate\n", "#   bash .github/scripts/regenerate-ci.sh\n")
jobs = generated[generated.index("\njobs:\n  linux:\n"):]
path.write_text(header + settings + jobs.rstrip() + "\n" + release)
PY
