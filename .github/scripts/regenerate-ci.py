#!/usr/bin/env python3
"""Check tested-with or regenerate the compiler jobs without changing release jobs."""

import re
import subprocess
import sys
from pathlib import Path

path = Path(".github/workflows/haskell-ci.yml")
workflow = path.read_text()
cabal, = Path(".").glob("*.cabal")

if sys.argv[1:] == ["--check"]:
    tested = re.findall(r"GHC\s*==\s*([\d.]+)", cabal.read_text())
    matrix = re.findall(r"^\s*- compiler: ghc-([\d.]+)$", workflow, re.M)
    if not tested or sorted(tested) != sorted(matrix):
        sys.exit("CI matrix differs from tested-with. Run python3 .github/scripts/regenerate-ci.py")
    sys.exit(0)
if sys.argv[1:]:
    sys.exit("Usage: regenerate-ci.py [--check]")

settings = workflow[workflow.index("\nname: "):workflow.index("\njobs:\n")]
release = workflow[workflow.index("\n  # Release checks and publication\n"):]

generated = subprocess.check_output(["haskell-ci", "github", cabal, "--stdout"], text=True)
header = generated[:generated.index("\nname: Haskell-CI\n")]
header = header.replace("#   haskell-ci regenerate\n", "#   python3 .github/scripts/regenerate-ci.py\n")
jobs = generated[generated.index("\njobs:\n  linux:\n"):]
path.write_text(header + settings + jobs.rstrip() + "\n" + release)
