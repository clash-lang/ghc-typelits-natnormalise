#!/usr/bin/env bash
set -euo pipefail

# Keep the release tooling on the same qlog revision as clash-compiler.
pipx install "git+https://github.com/QBayLogic/qlog.git@b5790d62af9a29fbbb79e5842399ee7257270b1d"
if [[ -n ${GITHUB_PATH:-} ]]; then
  echo "${PIPX_BIN_DIR:-$HOME/.local/bin}" >> "$GITHUB_PATH"
fi
