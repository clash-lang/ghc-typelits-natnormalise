#!/usr/bin/env bash
# Build the release archives from the same source distribution we test.
set -euo pipefail

package=$(basename ./*.cabal .cabal)
version=$(awk '/^version:/ {print $2}' "${package}.cabal")
id="${package}-${version}"
mkdir -- "${1:?Pass a new output directory}"
out=$(realpath "${1}")
work=$(mktemp -d)
trap 'rm -rf -- "${work}"' EXIT

if [[ ${GITHUB_ACTIONS:-} == true ]]; then cabal update; fi
cabal sdist all --output-dir="${out}"
tar -xzf "${out}/${id}.tar.gz" -C "${work}"
cmp "${package}.cabal" "${work}/${id}/${package}.cabal"
cd "${work}/${id}"

# Extra and NatNormalise spawn GHC from tests and need its package environment.
HC=$(command -v ghc)
export HC
printf 'packages: .\nwrite-ghc-environment-files: always\n' > cabal.project
cabal check
cabal build all --enable-tests
cabal test all --test-show-details=direct
cabal haddock "lib:${package}" --haddock-for-hackage
tar -tzf "dist-newstyle/${id}-docs.tar.gz" "${id}-docs/${package}.haddock" > /dev/null
cp "dist-newstyle/${id}-docs.tar.gz" "${out}/"
cd "${out}"
sha256sum "${id}.tar.gz" "${id}-docs.tar.gz" > SHA256SUMS
