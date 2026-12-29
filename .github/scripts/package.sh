#!/usr/bin/env bash
# Build the release bundle from the same source archive we test.
set -euo pipefail

if [[ $# != 3 || ! $1 =~ ^ghc-typelits-[a-z]+$ || ! $2 =~ ^[0-9]+(\.[0-9]+)+$ || $3 != /* ]]; then
  echo "Usage: bash $0 PACKAGE VERSION NEW_ABSOLUTE_OUTPUT_DIRECTORY" >&2
  exit 1
fi
package=$1
id=$package-$2
out=$3
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Each plugin has a single package. A bare name can select its library.
cabal sdist all --output-dir="$work"
tar -xzf "$work/$id.tar.gz" -C "$work"
cmp "$package.cabal" "$work/$id/$package.cabal"
cd "$work/$id"

# Extra and NatNormalise spawn GHC from tests and need its package environment.
HC=$(command -v ghc)
export HC
printf 'packages: .\nwrite-ghc-environment-files: always\n' > cabal.project
cabal check
cabal build all --with-compiler="$HC" --enable-tests
cabal test all --with-compiler="$HC" --enable-tests --test-show-details=direct
cabal haddock "lib:$package" --with-compiler="$HC" --haddock-for-hackage --builddir=dist-newstyle
tar -tzf "dist-newstyle/$id-docs.tar.gz" "$id-docs/$package.haddock" > /dev/null

mkdir -- "$out"
cp "$work/$id.tar.gz" "dist-newstyle/$id-docs.tar.gz" "$out/"
cd "$out"
sha256sum "$id.tar.gz" "$id-docs.tar.gz" > SHA256SUMS
