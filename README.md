# ghc-typelits-natnormalise

[![Build Status](https://github.com/clash-lang/ghc-typelits-natnormalise/actions/workflows/haskell-ci.yml/badge.svg?branch=master)](https://github.com/clash-lang/ghc-typelits-natnormalise/actions)
[![Hackage](https://img.shields.io/hackage/v/ghc-typelits-natnormalise.svg)](https://hackage.haskell.org/package/ghc-typelits-natnormalise)

A type checker plugin for GHC that can solve _equalities_ and _inequalities_
of types of kind `Nat`, where these types are either:

* Type-level naturals
* Type variables
* Applications of the arithmetic expressions `(+,-,*,^)`.

It solves these equalities by normalising them to _sort-of_
`SOP` (Sum-of-Products) form, and then perform a
simple syntactic equality.

For example, this solver can prove the equality between:

```
(x + 2)^(y + 2)
```

and

```
4*x*(2 + x)^y + 4*(2 + x)^y + (2 + x)^y*x^2
```

Because the latter is actually the `SOP` normal form
of the former.

To use the plugin, add

```
{-# OPTIONS_GHC -fplugin GHC.TypeLits.Normalise #-}
```

To the header of your file.

## Contributing

Run `nix develop` for GHC 9.8.4, Cabal, qlog and
[`clash-release`](https://github.com/clash-lang/clash-release). To switch GHC, use
`nix develop .#ghc9103`. Available shells are `ghc948`, `ghc967`, `ghc984`,
`ghc9103`, `ghc9124` and `ghc9142`.

Build before testing so GHC can find the plugins on a fresh checkout.

```sh
cabal build all --enable-tests
cabal test all
```

CI reads the GHC versions directly from `tested-with` in `ghc-typelits-natnormalise.cabal`
using [get-tested](https://github.com/Kleidukos/get-tested). Edit that list to change the CI matrix.

For user-visible changes, [add a changelog entry with qlog](RELEASING.md#changelog-entries) in your PR.
