{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    qlog.url = "github:QBayLogic/qlog";
    qlog.inputs.nixpkgs.follows = "nixpkgs";
    qlog.inputs.flake-utils.follows = "flake-utils";
  };

  outputs = { nixpkgs, flake-utils, qlog, ... }:
    flake-utils.lib.eachSystem [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ] (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        changelog = qlog.packages.${system}.default;
        compilers = [ "ghc948" "ghc967" "ghc984" "ghc9103" "ghc9124" "ghc9142" ];
        shells = pkgs.lib.genAttrs compilers (ghc: pkgs.mkShell {
          packages = with pkgs; [ haskell.compiler.${ghc} cabal-install git gh python3 changelog ];
        });
      in {
        packages.qlog = changelog;
        packages.cabal = pkgs.cabal-install;
        devShells = shells // { default = shells.ghc984; };
      });
}
