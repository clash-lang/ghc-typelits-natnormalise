{
  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
    clash-release.url = "github:clash-lang/clash-release";
    clash-release.inputs.nixpkgs.follows = "nixpkgs";
    clash-release.inputs.flake-utils.follows = "flake-utils";
    qlog.follows = "clash-release/qlog";
  };

  outputs = { nixpkgs, flake-utils, clash-release, qlog, ... }:
    flake-utils.lib.eachSystem [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ] (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
        release = clash-release.packages.${system}.default;
        compilers = [ "ghc948" "ghc967" "ghc984" "ghc9103" "ghc9124" "ghc9142" ];
        shells = pkgs.lib.genAttrs compilers (ghc: pkgs.mkShell {
          packages = with pkgs; [
            haskell.compiler.${ghc} cabal-install git gh python3
            qlog.packages.${system}.default release
          ];
        });
      in {
        packages.clash-release = release;
        devShells = shells // { default = shells.ghc984; };
      });
}
