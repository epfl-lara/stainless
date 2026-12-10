# Development environment for Stainless, matching the toolchain of the CI.
#
#   nix develop                      # enter the shell
#   sbt Universal/stage              # build frontends/dotty/target/universal/stage/bin/stainless-dotty
#   sbt test IntegrationTest/test    # run the test suites, as ./stainless-ci.sh does
#
# The versions are pinned to the ones of the CI, and must be kept in sync with:
#   - JDK:     .github/workflows/stainless-CI.yml (Temurin, `java-version`)
#   - sbt:     project/build.properties
# The solvers are those pinned by Inox, in inox/solvers.json: the upstream release binaries, patched
# to run on NixOS.
{
  description = "Stainless development environment, with the JDK, sbt and solvers of the CI";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  # The solver pins are in the inox submodule.
  inputs.self.submodules = true;

  outputs = { self, nixpkgs }:
    let
      # The release binaries of the solvers that the CI uses exist for x86_64 Linux only.
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      inherit (pkgs) lib fetchurl stdenv;

      # Temurin, as resolved by `actions/setup-java` for `java-version: 25`.
      jdkVersion = "25.0.5.1+2";
      jdk = pkgs.temurin-bin-25.overrideAttrs (old: {
        version = jdkVersion;
        srcs = [
          (fetchurl {
            url = "https://github.com/adoptium/temurin25-binaries/releases/download/jdk-25.0.5.1%2B2/OpenJDK25U-jdk_x64_linux_hotspot_25.0.5.1_2.tar.gz";
            hash = "sha256-dg+Rsiw+/JvRtk/5UFmCMb6CkozIB+MGkaDnoplaYsA=";
          })
          (fetchurl {
            url = "https://github.com/adoptium/temurin25-binaries/releases/download/jdk-25.0.5.1%2B2/OpenJDK25U-jmods_x64_linux_hotspot_25.0.5.1_2.tar.gz";
            hash = "sha256-3D3bLevt1XFHNiKnfoR9xmJ5WecDHwqP8XrYi49PfyA=";
          })
        ];
      });

      # The sbt launcher, which then fetches the sbt version of project/build.properties.
      sbt = stdenv.mkDerivation rec {
        pname = "sbt";
        version = "1.13.1";
        src = fetchurl {
          url = "https://github.com/sbt/sbt/releases/download/v${version}/sbt-${version}.tgz";
          hash = "sha256-SiDjbBZCttW+NO9kHS7WyMDUZOYUUoNzDVVmcW5Ag74=";
        };
        nativeBuildInputs = [ pkgs.makeWrapper ];
        installPhase = ''
          mkdir -p $out/share/sbt $out/bin
          cp -r bin conf $out/share/sbt/
          rm $out/share/sbt/bin/sbtn-* $out/share/sbt/bin/sbt.bat
          patchShebangs $out/share/sbt/bin/sbt
          makeWrapper $out/share/sbt/bin/sbt $out/bin/sbt --set-default JAVA_HOME ${jdk}
        '';
      };

      # The solvers pinned by Inox, out of their upstream releases, patched to run on NixOS.
      solvers = lib.mapAttrs (name: solver:
        let pin = solver.platforms.linux-x86_64; in
        stdenv.mkDerivation {
          pname = name;
          inherit (solver) version;
          src = fetchurl { inherit (pin) url sha256; };
          nativeBuildInputs = [ pkgs.autoPatchelfHook pkgs.unzip ];
          # Bitwuzla's "static" release still links GMP and libstdc++ dynamically.
          buildInputs = [ (lib.getLib stdenv.cc.cc) pkgs.gmp ];
          dontUnpack = true;
          dontStrip = true;
          installPhase = if pin.member == null
            then "install -Dm755 $src $out/bin/${name}"
            else "mkdir -p $out/bin && unzip -p $src '${pin.member}' > $out/bin/${name} && chmod +x $out/bin/${name}";
        }) (builtins.fromJSON (builtins.readFile ./inox/solvers.json));
    in
    {
      packages.${system} = { inherit jdk sbt; } // solvers;

      devShells.${system}.default = pkgs.mkShell {
        # curl, jq, unzip and shasum (in perl) for inox/scripts/fetch-solvers.sh, as stainless-ci.sh uses it.
        packages = [ jdk sbt pkgs.git pkgs.wget pkgs.curl pkgs.jq pkgs.unzip pkgs.perl ] ++ lib.attrValues solvers;

        JAVA_HOME = "${jdk}";

        # The native Z3 interface (ScalaZ3) extracts the Z3 libraries out of its jar and loads them
        # into the JVM, they need libstdc++.
        LD_LIBRARY_PATH = lib.makeLibraryPath [ (lib.getLib stdenv.cc.cc) ];

        # The Java options of the CI (.github/workflows/stainless-CI.yml), unless already set.
        shellHook = ''
          # Without a UTF-8 locale, the JVM cannot write the class files with non-ASCII names (of
          # shapeless, for instance), and the compilation fails. C.UTF-8 is built into glibc.
          if [ -z "''${LC_ALL-}''${LC_CTYPE-}''${LANG-}" ]; then
            export LANG=C.UTF-8
          fi
          if [ -z "''${JAVA_OPTS-}" ]; then
            export JAVA_OPTS="-Dsbt.io.implicit.relative.glob.conversion=allow -Xss512M -Xms1024M -Xmx12G -XX:MaxMetaspaceSize=2G -XX:+UseCodeCacheFlushing -XX:ReservedCodeCacheSize=768M -XX:+UseCompactObjectHeaders"
          fi
        '';
      };
    };
}
