#!/usr/bin/env bash

usage() {
 cat <<EOM
Usage: stainless-ci.sh [options]

  -h | -help               Print this message
  --bolts-dir       <DIR>  Directory where bolts is located (default: clones from GitHub).
  --bolts           <SETS> The sets of bolts projects to verify, separated by commas (default: all):
                             fast    all the projects but the heavy ones, QOI and ZipLex
                             ziplex  the ZipLex project
                             qoi     the QOI project
                             all     all the projects
                           For instance, --bolts fast,ziplex verifies everything but QOI.
  --bolts-project   <DIR>  Only verify this bolts project, such as qoi (overrides --bolts).
  --fast-bolts             Same as --bolts fast.
  --build-only             Only build the project, do not run tests.
  --skip-build             Do not build the project (saves time if the build is already up-to-date).
  --skip-bolts             Do not run the Bolts benchmarks.
  --skip-sbt-plugin        Do not run the sbt plugin tests.
  --skip-tests             Do not run the unit and integration tests.
  --install-solvers <DIR>  Install the solvers required for the tests (cvc5, CVC4, and z3) FOR LINUX.

EOM
}


# Run the complete CI pipeline

# Record the time to compute the total duration
TIME_BEFORE=$(date +%s)

BUILD_ONLY=false
SKIP_BOLTS=false
SKIP_BUILD=false
SKIP_SBT_PLUGIN=false
SKIP_TESTS=false

ROOT_DIR=$PWD
SBT_TEMP=$ROOT_DIR/sbt-temp
# The directory for temporary files. A caller that sets JAVA_OPTS_TMP_DIR owns the directory: the CI
# workflows keep the global directory of sbt in it, run this script several times with it, and delete
# it themselves. Otherwise the script uses a directory of its own, and deletes it at the end.
if [ -n "$JAVA_OPTS_TMP_DIR" ]; then
  OWNS_TMP_DIR=false
else
  OWNS_TMP_DIR=true
  JAVA_OPTS_TMP_DIR=$ROOT_DIR/temporary
fi
mkdir -p $JAVA_OPTS_TMP_DIR
chmod 777 $JAVA_OPTS_TMP_DIR
SBT_DIR=$ROOT_DIR/temp  # make better later
SBT=${SBT_DIR}/sbt/bin/sbt 
# The sets of bolts projects to verify: see --bolts
BOLTS_SETS=all

# First parse the options
while [[ $# -gt 0 ]]; do
  key="$1"

  case $key in
    -h|--help)
      usage
      exit 0
      ;;
    --bolts)
      BOLTS_SETS="$2"
      shift # past argument
      shift # past value
      ;;
    --fast-bolts)
      BOLTS_SETS=fast
      shift # past argument
      ;;
    --bolts-dir)
      BOLTS_DIR="$2"
      shift # past argument
      shift # past value
      ;;
    --bolts-project)
      BOLTS_PROJECT="$2"
      shift # past argument
      shift # past value
      ;;
    --build-only)
      BUILD_ONLY=true
      shift # past argument
      ;;
    --skip-bolts)
      SKIP_BOLTS=true
      shift # past argument
      ;;
    --skip-build)
      SKIP_BUILD=true
      shift # past argument
      ;;
    --skip-sbt-plugin)
      SKIP_SBT_PLUGIN=true
      shift # past argument
      ;;
    --skip-tests)
      SKIP_TESTS=true
      shift # past argument
      ;;
    --install-solvers)
      SOLVERS_DIR="$2"
      shift # past argument
      shift # past value
      ;;
    *)    # unknown option
      usage
      exit 1
      ;;
  esac
done

# The arguments of bin/external-tests.sh for each set of bolts projects to verify, one set per line
BOLTS_RUNS=()
if [ -n "$BOLTS_PROJECT" ]; then
  BOLTS_RUNS+=("--bolts-project $BOLTS_PROJECT")
else
  IFS=',' read -r -a BOLTS_SET_NAMES <<< "$BOLTS_SETS"
  if [ ${#BOLTS_SET_NAMES[@]} -eq 0 ]; then
    echo "--bolts needs at least one set of projects"
    usage
    exit 1
  fi
  for set in "${BOLTS_SET_NAMES[@]}"; do
    case $set in
      fast)   BOLTS_RUNS+=("--fast-bolts") ;;
      ziplex) BOLTS_RUNS+=("--bolts-project lexers/regex/ziplex") ;;
      qoi)    BOLTS_RUNS+=("--bolts-project qoi") ;;
      all)    BOLTS_RUNS+=("") ;;
      *)
        echo "Unknown set of bolts projects: '$set'"
        usage
        exit 1
        ;;
    esac
  done
fi

# Download the solvers
if [ -n "$SOLVERS_DIR" ]; then
  TEMP_DIR="temp"
  rm -rf "$TEMP_DIR"
  mkdir -p "$SOLVERS_DIR"
  mkdir -p "$TEMP_DIR"
  # cvc5
  wget https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.2/cvc5-Linux-x86_64-static.zip -O "$TEMP_DIR/downloaded.zip" -q
  unzip "$TEMP_DIR/downloaded.zip" -d "$TEMP_DIR"
  CVC5_DIR=$(ls "$TEMP_DIR" | grep cvc5)
  mv "$TEMP_DIR/$CVC5_DIR/bin/cvc5" "$SOLVERS_DIR/cvc5"
  chmod +x "$SOLVERS_DIR/cvc5"
  rm -rf "$TEMP_DIR"
  
  # CVC4
  wget https://github.com/CVC4/CVC4-archived/releases/download/1.8/cvc4-1.8-x86_64-linux-opt -O "$SOLVERS_DIR/cvc4" -q
  chmod +x "$SOLVERS_DIR/cvc4"

  # z3
  mkdir -p "$TEMP_DIR"
  wget https://github.com/Z3Prover/z3/releases/download/z3-5.4.1/z3-5.4.1-x64-glibc-2.39.zip -O "$TEMP_DIR/downloaded.zip" -q
  unzip "$TEMP_DIR/downloaded.zip" -d "$TEMP_DIR"
  Z3_DIR=$(ls "$TEMP_DIR" | grep z3)
  mv "$TEMP_DIR/$Z3_DIR/bin/z3" "$SOLVERS_DIR/z3"
  chmod +x "$SOLVERS_DIR/z3"
  rm -rf "$TEMP_DIR"

  echo "************** Solvers Installed **************"
  exit 0
fi

if [ "$SKIP_BUILD" = true ]; then
    echo "************** Skipping build **************"
else
    echo "************** sbt **************"
    mkdir -p $SBT_DIR
    # The launcher of the build's sbt version
    SBT_VERSION=$(sed -n 's/^sbt\.version=//p' project/build.properties)
    SBT_NAME="sbt-$SBT_VERSION.tgz"
    wget https://github.com/sbt/sbt/releases/download/v$SBT_VERSION/$SBT_NAME -O $SBT_DIR/$SBT_NAME --no-verbose
    echo "  unpack $SBT_NAME"
    cd $SBT_DIR
    tar xfz $SBT_NAME
    
    cd $ROOT_DIR
    echo "*******     $SBT sbtVersion Universal/stage ********"
    $SBT sbtVersion Universal/stage
  if [ $? -ne 0 ]; then
    echo "************** Failed to build the universal package **************"
    exit 1
  fi
  if [ "$BUILD_ONLY" = true ]; then
    echo "************** Build only done **************"
    exit 0
  fi
fi

if [ "$SKIP_TESTS" = true ]; then
  echo "************** Skipping tests **************"
else
  # Run the tests
  $SBT -batch -Dtest-parallelism=4 test
  if [ $? -ne 0 ]; then
    echo "************** Unit tests failed **************"
    exit 1
  fi

  # Run the integration tests: 4 suites at a time, 5 test cases at a time in each suite, and the VCs
  # of all of them on one pool of 20 threads. The pool is shared by the whole JVM, so it needs at
  # least as many threads as there are test cases running at once (4 * 5), or it slows the tests down.
  # The numbers are moderate on purpose: several CI jobs run at once on one machine, which has to
  # stay usable.
  $SBT -batch -Dtest-parallelism=4 -Dtestcase-parallelism=5 -Dparallel=20 IntegrationTest/test
  if [ $? -ne 0 ]; then
    echo "************** Integration tests failed **************"
    exit 1
  fi

fi

# Run the Bolts benchmarks
# if BOLTS_DIR is set, pass it to the script
if [ "$SKIP_BOLTS" = true ]; then
  echo "************** Skipping Bolts tests **************"
else
  for run in "${BOLTS_RUNS[@]}"; do
    BOLTS_ARGS=(--skip-build)
    if [ -n "$BOLTS_DIR" ]; then
      BOLTS_ARGS+=(--bolts-dir "$BOLTS_DIR")
    fi
    # Not quoted: one word per argument
    BOLTS_ARGS+=($run)
    echo "************** Bolts: bin/external-tests.sh ${BOLTS_ARGS[*]} **************"
    # bolts' run-tests.sh deletes the directory when it is done, and the next set needs it
    mkdir -p "$JAVA_OPTS_TMP_DIR"
    bash bin/external-tests.sh "${BOLTS_ARGS[@]}"
    if [ $? -ne 0 ]; then
      echo "Bolts benchmarks failed"
      exit 1
    fi
  done
fi

# Run sbt scripted 
if [ "$SKIP_SBT_PLUGIN" = true ]; then
  echo "************** Skipping sbt plugin tests **************"
else
  $SBT -batch scripted
  if [ $? -ne 0 ]; then
    echo "sbt scripted failed"
    exit 1
  fi
fi

# bash bin/build-slc-lib.sh
# if [ $? -ne 0 ]; then
#   echo "build-slc-lib.sh failed"
#   exit 1
# fi

TIME_AFTER=$(date +%s)
DURATION=$((TIME_AFTER - TIME_BEFORE))

echo ""
echo "********************************* CI PASSED! *********************************"

# Too bad we have all those `exit` commands all over place, so they do not see this cleanup!
if [ "$OWNS_TMP_DIR" = true ]; then
  rm -rf $JAVA_OPTS_TMP_DIR
fi
echo "Total time: $DURATION seconds"
