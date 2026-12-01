#!/usr/bin/env bash

set -e

# --fast: all the projects but the two heavy ones, QOI and ZipLex
if [[ "$1" == "--fast" ]]; then
  FAST_BOLTS=true
  shift # past argument
fi
# --project <path>: only verify this bolts project (such as qoi)
if [[ "$1" == "--project" ]]; then
  PROJECT="$2"
  shift 2
fi

# TEST_DIR should exist
TEST_DIR=$1
echo "Moving to $TEST_DIR"
# mkdir -p "$TEST_DIR"
cd "$TEST_DIR" || exit 1


if [[ -d "bolts" ]]; then
  echo "Found bolts directory in $TEST_DIR!"
  cd bolts
  # We do not pull so that we can run the 
  # git pull || exit 1 
else
  git clone https://git:git@github.com/epfl-lara/bolts
  cd bolts || exit 1
fi

if [[ -n "$PROJECT" ]]; then
  echo "Only verifying the bolts project $PROJECT"
  bash ./run-one-test.sh stainless-dotty "$PROJECT"
elif [[ "$FAST_BOLTS" = true ]]; then
  echo "Running the fast bolts tests: all the projects but QOI and ZipLex"
  bash ./run-tests.sh --fast stainless-dotty
else
  bash ./run-tests.sh stainless-dotty
fi

cd ../.. || true
