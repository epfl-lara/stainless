#!/bin/sh
set -eu

CDPATH= cd "$(dirname "$0")/.."
changes=$(git status --porcelain --untracked-files=normal --ignore-submodules=none)
if [ -n "$changes" ]; then
  printf '%s\n' "Aborting pull because the checkout has pending changes." "$changes" >&2
  exit 1
fi

git fetch
git merge --ff-only '@{upstream}'
exec ./scripts/update-submodules.sh
