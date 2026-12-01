#!/usr/bin/env bash

### The following section defines `realpath` to resolve symbolic links.
###
### Copyright (c) 2014 Michael Kropat
### Licensed under the terms of the MIT License (https://opensource.org/licenses/MIT)
### Original code at https://github.com/mkropat/sh-realpath

realpath() {
    canonicalize_path "$(resolve_symlinks "$1")"
}

resolve_symlinks() {
    _resolve_symlinks "$1"
}

_resolve_symlinks() {
    _assert_no_path_cycles "$@" || return

    local dir_context path
    path=$(readlink -- "$1")
    if [ $? -eq 0 ]; then
        dir_context=$(dirname -- "$1")
        _resolve_symlinks "$(_prepend_dir_context_if_necessary "$dir_context" "$path")" "$@"
    else
        printf '%s\n' "$1"
    fi
}

_prepend_dir_context_if_necessary() {
    if [ "$1" = . ]; then
        printf '%s\n' "$2"
    else
        _prepend_path_if_relative "$1" "$2"
    fi
}

_prepend_path_if_relative() {
    case "$2" in
        /* ) printf '%s\n' "$2" ;;
         * ) printf '%s\n' "$1/$2" ;;
    esac
}

_assert_no_path_cycles() {
    local target path

    target=$1
    shift

    for path in "$@"; do
        if [ "$path" = "$target" ]; then
            return 1
        fi
    done
}

canonicalize_path() {
    if [ -d "$1" ]; then
        _canonicalize_dir_path "$1"
    else
        _canonicalize_file_path "$1"
    fi
}

_canonicalize_dir_path() {
    (cd "$1" 2>/dev/null && pwd -P)
}

_canonicalize_file_path() {
    local dir file
    dir=$(dirname -- "$1")
    file=$(basename -- "$1")
    (cd "$dir" 2>/dev/null && printf '%s/%s\n' "$(pwd -P)" "$file")
}

### end of realpath code

BASE_DIR="$( dirname "$( realpath "${BASH_SOURCE[0]}" )" )"
Z3_DIR="$BASE_DIR/z3"
CVC5_DIR="$BASE_DIR/cvc5"
STAINLESS_JAR="$BASE_DIR/lib/{STAINLESS_JAR_BASENAME}"

if ! [[ -r "$STAINLESS_JAR" ]]; then
    echo "Read access for the jar file $STAINLESS_JAR is required."
    exit 1
fi

# --sun-misc-unsafe-memory-access: the lazy vals of the dependencies compiled with Scala 3.7 or older, such as
# Circe, use sun.misc.Unsafe, which Java 24+ warns about otherwise (see stainless#1893). Java 22 and older
# don't know the option.
JAVA_MAJOR=$(java -version 2>&1 | awk -F '"' '/version/ {split($2, v, "."); print v[1]; exit}')
UNSAFE_OPTS=()
if [[ "$JAVA_MAJOR" =~ ^[0-9]+$ ]] && (( JAVA_MAJOR >= 24 )); then
    UNSAFE_OPTS=(--sun-misc-unsafe-memory-access=allow)
fi

# --enable-native-access: the native Z3 interface loads Z3 through JNI, which Java 22+ warns about otherwise.
# NOTE: $JAVA_OPTS not quoted, as it may be empty!
# Cygpath necessary, see https://stackoverflow.com/a/16640483
exec env PATH="$CVC5_DIR:$Z3_DIR:$PATH" java --enable-native-access=ALL-UNNAMED "${UNSAFE_OPTS[@]}" -cp $(cygpath -w $STAINLESS_JAR) $JAVA_OPTS stainless.Main "$@"
