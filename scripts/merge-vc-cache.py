#!/usr/bin/env python3
"""Merge VC cache files (vccachehash.bin) into one.

A cache file of Stainless's default (hash) VC cache is a sequence of SHA-256 digests, one per
verification condition proven valid, with no header. Merging files is therefore concatenating
their digests and removing the duplicates. A digest cut short at the end of a file, as left by a
process killed while writing, is dropped: the digests appended after it would otherwise be read
shifted, and never match.

Usage: merge-vc-cache.py OUTPUT INPUT...   (missing inputs are skipped with a warning)
"""

import os
import sys

DIGEST_SIZE = 32  # SHA-256


def digests(path):
    with open(path, "rb") as f:
        data = f.read()
    whole = len(data) - len(data) % DIGEST_SIZE
    if whole != len(data):
        print(f"warning: {path}: dropped a truncated digest of {len(data) - whole} bytes", file=sys.stderr)
    return [data[i:i + DIGEST_SIZE] for i in range(0, whole, DIGEST_SIZE)]


def main(argv):
    if len(argv) < 3:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    output, inputs = argv[1], argv[2:]
    seen = set()
    merged = []
    for path in inputs:
        if not os.path.isfile(path):
            print(f"warning: {path}: no such file, skipped", file=sys.stderr)
            continue
        found = digests(path)
        new = 0
        for d in found:
            if d not in seen:
                seen.add(d)
                merged.append(d)
                new += 1
        print(f"{path}: {len(found)} digests, {new} new")
    os.makedirs(os.path.dirname(os.path.abspath(output)), exist_ok=True)
    with open(output, "wb") as f:
        f.write(b"".join(merged))
    print(f"{output}: {len(merged)} digests, {len(merged) * DIGEST_SIZE} bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
