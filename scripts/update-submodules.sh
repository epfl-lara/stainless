#!/bin/sh
exec git -C "$(dirname "$0")/.." submodule update --init --recursive
