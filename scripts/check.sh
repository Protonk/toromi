#!/bin/sh
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
export TOROMI_INVOCATION_DIR="$PWD"
cd "$root/formal"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export MATHLIB_CACHE_DIR="$root/.build/mathlib-cache"
exec lake env python3 "$root/scripts/check.py" "$@"
