#!/usr/bin/env bash
# A fresh build is the default. Only third-party package caches are shared.
set -euo pipefail
cd "$(dirname "$0")"
umask 077
export PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
exec nice -n 15 python3 -B ../ops/verify/run.py "$@"
