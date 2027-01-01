#!/usr/bin/env bash
# Revalidate source and object hashes and run the complete declaration replay.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# < 1 )); then
    echo "Usage: $0 PRIVATE_BUILD_DIRECTORY [--expect EXPORT_SHA256]" >&2
    exit 2
fi
build=$1
shift
exec ./verify.sh --resume "$build" "$@"
