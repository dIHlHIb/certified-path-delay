#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${LEAN:=lean}"
export LEAN
command -v cc >/dev/null || { echo "cc is required" >&2; exit 1; }
exec python3 -B lean/check.py
