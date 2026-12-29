#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -ffp-contract=off -std=c++17 -shared -fPIC tick.cpp -o tick.so
