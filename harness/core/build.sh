#!/usr/bin/env bash
# Compiles the harness against a Bitcoin Core checkout: build.sh <bitcoin-dir> <out-dir>
set -euo pipefail
core=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)

# Core's CMake build generates these. Only messages of failed assertions depend on them.
touch "$out/bitcoin-build-info.h"
cat > "$out/bitcoin-build-config.h" <<'H'
#define CLIENT_NAME "Bitcoin Core"
#define CLIENT_BUGREPORT "https://github.com/bitcoin/bitcoin/issues"
#define CLIENT_VERSION_MAJOR 0
#define CLIENT_VERSION_MINOR 0
#define CLIENT_VERSION_BUILD 0
#define CLIENT_VERSION_IS_RELEASE false
#define COPYRIGHT_YEAR 0
#define CLIENT_VERSION_STRING "0.0.0"
H

flags=(-std=c++20 -O2 -I"$core/src" -I"$out")
sources=(primitives/transaction script/script hash uint256 consensus/tx_check clientversion support/cleanse util/check util/strencodings
    crypto/hex_base crypto/hmac_sha512 crypto/ripemd160 crypto/sha1 crypto/sha256 crypto/sha512 crypto/siphash)
objects=()
pids=()
for source in "${sources[@]}"; do
    object="$out/${source//\//_}.o"
    objects+=("$object")
    "${CXX:-c++}" "${flags[@]}" -c "$core/src/$source.cpp" -o "$object" &
    pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
"${CXX:-c++}" "${flags[@]}" "$here/harness.cpp" "${objects[@]}" -o "$out/core-harness"
"${CXX:-c++}" "${flags[@]}" -pthread "$here/compact_size_exhaustive.cpp" "${objects[@]}" -o "$out/compact-size-exhaustive"
