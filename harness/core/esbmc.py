#!/usr/bin/env python3
"""Model check Bitcoin Core's CompactSize functions: esbmc.py <bitcoin-dir> <esbmc>

`GetSizeOfCompactSize`, `WriteCompactSize` and `ReadCompactSize` are copied unchanged out of
`src/serialize.h`. ESBMC then proves, for all 2^64 values and all inputs of up to 9 bytes:

- reading what was written gives back the value, except that the range check rejects it above
  `MAX_SIZE`, and `GetSizeOfCompactSize` is the size written;
- an accepted input is exactly what writing its value gives, so no other encoding is accepted.

The functions around them that read and write little-endian integers are replaced by short ones here
and are trusted. To show that the proofs can fail, they are repeated with bugs in the copied text.
"""

import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PRELUDE = """
#include <cstdint>
#include <limits>
extern "C" unsigned char nondet_uchar();
extern "C" unsigned nondet_uint();
extern "C" uint64_t nondet_u64();
extern "C" bool nondet_bool();
namespace std { struct ios_base { struct failure { failure(const char*) {} }; }; }
struct Buffer { unsigned char data[9]; unsigned size; unsigned pos; };

uint64_t get(Buffer& s, unsigned n) {
    if (s.size - s.pos < n) throw std::ios_base::failure("end of data");
    uint64_t v = 0;
    for (unsigned i = 0; i < n; ++i) v |= uint64_t(s.data[s.pos + i]) << (8 * i);
    s.pos += n;
    return v;
}
void put(Buffer& s, uint64_t v, unsigned n) {
    __ESBMC_assert(s.pos + n <= 9, "an encoding is at most 9 bytes");
    for (unsigned i = 0; i < n; ++i) s.data[s.pos + i] = (unsigned char)(v >> (8 * i));
    s.pos += n;
}
template <typename S> uint8_t ser_readdata8(S& s) { return (uint8_t)get(s, 1); }
template <typename S> uint16_t ser_readdata16(S& s) { return (uint16_t)get(s, 2); }
template <typename S> uint32_t ser_readdata32(S& s) { return (uint32_t)get(s, 4); }
template <typename S> uint64_t ser_readdata64(S& s) { return get(s, 8); }
template <typename S> void ser_writedata8(S& s, uint8_t v) { put(s, v, 1); }
template <typename S> void ser_writedata16(S& s, uint16_t v) { put(s, v, 2); }
template <typename S> void ser_writedata32(S& s, uint32_t v) { put(s, v, 4); }
template <typename S> void ser_writedata64(S& s, uint64_t v) { put(s, v, 8); }
"""

MAIN = """
int main() {
    bool range_check = nondet_bool();
#ifdef WRITE_THEN_READ
    uint64_t value = nondet_u64(), got = 0;
    Buffer s{};
    WriteCompactSize(s, value);
    __ESBMC_assert(s.pos == GetSizeOfCompactSize(value), "size");
    s.size = s.pos;
    s.pos = 0;
    bool ok = false;
    try { got = ReadCompactSize(s, range_check); ok = true; } catch (const std::ios_base::failure&) {}
    __ESBMC_assert(ok == (!range_check || value <= MAX_SIZE), "accepted unless out of range");
    __ESBMC_assert(!ok || (got == value && s.pos == s.size), "round trip");
#else
    Buffer s{};
    for (unsigned i = 0; i < 9; ++i) s.data[i] = nondet_uchar();
    s.size = nondet_uint();
    __ESBMC_assume(s.size <= 9);
    uint64_t value = 0;
    bool ok = false;
    try { value = ReadCompactSize(s, range_check); ok = true; } catch (const std::ios_base::failure&) {}
    if (ok) {
        Buffer again{};
        WriteCompactSize(again, value);
        __ESBMC_assert(again.pos == s.pos, "canonical size");
        for (unsigned i = 0; i < again.pos; ++i) __ESBMC_assert(again.data[i] == s.data[i], "canonical bytes");
        __ESBMC_assert(!range_check || value <= MAX_SIZE, "range");
    }
#endif
}
"""

# (old text, new text, the proof that has to fail)
FAULTS = [
    ("nSizeRet < 0x100000000ULL", "nSizeRet < 0xffffffffULL", "READ"),
    ("nSizeRet < 0x10000u", "nSizeRet < 0xffffu", "READ"),
    ("nSizeRet < 253", "nSizeRet <= 253", "WRITE_THEN_READ"),
    ("nSizeRet > MAX_SIZE", "nSizeRet >= MAX_SIZE", "WRITE_THEN_READ"),
]


def copied(core):
    text = Path(core, "src/serialize.h").read_text()
    parts = [next(line for line in text.splitlines() if "MAX_SIZE =" in line)]
    for start in (
        "constexpr inline unsigned int GetSizeOfCompactSize(uint64_t nSize)\n",
        "template <typename Stream>\nvoid WriteCompactSize(Stream& os, uint64_t nSize)\n",
        "template <typename Stream>\nuint64_t ReadCompactSize(Stream& is, bool range_check = true)\n",
    ):
        assert text.count(start) == 1, start
        begin = text.index(start)
        parts.append(text[begin : text.index("\n}", begin) + 2])
    return "\n".join(parts)


def verify(esbmc, source, proof):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work, "compact_size.cpp")
        path.write_text(PRELUDE + source + MAIN)
        done = subprocess.run([esbmc, path, "--std", "c++17", "--unwind", "10", f"-D{proof}"], capture_output=True, text=True, timeout=100)
    output = done.stdout + done.stderr
    for verdict in ("SUCCESSFUL", "FAILED"):
        if f"VERIFICATION {verdict}" in output:
            return verdict
    sys.exit(output)


def main():
    core, esbmc = sys.argv[1:]
    source = copied(core)
    jobs = [("Core's text", source, proof, "SUCCESSFUL") for proof in ("WRITE_THEN_READ", "READ")]
    for old, new, proof in FAULTS:
        assert source.count(old) == 1, old
        jobs.append((f"with {new}", source.replace(old, new), proof, "FAILED"))
    with ThreadPoolExecutor() as pool:
        verdicts = list(pool.map(lambda job: verify(esbmc, job[1], job[2]), jobs))
    for (name, _, proof, want), got in zip(jobs, verdicts):
        print(f"{'ok' if got == want else 'UNEXPECTED':10} {proof}, {name}: {got}")
    sys.exit(any(got != job[3] for job, got in zip(jobs, verdicts)))


if __name__ == "__main__":
    main()
