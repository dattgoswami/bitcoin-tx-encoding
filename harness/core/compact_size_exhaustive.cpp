// Checks Bitcoin Core's ReadCompactSize and WriteCompactSize against the specification.
//
// Every 1, 3 and 5 byte encoding is read without a range check, and every value they hold is written
// back. That is all 2^32 + 2^16 + 253 of them. With the range check, every value up to MAX_SIZE and
// 2^16 beyond is read, and larger ones are sampled, because each costs a C++ exception. The 2^64
// encodings of 9 bytes are sampled too.

#include <serialize.h>
#include <streams.h>

#include <atomic>
#include <cstdio>
#include <optional>
#include <random>
#include <thread>
#include <vector>

namespace {
std::atomic<uint64_t> g_failures{0};

std::optional<uint64_t> Read(std::span<const unsigned char> bytes, bool range_check)
{
    try {
        SpanReader reader{bytes};
        const auto value{ReadCompactSize(reader, range_check)};
        return reader.empty() ? std::optional{value} : std::nullopt;
    } catch (const std::ios_base::failure&) {
        return std::nullopt;
    }
}

constexpr uint64_t LIMIT{0x02000000};

void Check(unsigned char first, uint64_t payload, size_t payload_size, uint64_t min, bool range_check = true)
{
    unsigned char bytes[9]{first};
    for (size_t i{0}; i < payload_size; ++i) bytes[1 + i] = payload >> (8 * i);
    const std::span input{bytes, 1 + payload_size};
    const uint64_t value{payload_size == 0 ? first : payload};

    const bool minimal{value >= min};
    bool ok{Read(input, /*range_check=*/false) == (minimal ? std::optional{value} : std::nullopt)};
    if (range_check) {
        ok &= Read(input, /*range_check=*/true) == (minimal && value <= LIMIT ? std::optional{value} : std::nullopt);
    }
    if (minimal) {
        unsigned char written[9];
        SpanWriter writer{std::as_writable_bytes(std::span{written}.first(input.size()))};
        WriteCompactSize(writer, value);
        ok &= std::ranges::equal(std::span{written}.first(input.size()), input);
        ok &= GetSizeOfCompactSize(value) == input.size();
    }
    if (!ok) ++g_failures;
}
} // namespace

int main()
{
    for (unsigned first{0}; first < 253; ++first) Check(first, 0, 0, 0);
    for (uint64_t payload{0}; payload <= 0xffff; ++payload) Check(253, payload, 2, 253);

    const uint64_t threads{std::max(1U, std::thread::hardware_concurrency())};
    std::vector<std::thread> pool;
    for (uint64_t t{0}; t < threads; ++t) {
        pool.emplace_back([=] {
            for (uint64_t payload{t}; payload <= 0xffffffff; payload += threads) {
                Check(254, payload, 4, 0x10000, payload <= LIMIT + 0x10000);
            }
            std::mt19937_64 rng{t};
            for (int i{0}; i < 100'000; ++i) {
                Check(254, rng() & 0xffffffff, 4, 0x10000);
                Check(255, rng() >> (rng() % 64), 8, 0x100000000);
            }
        });
    }
    for (auto& thread : pool) thread.join();
    for (uint64_t d{0}; d < 1000; ++d) {
        Check(255, 0x100000000 - 500 + d, 8, 0x100000000);
        Check(255, 0xffffffffffffffff - d, 8, 0x100000000);
    }

    std::printf("all %llu encodings of 1, 3 and 5 bytes, and a sample of those of 9 bytes: %llu failures\n",
                253ULL + (1ULL << 16) + (1ULL << 32), static_cast<unsigned long long>(g_failures.load()));
    return g_failures != 0;
}
