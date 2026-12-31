// Runs Bitcoin Core's own transaction deserializer over framed inputs.
//
// Input:  frames of a 32-bit little-endian length followed by that many bytes.
// Output: one line per frame with four tab-separated fields:
//   TX_WITH_WITNESS, TX_WITH_WITNESS_P2P and TX_NO_WITNESS results, then CheckTransaction's verdict
//   on the first of them.
// A result is "-" if rejected, or the number of bytes left over and the transaction's fields.

#include <consensus/tx_check.h>
#include <consensus/validation.h>
#include <primitives/transaction.h>
#include <streams.h>

#include <cstdio>
#include <cstdlib>
#include <ios>
#include <optional>
#include <string>
#include <vector>

namespace {
template <typename Bytes>
void AppendHex(std::string& out, const Bytes& bytes)
{
    static constexpr char DIGITS[]{"0123456789abcdef"};
    for (const unsigned char c : bytes) {
        out += DIGITS[c >> 4];
        out += DIGITS[c & 15];
    }
}

std::string Dump(const CTransaction& tx)
{
    std::string out{"v" + std::to_string(tx.version)};
    for (const auto& in : tx.vin) {
        out += " i";
        AppendHex(out, in.prevout.hash.ToUint256());
        out += ":" + std::to_string(in.prevout.n) + ":";
        AppendHex(out, in.scriptSig);
        out += ":" + std::to_string(in.nSequence);
        for (const auto item : in.scriptWitness) {
            out += ",";
            AppendHex(out, item);
        }
    }
    for (const auto& txout : tx.vout) {
        out += " o" + std::to_string(static_cast<uint64_t>(txout.nValue)) + ":";
        AppendHex(out, txout.scriptPubKey);
    }
    return out + " l" + std::to_string(tx.nLockTime);
}

std::optional<CTransaction> Decode(const std::vector<unsigned char>& input, const TransactionSerParams& params, std::string& line)
{
    try {
        SpanReader reader{input};
        CTransaction tx{deserialize, params, reader};
        line += std::to_string(reader.size()) + " " + Dump(tx);

        // Whatever was accepted must serialize back to the bytes it was read from.
        std::vector<unsigned char> again;
        VectorWriter{again, 0, params(tx)};
        if (!std::ranges::equal(again, std::span{input}.first(input.size() - reader.size()))) line += " NOT-CANONICAL";
        return tx;
    } catch (const std::ios_base::failure&) {
        line += "-";
        return std::nullopt;
    }
}
} // namespace

int main()
{
    unsigned char header[4];
    std::vector<unsigned char> input;
    while (std::fread(header, 1, 4, stdin) == 4) {
        input.resize(ReadLE32(header));
        if (!input.empty() && std::fread(input.data(), 1, input.size(), stdin) != input.size()) return EXIT_FAILURE;

        std::string line;
        const auto tx{Decode(input, TX_WITH_WITNESS, line)};
        line += "\t";
        Decode(input, TX_WITH_WITNESS_P2P, line);
        line += "\t";
        Decode(input, TX_NO_WITNESS, line);
        TxValidationState state;
        line += !tx ? "\t-\n" : CheckTransaction(*tx, state) ? "\tvalid\n" : "\tinvalid\n";
        std::fwrite(line.data(), 1, line.size(), stdout);
    }
    return EXIT_SUCCESS;
}
