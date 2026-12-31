import TxEncoding.Theorems

/-! Prints the axioms behind each result. Only Lean's own three may appear. -/

open TxEncoding

#print axioms readCompactSize_exact
#print axioms coreDecode_exact
#print axioms legacyDecode_exact
#print axioms rustDecode_exact
#print axioms core_canonical
#print axioms core_roundTrip
#print axioms core_zeroInput_not_roundTrip
#print axioms encode_prefixFree
#print axioms encodeBasic_injective
#print axioms coreP2P_iff
#print axioms rust_iff_core
#print axioms rust_zeroInput_core_rejects
#print axioms never_differ
#print axioms consensus_agreement
#print axioms encodings_overlap
#print axioms overlap_reads_two_ways
#print axioms encodeBasic_length_ge
#print axioms size64
