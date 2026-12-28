/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding
import CslibFrontier.Computability.PolyTime.FieldOps.WeightedListDecoding
import CslibFrontier.Computability.PolyTime.FieldOps.ListDecodingBinary
import CslibFrontier.Computability.PolyTime.FieldOps.BinaryExtListDecoding
import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
import CslibFrontier.Foundations.Data.Code.ListDecoding.ListRecovery

/-!
# Reed–Solomon list decoding

Independent machine formulations of Sudan, Guruswami–Sudan, weighted soft-decision, and
list-recovery decoding for Reed–Solomon codes using Roth–Ruckenstein root finding (with
field enumeration, Cantor–Zassenhaus over binary primes, and deterministic Frobenius-trace
splitting over binary extension fields). See [GuruswamiRudraSudan2019, §§12.2–12.3] for
the algorithms.
-/

register_result "reed-solomon-list-decoding" where
  title := "Polynomial-time Sudan and Guruswami–Sudan decoding with unary field size"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.FieldOps.Lawful.mem_sudanDecode_iff,
    Cslib.FieldOps.Lawful.mem_gsDecode_iff,
    Cslib.FieldOps.Lawful.length_rsDecode_mul_le,
    Cslib.FieldOps.sudanDecode_polyTime,
    Cslib.FieldOps.gsDecode_polyTime
  ]
  scope := "At n distinct points over a represented finite field, recover exactly the \
    polynomials of degree below k ≥ 1 within e errors when (n − e)² exceeds 2n(k − 1) \
    or n(k − 1), respectively, using natural subtraction. The multi-tape bounds over \
    varying prime fields charge the modulus, dimension and radius in unary and field \
    elements in binary. Enumeration costs polynomial time in the field size. Weighted \
    soft-decision decoding, list recovery, binary-prime strict PPT decoding, and \
    deterministic binary-extension decoding are registered in the companion entries below."

register_result "reed-solomon-weighted-soft-decoding-and-list-recovery" where
  title := "Polynomial-time weighted soft-decision Guruswami–Sudan decoding and list recovery"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.FieldOps.Lawful.mem_gsSoftDecode_iff,
    Cslib.FieldOps.Lawful.length_gsSoftDecode_mul_le,
    Cslib.FieldOps.Lawful.mem_rsListRecover_iff,
    Cslib.FieldOps.Lawful.length_rsListRecover_mul_le,
    Cslib.FieldOps.gsSoftDecode_polyTime,
    Cslib.FieldOps.rsListRecover_polyTime
  ]
  corollaries := [
    Cslib.Code.mem_guruswamiSudanWeighted_soft_iff,
    Cslib.Code.exists_guruswamiSudanWeighted_of_real_weights,
    Cslib.Code.exists_guruswamiSudanWeighted_soft,
    Cslib.Code.isListRecoverable_reedSolomon_of_lt,
    Cslib.Code.isListRecoverable_reedSolomon
  ]
  scope := "At distinct point-symbol pairs with nonnegative integer weights having sum S₁ \
    and squared sum S₂, recover every polynomial of degree below k ≥ 1 with weighted \
    agreement at least T whenever (k − 1) S₂ < T², and at n distinct points with lists of \
    size at most ℓ recover every polynomial disagreeing with at most e lists whenever \
    (k − 1) n ℓ < (n − e)². The uniform multi-tape bounds over prime fields charge the \
    modulus and S₁ (or n, k, e) in unary and field elements in binary. The corollaries \
    give real-weight soft decoding and combinatorial list recoverability over any finite field."

register_result "reed-solomon-list-decoding-binary-prime-ppt" where
  title := "Strict PPT Reed–Solomon list decoding, soft decoding, and list recovery over primes"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.FieldOps.sudanDecodeBin_none_lt,
    Cslib.FieldOps.mem_sudanDecodeBin_iff,
    Cslib.FieldOps.length_sudanDecodeBin_mul_le,
    Cslib.FieldOps.gsDecodeBin_none_lt,
    Cslib.FieldOps.mem_gsDecodeBin_iff,
    Cslib.FieldOps.length_gsDecodeBin_mul_le,
    Cslib.FieldOps.gsSoftDecodeBin_none_lt,
    Cslib.FieldOps.mem_gsSoftDecodeBin_iff,
    Cslib.FieldOps.length_gsSoftDecodeBin_mul_le,
    Cslib.FieldOps.rsListRecoverBin_none_lt,
    Cslib.FieldOps.mem_rsListRecoverBin_iff,
    Cslib.FieldOps.length_rsListRecoverBin_mul_le,
    Cslib.FieldOps.sudanDecodeBin_isPPT,
    Cslib.FieldOps.gsDecodeBin_isPPT,
    Cslib.FieldOps.gsSoftDecodeBin_isPPT,
    Cslib.FieldOps.rsListRecoverBin_isPPT
  ]
  scope := "Sudan, Guruswami–Sudan, weighted soft-decision, and list-recovery decoding over \
    prime fields ZMod p with p encoded in binary and security parameter secParam in unary. \
    Randomized Cantor–Zassenhaus root finding inside Roth–Ruckenstein fails (returns none) \
    with probability strictly below 2^(-secParam); on every some output the returned list \
    is exact with zero false positives and zero missing codewords. Runtime is strict \
    probabilistic polynomial time in (log p, n, k, secParam), plus unary weight sum S₁ for \
    weighted soft decoding."

register_result "reed-solomon-list-decoding-binary-extension-det" where
  title := "Deterministic polynomial-time Reed–Solomon list decoding over binary extensions"
  topic := "coding theory"
  original := true
  sources := []
  theorems := [
    Cslib.FieldOps.gf2Ops_lawful,
    Cslib.FieldOps.gf2Ops_isPolyTime,
    Cslib.FieldOps.gf2Ops_rrRootsOfSamples_ne_none,
    Cslib.FieldOps.mem_sudanDecodeGF2_iff,
    Cslib.FieldOps.length_sudanDecodeGF2_mul_le,
    Cslib.FieldOps.mem_gsDecodeGF2_iff,
    Cslib.FieldOps.length_gsDecodeGF2_mul_le,
    Cslib.FieldOps.mem_gsSoftDecodeGF2_iff,
    Cslib.FieldOps.length_gsSoftDecodeGF2_mul_le,
    Cslib.FieldOps.mem_rsListRecoverGF2_iff,
    Cslib.FieldOps.length_rsListRecoverGF2_mul_le,
    Cslib.FieldOps.sudanDecodeGF2_polyTime,
    Cslib.FieldOps.gsDecodeGF2_polyTime,
    Cslib.FieldOps.gsSoftDecodeGF2_polyTime,
    Cslib.FieldOps.rsListRecoverGF2_polyTime
  ]
  scope := "Deterministic Sudan, Guruswami–Sudan, weighted soft-decision, and list-recovery \
    decoding over binary extension fields F_{2^r} = AdjoinRoot (polyOfBits (tail ++ [true])) \
    with irreducible binary modulus of degree r = tail.length ≥ 1. Roth–Ruckenstein root \
    finding splits degree-one factors deterministically via Frobenius traces along the \
    r-element power basis, requiring zero randomness and never failing. Multi-tape runtime \
    is deterministic polynomial time in (n, k, r) (with unary weight sum S₁ for soft \
    decoding), where r = log₂ q is the modulus bit-list length."
