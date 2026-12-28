/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.SNOVA.VerificationFrontend
meta import CslibFrontier.Crypto.Computational.SNOVA.VerificationFrontend

/-!
# Tests for the SNOVA v3.0 verification frontend

These source-level clients exercise Table 4/Algorithm 2 grouped decoding, Algorithm 12's digest
concatenation and non-square reindexing, Algorithm 20's exact signature parsing and Algorithm 21's
final equality boundary. They do not instantiate SNOVA's public map or make a security claim.
-/

-- This module checks the exported SNOVA API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.SNOVAVerificationFrontend

open Cslib.Crypto Cslib.Crypto.SNOVA

/-- Non-square `q = 16` parameters (`v = 1, o = 2, l = 2, r = 3`) used across the tests. -/
private abbrev params : VerificationParams where
  encoding := .q16
  v := 1
  o := 2
  l := 2
  r := 3

/-- Odd-coefficient `q = 16` parameters (`n * l * r = 3`) exercising unused-nibble rejection. -/
private abbrev oddParams : VerificationParams where
  encoding := .q16
  v := 2
  o := 1
  l := 1
  r := 1

private def natToBytesLE (count value : ℕ) : List Byte :=
  (List.range count).map fun i =>
    ⟨value / 256 ^ i % 256, Nat.mod_lt _ (by decide)⟩

private def values (xs : List ℕ) : List (FieldElement params) :=
  xs.map fun x => ⟨x % 16, Nat.mod_lt _ (by decide)⟩

/-! ### Table 4 and Algorithm 2 -/

example : encodedByteCount .q13 16 = 8 := by decide
example : encodedByteCount .q16 3 = 2 := by decide

-- Within each byte, q = 16 decodes the low nibble before the high nibble.
example : (decodeCoefficients params 2 [0xBA]).map (fun x => x.val) = [10, 11] := by decide

-- The integer 11^16 has sixteen zero low base-11 digits and a nonzero unused quotient.
private def illegalQ11 : List Byte := natToBytesLE 7 (11 ^ 16)

example : (decodeCoefficients ({ params with encoding := .q11 }) 16 illegalQ11).map
    (fun x => x.val) = List.replicate 16 0 := by decide +kernel

example : (decodeExternal ({ params with encoding := .q11 }) 16 illegalQ11).isNone = true := by
  decide +kernel

-- A shortened final group (q = 13, Nq = 15, Nb = 7, count = 16 -> 8 bytes) accepts legal values
-- below 13 and rejects values >= 13 in the final byte.
private def legalPartialQ13 : List Byte := List.replicate 7 0 ++ [12]
private def illegalPartialQ13 : List Byte := List.replicate 7 0 ++ [13]

example : (decodeExternal ({ params with encoding := .q13 }) 16 legalPartialQ13).map
    (fun xs => xs.map (fun x => x.val)) = some (List.replicate 15 0 ++ [12]) := by decide +kernel

example : (decodeExternal ({ params with encoding := .q13 }) 16 illegalPartialQ13).isNone = true :=
  by decide +kernel

/-! ### Algorithm 12 -/

private def salt : FixedBytes 16 := fun _ => 0xC3

private def labelledXof : XOF := fun input outputBytes _ =>
  if outputBytes = 48 then 0xA1
  else if outputBytes = 64 then 0xB2
  else input.getD 0 0

example : verificationHashInputWithXof labelledXof [0x01] [0x02] salt =
    List.replicate 48 0xA1 ++ List.replicate 64 0xB2 ++ List.replicate 16 0xC3 := by decide

-- With o = 2, l = 2 and r = 3, this catches swapping either matrix axis or block axis.
example : (reorderVerificationHash params (values (List.range 12))).map (fun x => x.val) =
    [0, 2, 4, 1, 3, 5, 6, 8, 10, 7, 9, 11] := by decide

-- Cross-check the general reindexing theorem at a non-square coordinate `(i=1, i1=0, j1=2)`.
example :
    ((reorderVerificationHash params (values (List.range 12)))[1 * 2 * 3 + 0 * 3 + 2]'(by
      simp [VerificationParams.hashCoefficientCount])).val = 10 := by
  rw [getElem_reorderVerificationHash params (values (List.range 12))
    (by decide) (by decide) (by decide)]
  decide

/-! ### Algorithms 20 and 21 -/

private def payload : List Byte :=
  [0x10, 0x32, 0x54, 0x76, 0x98, 0xBA, 0xDC, 0xFE, 0x10]

private def signature : List Byte := payload ++ List.replicate 16 0xA5

example : params.signatureCoefficientCount = 18 := by decide
example : params.signaturePayloadBytes = 9 := by decide
example : params.signatureBytes = 25 := by decide
example : (decodeSignature params signature).isSome = true := by decide
example : (decodeSignature params signature).map (fun decoded =>
    (decoded.matrices 0 0 0).val) = some 0 := by decide
example : (decodeSignature params signature).map (fun decoded =>
    (decoded.matrices 2 1 2).val) = some 1 := by decide
example : (decodeSignature params signature).map (fun decoded => decoded.salt.toList) =
    some (List.replicate 16 0xA5) := by decide

-- Exact length is part of the Algorithm 20 boundary.
example : (decodeSignature params signature.dropLast).isNone = true := by decide

-- Three q = 16 coefficients use two bytes; the unused high nibble must be zero externally.
private def illegalOddSignature : List Byte := [0x21, 0xF3] ++ List.replicate 16 0

example : oddParams.signatureCoefficientCount = 3 := by decide
example : (decodeSignature oddParams illegalOddSignature).isNone = true := by decide

private def publicKey : List Byte := [0x31, 0x41]
private def wrongPublicKey : List Byte := [0x31]
private def message : List Byte := [0x59]

private def matchingEvaluator : PublicMapEvaluator params := fun pk _ =>
  if pk = publicKey then
    some (verificationHashWithXof params labelledXof publicKey message (fun _ => 0xA5))
  else
    none

example : verifyWithXof params labelledXof matchingEvaluator publicKey message signature = true :=
  by decide

-- The original key bytes reach the callback, which owns key-specific validation and rejection.
example :
    verifyWithXof params labelledXof matchingEvaluator wrongPublicKey message signature = false :=
  by decide

example : verifyWithXof params labelledXof (fun _ _ => some []) publicKey message signature =
    false := by decide

example : verifyWithXof params labelledXof (fun _ _ => none) publicKey message signature =
    false := by decide

example : verifyWithXof params labelledXof matchingEvaluator publicKey message
    signature.dropLast = false := by decide

/-! ### Materialized compiler implementations and concrete SHAKE256 boundaries -/

-- Positive witnesses: Array-backed implementations agree on multi-group, non-square, and full
-- signature inputs.
example : (decodeCoefficientsImpl ({ params with encoding := .q13 }) 16 legalPartialQ13).map
    (fun x => x.val) = List.replicate 15 0 ++ [12] := by
  rw [← decodeCoefficients_eq_decodeCoefficientsImpl]
  decide +kernel

example : legalExternalEncodingImpl .q13 16 legalPartialQ13 = true := by
  rw [← legalExternalEncoding_eq_legalExternalEncodingImpl]
  decide +kernel

example : (reorderVerificationHashImpl params (values (List.range 12))).map (fun x => x.val) =
    [0, 2, 4, 1, 3, 5, 6, 8, 10, 7, 9, 11] := by
  rw [← reorderVerificationHash_eq_reorderVerificationHashImpl]
  decide

example : (decodeSignatureImpl params signature).map (fun decoded =>
    ((decoded.matrices 2 1 2).val, decoded.salt.toList)) =
    some (1, List.replicate 16 0xA5) := by
  rw [← decodeSignature_eq_decodeSignatureImpl]
  decide

example : (shake256XOFImpl [] 0).toList = [] := by
  rw [← shake256XOF_eq_shake256XOFImpl, toList_shake256XOF]
  exact List.length_eq_zero_iff.mp (Keccak.length_shake256 [] 0)

-- Positive witness for concrete `verify` with `shake256XOF`.
example :
    verify params
      (fun pk _ => if pk = publicKey then
        some (verificationHash params publicKey message (fun _ => 0xA5))
      else none)
      publicKey message signature = true := by
  rw [verify, verifyWithXof_eq_true_iff]
  have hdec : (decodeSignature params signature).isSome = true := by decide
  obtain ⟨decoded, hdecoded⟩ := Option.isSome_iff_exists.mp hdec
  have hsalt : decoded.salt = fun _ => 0xA5 := by
    apply List.ofFn_injective
    have hlist := salt_toList_of_decodeSignature_eq_some hdecoded
    have hdrop : signature.drop params.signaturePayloadBytes = List.replicate 16 0xA5 := by decide
    simpa [FixedBytes.toList, hdrop] using hlist
  exact ⟨decoded, verificationHash params publicKey message (fun _ => 0xA5), hdecoded,
    by simp only [↓reduceIte], by simp only [verificationHash, hsalt]⟩

-- Negative and boundary witnesses: short byte strings zero-pad in `decodeCoefficientsImpl` while
-- failing `legalExternalEncodingImpl`; unused quotients, short decoded lists, malformed keys, and
-- length-mismatched evaluations are handled identically.
example : (decodeCoefficientsImpl params 4 [0xBA]).map (fun x => x.val) = [10, 11, 0, 0] := by
  rw [← decodeCoefficients_eq_decodeCoefficientsImpl]
  decide

example : legalExternalEncodingImpl .q16 4 [0xBA] = false := by
  rw [← legalExternalEncoding_eq_legalExternalEncodingImpl]
  decide

example : legalExternalEncodingImpl .q13 16 illegalPartialQ13 = false := by
  rw [← legalExternalEncoding_eq_legalExternalEncodingImpl]
  decide +kernel

example : legalExternalEncodingImpl .q11 16 illegalQ11 = false := by
  rw [← legalExternalEncoding_eq_legalExternalEncodingImpl]
  decide +kernel

example : (reorderVerificationHashImpl params (values [5, 7])).map (fun x => x.val) =
    [5, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [← reorderVerificationHash_eq_reorderVerificationHashImpl]
  decide

example : (decodeSignatureImpl params signature.dropLast).isNone = true := by
  rw [← decodeSignature_eq_decodeSignatureImpl]
  decide

example : (decodeSignatureImpl oddParams illegalOddSignature).isNone = true := by
  rw [← decodeSignature_eq_decodeSignatureImpl]
  decide

example : verify params (fun _ _ => some []) publicKey message signature = false := by
  refine Bool.eq_false_iff.mpr fun htrue => ?_
  rw [verify, verifyWithXof_eq_true_iff] at htrue
  rcases htrue with ⟨decoded, evaluated, _, heval, hhash⟩
  have hlen := congrArg List.length (Option.some.inj heval ▸ hhash)
  simp only [List.length_nil, length_verificationHashWithXof,
    VerificationParams.hashCoefficientCount] at hlen
  contradiction

example : verify params (fun _ _ => none) publicKey message signature = false := by decide
example : verify params (fun _ _ => some []) publicKey message signature.dropLast = false := by
  decide

-- Compiled execution checks exercising the `@[csimp]` SHAKE256 and Array-backed paths.
set_option linter.hashCommand false

private def nistEmptyShake256_64 : List Byte :=
  [0x46, 0xB9, 0xDD, 0x2B, 0x0B, 0xA8, 0x8D, 0x13, 0x23, 0x3B, 0x3F, 0xEB, 0x74, 0x3E,
    0xEB, 0x24, 0x3F, 0xCD, 0x52, 0xEA, 0x62, 0xB8, 0x1B, 0x82, 0xB5, 0x0C, 0x27, 0x64,
    0x6E, 0xD5, 0x76, 0x2F, 0xD7, 0x5D, 0xC4, 0xDD, 0xD8, 0xC0, 0xF2, 0x00, 0xCB, 0x05,
    0x01, 0x9D, 0x67, 0xB5, 0x92, 0xF6, 0xFC, 0x82, 0x1C, 0x49, 0x47, 0x9A, 0xB4, 0x86,
    0x40, 0x29, 0x2E, 0xAC, 0xB3, 0xB7, 0xC4, 0xBE]

#guard (shake256XOF [] 64).toList == nistEmptyShake256_64
#guard (decodeCoefficients params 4 [0xBA]).map (fun x => x.val) == [10, 11, 0, 0]
#guard legalExternalEncoding .q13 16 legalPartialQ13 == true
#guard legalExternalEncoding .q13 16 illegalPartialQ13 == false
#guard (reorderVerificationHash params (values [5, 7])).map (fun x => x.val) ==
  [5, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0]
#guard (decodeSignature params signature).map (fun d =>
  ((d.matrices 2 1 2).val, d.salt.toList)) == some (1, List.replicate 16 0xA5)
#guard (verificationHash params publicKey message salt).length == 12
#guard verificationHash params publicKey message salt !=
  verificationHash params publicKey [0x5A] salt
#guard verify params
  (fun pk _ => if pk == publicKey then
    some (verificationHash params publicKey message (fun _ => 0xA5))
  else none)
  publicKey message signature == true
#guard verify params
  (fun pk _ => if pk == publicKey then
    some (verificationHash params publicKey message (fun _ => 0xA5))
  else none)
  wrongPublicKey message signature == false

end CslibFrontierTests.Crypto.SNOVAVerificationFrontend
