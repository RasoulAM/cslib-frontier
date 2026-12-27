/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.Keccak

/-!
# SNOVA v3.0 verification frontend

This module formalizes the byte-level part of SNOVA v3.0 verification ([SNOVA2026], Algorithms 2,
12, 20 and 21). It implements the eight grouped base-`q` encodings from Table 4, including the
legality check for externally supplied signatures; computes the verification hash from the
48-byte public-key digest, 64-byte message digest and final 16-byte salt; applies Algorithm 12's
`o × l × r` reindexing; and parses Algorithm 20's signature matrices.

`verifyWithXof` exposes Algorithm 21's remaining public-map boundary as a callback. The callback
receives the original public-key bytes and decoded signature matrices, and may reject a malformed
public key. Verification accepts exactly when its result equals the complete Algorithm 12 hash.
This module does not define public-key expansion or the twisted public map, and makes no claim
about MBS, EUF-CMA, ROM/QROM security or any reductionist security theorem. Section 6.2 of the
SNOVA specification explicitly says that no general reductionist security proof is known.

## Main definitions

* `Cslib.Crypto.SNOVA.Encoding`: the eight Table 4 grouped base-`q` encodings.
* `Cslib.Crypto.SNOVA.decodeCoefficients`, `Cslib.Crypto.SNOVA.decodeExternal`: Algorithm 2
  decoding without and with the external-input legality check.
* `Cslib.Crypto.SNOVA.verificationHashWithXof`: Algorithm 12 with an explicit typed-length XOF.
* `Cslib.Crypto.SNOVA.decodeSignature`: Algorithm 20's exact signature parser.
* `Cslib.Crypto.SNOVA.verifyWithXof`: Algorithm 21's verification equation with a supplied
  public-map evaluator.

## Main results

* `Cslib.Crypto.SNOVA.length_decodeCoefficients`: Algorithm 2 produces exactly the requested
  number of field elements across full and shortened groups.
* `Cslib.Crypto.SNOVA.getElem_reorderVerificationHash`: Algorithm 12's reindexing maps
  `d[i * r * l + j1 * l + i1]` to `mh[i * l * r + i1 * r + j1]`.
* `Cslib.Crypto.SNOVA.salt_toList_of_decodeSignature_eq_some`: Algorithm 20 extracts the exact
  final 16 bytes of the signature as the salt.

## Implementation notes

* **Materialized `Array` compiler implementations**: `decodeCoefficients`,
  `legalExternalEncoding`, `decodeSignature`, `shake256XOF`, and `reorderVerificationHash` carry
  proved `@[csimp]` implementations backed by `Array` indexing. `shake256XOFImpl` evaluates
  `Keccak.shake256` once per `(input, outputBytes)` call through the polymorphic arity-2 barrier
  `withShake256Array`, preventing LCNF arity lifting from re-running the Keccak sponge on every
  output-byte index.

## References

* [Lih-Chung Wang et al., *SNOVA: Proposal for NIST PQC: Additional Digital Signature Schemes*,
  version 3.0][SNOVA2026], Sections 1.5.3 and 1.8, Table 4, and Algorithms 2, 10, 12, 20 and 21;
  PDF SHA-256
  `67bf2e5414001d4562f76fff77cbc72b6c997ff2cffef3b5180a886359892898`.
* SNOVA Round-3 reference implementation, commit
  `d88ef38bfa28587372f29f10482aa208c703f1aa`, `src/snova.h` and `src/snova_ref.c`.
-/

public section

namespace Cslib.Crypto.SNOVA

/-- One of the eight grouped field-element encodings in [SNOVA2026], Table 4. The constructor
name records the field order `q`. -/
inductive Encoding where
  /-- The `q = 11`, `Nq = 16`, `Nb = 7` encoding. -/
  | q11
  /-- The `q = 13`, `Nq = 15`, `Nb = 7` encoding. -/
  | q13
  /-- The `q = 16`, `Nq = 2`, `Nb = 1` encoding. -/
  | q16
  /-- The `q = 17`, `Nq = 15`, `Nb = 8` encoding. -/
  | q17
  /-- The `q = 19`, `Nq = 15`, `Nb = 8` encoding. -/
  | q19
  /-- The `q = 23`, `Nq = 7`, `Nb = 4` encoding. -/
  | q23
  /-- The `q = 29`, `Nq = 13`, `Nb = 8` encoding. -/
  | q29
  /-- The `q = 31`, `Nq = 8`, `Nb = 5` encoding. -/
  | q31
  deriving DecidableEq, Repr

namespace Encoding

/-- The field order `q` selected by a Table 4 encoding. -/
@[expose] def modulus : Encoding → ℕ
  | .q11 => 11
  | .q13 => 13
  | .q16 => 16
  | .q17 => 17
  | .q19 => 19
  | .q23 => 23
  | .q29 => 29
  | .q31 => 31

/-- The number `Nq` of base-`q` digits in a full encoded group. -/
@[expose] def elementsPerGroup : Encoding → ℕ
  | .q11 => 16
  | .q13 => 15
  | .q16 => 2
  | .q17 => 15
  | .q19 => 15
  | .q23 => 7
  | .q29 => 13
  | .q31 => 8

/-- The number `Nb` of little-endian bytes in a full encoded group. -/
@[expose] def bytesPerGroup : Encoding → ℕ
  | .q11 => 7
  | .q13 => 7
  | .q16 => 1
  | .q17 => 8
  | .q19 => 8
  | .q23 => 4
  | .q29 => 8
  | .q31 => 5

/-- Every supported field order is positive. -/
@[simp] theorem modulus_pos (encoding : Encoding) : 0 < encoding.modulus := by
  cases encoding <;> decide

/-- Every supported encoding has a positive number of elements per group. -/
@[simp] theorem elementsPerGroup_pos (encoding : Encoding) : 0 < encoding.elementsPerGroup := by
  cases encoding <;> decide

end Encoding

/-- The dimensions needed by SNOVA's byte-level verification frontend. The source dimension
`n` is derived as `v + o`. -/
structure VerificationParams where
  /-- Table 4 field-element encoding. -/
  encoding : Encoding
  /-- Number `v` of vinegar matrix variables. -/
  v : ℕ
  /-- Number `o` of oil matrix variables and hash blocks. -/
  o : ℕ
  /-- Number `l` of rows in each signature matrix. -/
  l : ℕ
  /-- Number `r` of columns in each signature matrix. -/
  r : ℕ
  deriving DecidableEq, Repr

namespace VerificationParams

/-- The number `n = v + o` of signature matrices. -/
abbrev n (P : VerificationParams) : ℕ := P.v + P.o

/-- The number `n·l·r` of field elements in Algorithm 20's encoded signature payload. -/
@[expose] def signatureCoefficientCount (P : VerificationParams) : ℕ := P.n * P.l * P.r

/-- The number `o·l·r` of field elements in Algorithm 12's verification hash. -/
@[expose] def hashCoefficientCount (P : VerificationParams) : ℕ := P.o * P.l * P.r

end VerificationParams

/-- One field element represented by its canonical integer in `0,...,q-1`. This frontend uses
only the representation; field operations belong to the separate public-map development. -/
abbrev FieldElement (P : VerificationParams) := Fin P.encoding.modulus

instance (encoding : Encoding) : NeZero encoding.modulus :=
  ⟨(Encoding.modulus_pos encoding).ne'⟩

/-- Number of bytes used for `count` field elements. This is the specification/reference formula
`ceil(Nb * count / Nq)`, so a final partial group need not occupy all `Nb` bytes. -/
@[expose] def encodedByteCount (encoding : Encoding) (count : ℕ) : ℕ :=
  (encoding.bytesPerGroup * count + encoding.elementsPerGroup - 1) /
    encoding.elementsPerGroup

/-- Decode `count` coefficients by [SNOVA2026], Algorithm 2, without applying the legality check.

Algorithm 12 uses this conversion for SHAKE256 output without rejecting unused quotient digits.
Externally supplied public keys and signatures must instead use `decodeExternal`. -/
@[expose] def decodeCoefficients (P : VerificationParams) (count : ℕ)
    (encoded : List Byte) : List (FieldElement P) :=
  let Nq := P.encoding.elementsPerGroup
  let Nb := P.encoding.bytesPerGroup
  let groupCount := (count + Nq - 1) / Nq
  (List.range groupCount).flatMap fun group =>
    let digits := min Nq (count - group * Nq)
    let groupBytes := (encoded.drop (group * Nb)).take Nb
    let groupVal := groupBytes.foldr (fun byte acc => byte.val + 256 * acc) 0
    (List.range digits).map fun i =>
      ⟨groupVal / P.encoding.modulus ^ i % P.encoding.modulus,
        Nat.mod_lt _ (Encoding.modulus_pos P.encoding)⟩

private theorem sum_range_min_sub_mul (Nq : ℕ) (hNq : 0 < Nq) :
    ∀ k count, (count + Nq - 1) / Nq = k →
      ((List.range k).map fun g => min Nq (count - g * Nq)).sum = count
  | 0, count, hk => by
    have hlt : count + Nq - 1 < Nq := (Nat.div_eq_zero_iff.mp hk).resolve_left (by omega)
    have h0 : count = 0 := by omega
    simp [h0]
  | k + 1, count, hk => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    by_cases hle : count ≤ Nq
    · have hpos : 0 < count := by
        by_contra hc
        have h0 : count = 0 := by omega
        subst h0
        have : (0 + Nq - 1) / Nq = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hk0 : k = 0 := by
        have hlt : count + Nq - 1 < 2 * Nq := by omega
        have hle1 : (count + Nq - 1) / Nq ≤ 1 := by
          have := (Nat.div_lt_iff_lt_mul hNq).mpr (show count + Nq - 1 < 2 * Nq by omega)
          omega
        omega
      subst hk0
      simp [Nat.min_eq_right hle]
    · have hlt : Nq < count := by omega
      have hdiv : (count - Nq + Nq - 1) / Nq = k := by
        have hsub : count + Nq - 1 = (count - Nq + Nq - 1) + Nq := by omega
        rw [hsub, Nat.add_div_right _ hNq] at hk
        omega
      have htail :
          ((List.range k).map fun g => min Nq (count - (g + 1) * Nq)).sum = count - Nq := by
        have heq :
            (fun g => min Nq (count - (g + 1) * Nq)) =
              (fun g => min Nq ((count - Nq) - g * Nq)) := by
          funext g
          congr 1
          rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub, Nat.add_comm]
        rw [heq]
        exact sum_range_min_sub_mul Nq hNq k (count - Nq) hdiv
      have hcomp :
          ((List.range k).map ((fun g => min Nq (count - g * Nq)) ∘ (· + 1))).sum =
            count - Nq := htail
      rw [hcomp, Nat.zero_mul, Nat.sub_zero, Nat.min_eq_left (by omega)]
      omega

/-- Algorithm 2 always produces exactly the requested number of field elements, across both full
groups and any shortened final group. -/
@[simp] theorem length_decodeCoefficients (P : VerificationParams) (count : ℕ)
    (encoded : List Byte) :
    (decodeCoefficients P count encoded).length = count := by
  simp only [decodeCoefficients, List.length_flatMap, List.length_map, List.length_range]
  exact sum_range_min_sub_mul P.encoding.elementsPerGroup
    P.encoding.elementsPerGroup_pos _ count rfl

/-- Read at most `Nb` consecutive little-endian bytes starting at `base` from `arr` as a natural
number. -/
private def groupValAt (arr : Array Byte) (base Nb : ℕ) : ℕ :=
  (List.range (min Nb (arr.size - base))).foldr
    (fun j acc => (arr.getD (base + j) 0).val + 256 * acc) 0

private theorem groupValAt_toArray (encoded : List Byte) (base Nb : ℕ) :
    groupValAt encoded.toArray base Nb =
      ((encoded.drop base).take Nb).foldr (fun byte acc => byte.val + 256 * acc) 0 := by
  have hslice :
      (encoded.drop base).take Nb =
        (List.range (min Nb (encoded.toArray.size - base))).map
          (fun j => encoded.toArray.getD (base + j) 0) := by
    refine List.ext_getElem ?_ fun j hj₁ _ => ?_
    · simp only [List.length_take, List.length_drop, List.length_map, List.length_range,
        List.size_toArray]
    · simp only [List.length_take, List.length_drop] at hj₁
      have hlt : base + j < encoded.length := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range,
        Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem hlt,
        Option.getD_some]
  rw [hslice, List.foldr_map]
  rfl

/-- Compiler implementation of `decodeCoefficients` backed by `Array` indexing, avoiding repeated
`List.drop` traversals across groups. -/
def decodeCoefficientsImpl (P : VerificationParams) (count : ℕ)
    (encoded : List Byte) : List (FieldElement P) :=
  let arr := encoded.toArray
  let Nq := P.encoding.elementsPerGroup
  let Nb := P.encoding.bytesPerGroup
  let groupCount := (count + Nq - 1) / Nq
  (List.range groupCount).flatMap fun group =>
    let digits := min Nq (count - group * Nq)
    let groupVal := groupValAt arr (group * Nb) Nb
    (List.range digits).map fun i =>
      ⟨groupVal / P.encoding.modulus ^ i % P.encoding.modulus,
        Nat.mod_lt _ (Encoding.modulus_pos P.encoding)⟩

/-- Proved compiler replacement of `decodeCoefficients` by `decodeCoefficientsImpl`. -/
@[csimp] theorem decodeCoefficients_eq_decodeCoefficientsImpl :
    @decodeCoefficients = @decodeCoefficientsImpl := by
  funext P count encoded
  simp only [decodeCoefficients, decodeCoefficientsImpl, groupValAt_toArray]

/-- Whether an external byte string is the exact source length and every group has zero quotient
after all requested base-`q` digits have been removed. This is Algorithm 2's public-key/signature
legality check. -/
@[expose] def legalExternalEncoding (encoding : Encoding) (count : ℕ)
    (encoded : List Byte) : Bool :=
  let Nq := encoding.elementsPerGroup
  let Nb := encoding.bytesPerGroup
  let groupCount := (count + Nq - 1) / Nq
  encoded.length == encodedByteCount encoding count &&
    (List.range groupCount).all fun group =>
      let digits := min Nq (count - group * Nq)
      let groupBytes := (encoded.drop (group * Nb)).take Nb
      let groupVal := groupBytes.foldr (fun byte acc => byte.val + 256 * acc) 0
      groupVal / encoding.modulus ^ digits == 0

/-- Compiler implementation of `legalExternalEncoding` backed by `Array` indexing, avoiding
repeated `List.drop` traversals across groups. -/
def legalExternalEncodingImpl (encoding : Encoding) (count : ℕ)
    (encoded : List Byte) : Bool :=
  if encoded.length == encodedByteCount encoding count then
    let arr := encoded.toArray
    let Nq := encoding.elementsPerGroup
    let Nb := encoding.bytesPerGroup
    let groupCount := (count + Nq - 1) / Nq
    (List.range groupCount).all fun group =>
      let digits := min Nq (count - group * Nq)
      groupValAt arr (group * Nb) Nb / encoding.modulus ^ digits == 0
  else
    false

/-- Proved compiler replacement of `legalExternalEncoding` by `legalExternalEncodingImpl`. -/
@[csimp] theorem legalExternalEncoding_eq_legalExternalEncodingImpl :
    @legalExternalEncoding = @legalExternalEncodingImpl := by
  funext encoding count encoded
  simp only [legalExternalEncoding, legalExternalEncodingImpl, groupValAt_toArray]
  cases encoded.length == encodedByteCount encoding count <;> rfl

/-- Decode an externally supplied public-key or signature coefficient string, rejecting a wrong
length or nonzero unused quotient as required by Algorithm 2. -/
@[expose] def decodeExternal (P : VerificationParams) (count : ℕ)
    (encoded : List Byte) : Option (List (FieldElement P)) :=
  if legalExternalEncoding P.encoding count encoded then
    some (decodeCoefficients P count encoded)
  else
    none

/-- Number of bytes in Algorithm 20's compressed matrix payload, excluding the 16-byte salt. -/
@[expose] def VerificationParams.signaturePayloadBytes (P : VerificationParams) : ℕ :=
  encodedByteCount P.encoding P.signatureCoefficientCount

/-- Exact byte length of an Algorithm 20 signature, including its final 16-byte salt. -/
@[expose] def VerificationParams.signatureBytes (P : VerificationParams) : ℕ :=
  P.signaturePayloadBytes + 16

/-- Number of SHAKE256 output bytes consumed by Algorithm 12's verification hash. -/
@[expose] def VerificationParams.hashBytes (P : VerificationParams) : ℕ :=
  encodedByteCount P.encoding P.hashCoefficientCount

/-- Algorithm 20's matrix view `U[i][i1][j1]` of the signature coefficients. -/
abbrev SignatureMatrices (P : VerificationParams) :=
  Fin P.n → Fin P.l → Fin P.r → FieldElement P

/-- A successfully parsed Algorithm 20 signature. -/
structure DecodedSignature (P : VerificationParams) where
  /-- The `n` decoded `l × r` matrices in source order. -/
  matrices : SignatureMatrices P
  /-- The final 16 signature bytes, used by Algorithm 12 as the salt. -/
  salt : FixedBytes 16

/-- Parse [SNOVA2026], Algorithm 20. The input must have the exact parameter-dependent signature
length; its coefficient payload must pass Algorithm 2's external-input legality check; and its
final 16 bytes become the salt. -/
@[expose] def decodeSignature (P : VerificationParams)
    (signature : List Byte) : Option (DecodedSignature P) :=
  if signature.length = P.signatureBytes then
    match decodeExternal P P.signatureCoefficientCount
        (signature.take P.signaturePayloadBytes) with
    | none => none
    | some coefficients =>
        some {
          matrices := fun i i1 j1 =>
            coefficients.getD (i.val * P.l * P.r + i1.val * P.r + j1.val) 0
          salt := fun i => signature.getD (P.signaturePayloadBytes + i.val) 0
        }
  else
    none

/-- Compiler implementation of `decodeSignature` backed by `Array` indexing for both the decoded
coefficient matrices and the 16-byte salt. -/
def decodeSignatureImpl (P : VerificationParams)
    (signature : List Byte) : Option (DecodedSignature P) :=
  if signature.length = P.signatureBytes then
    match decodeExternal P P.signatureCoefficientCount
        (signature.take P.signaturePayloadBytes) with
    | none => none
    | some coefficients =>
        let coeffArr := coefficients.toArray
        let saltArr := (signature.drop P.signaturePayloadBytes).toArray
        some {
          matrices := fun i i1 j1 =>
            coeffArr.getD (i.val * P.l * P.r + i1.val * P.r + j1.val) 0
          salt := fun i => saltArr.getD i.val 0
        }
  else
    none

/-- Proved compiler replacement of `decodeSignature` by `decodeSignatureImpl`. -/
@[csimp] theorem decodeSignature_eq_decodeSignatureImpl :
    @decodeSignature = @decodeSignatureImpl := by
  funext P signature
  simp only [decodeSignature, decodeSignatureImpl]
  split
  · cases decodeExternal P P.signatureCoefficientCount (signature.take P.signaturePayloadBytes) with
    | none => rfl
    | some coefficients =>
      refine congrArg some ?_
      congr 1
      · funext i i1 j1
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]
      · funext i
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_drop,
          List.getD_eq_getElem?_getD]
  · rfl

/-- A successfully decoded Algorithm 20 signature extracts the exact final 16 bytes of the
encoded signature as its salt. -/
theorem salt_toList_of_decodeSignature_eq_some {P : VerificationParams}
    {signature : List Byte} {decoded : DecodedSignature P}
    (h : decodeSignature P signature = some decoded) :
    decoded.salt.toList = signature.drop P.signaturePayloadBytes := by
  unfold decodeSignature at h
  split at h
  · rename_i hlen
    cases hdec : decodeExternal P P.signatureCoefficientCount
        (signature.take P.signaturePayloadBytes) with
    | none => simp [hdec] at h
    | some coeffs =>
      simp only [hdec, Option.some.injEq] at h
      subst h
      refine List.ext_getElem ?_ ?_
      · simp only [VerificationParams.signatureBytes, FixedBytes.length_toList,
          List.length_drop] at hlen ⊢
        omega
      · intro i hi₁ hi₂
        simp only [FixedBytes.toList, List.getElem_ofFn, List.getElem_drop]
        have hi : P.signaturePayloadBytes + i < signature.length := by
          simp only [FixedBytes.length_toList] at hi₁
          simp only [VerificationParams.signatureBytes] at hlen
          omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · simp at h

/-- A typed-length extendable-output function interface. The second argument is the exact number
of requested output bytes. It records only the deterministic byte interface, not any cryptographic
property. -/
abbrev XOF := (input : List Byte) → (outputBytes : ℕ) → FixedBytes outputBytes

/-- The concrete FIPS 202 SHAKE256 implementation at the typed-length XOF interface. -/
@[expose] def shake256XOF : XOF := fun input outputBytes i =>
  (Keccak.shake256 input outputBytes).getD i.val 0

/-- Evaluate `Keccak.shake256` once into an `Array` and pass it to a continuation at polymorphic
return type `γ outputBytes`, preventing Lean's compiler from arity-lifting `shake256XOFImpl` over
output-byte indices. -/
@[noinline] def withShake256Array {γ : ℕ → Type*}
    (k : (n : ℕ) → Array Byte → γ n) (input : List Byte) (outputBytes : ℕ) : γ outputBytes :=
  k outputBytes (Keccak.shake256 input outputBytes).toArray

/-- Compiler implementation of `shake256XOF` that materializes `Keccak.shake256` into an `Array`
once per `(input, outputBytes)` call instead of recomputing the sponge on each output byte. -/
@[expose, macro_inline] def shake256XOFImpl : XOF :=
  withShake256Array (γ := FixedBytes) (fun _ arr i => arr.getD i.val 0)

/-- Proved compiler replacement of `shake256XOF` by `shake256XOFImpl`. -/
@[csimp] theorem shake256XOF_eq_shake256XOFImpl :
    @shake256XOF = @shake256XOFImpl := by
  funext input outputBytes i
  simp only [shake256XOF, shake256XOFImpl, withShake256Array,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- The typed `shake256XOF` adapter agrees byte-for-byte with `Keccak.shake256`. -/
@[simp] theorem toList_shake256XOF (input : List Byte) (outputBytes : ℕ) :
    (shake256XOF input outputBytes).toList = Keccak.shake256 input outputBytes := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · simp only [FixedBytes.length_toList]
    exact (Keccak.length_shake256 input outputBytes).symm
  · simp only [FixedBytes.toList, List.getElem_ofFn, shake256XOF, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Algorithm 12's exact SHAKE256 input: the 48-byte public-key digest, then the 64-byte message
digest, then the 16-byte salt. -/
@[expose] def verificationHashInputWithXof (xof : XOF) (publicKey message : List Byte)
    (salt : FixedBytes 16) : List Byte :=
  (xof publicKey 48).toList ++ (xof message 64).toList ++ salt.toList

/-- Algorithm 12's combined XOF input is always `48 + 64 + 16 = 128` bytes. -/
@[simp] theorem length_verificationHashInputWithXof (xof : XOF) (publicKey message : List Byte)
    (salt : FixedBytes 16) :
    (verificationHashInputWithXof xof publicKey message salt).length = 128 := by
  simp [verificationHashInputWithXof]

/-- Reindex Algorithm 12's decoded `d[i][j1][i1]` coefficients into the flattened
`mh[i][i1][j1]` order used by the public map. -/
@[expose] def reorderVerificationHash (P : VerificationParams)
    (decoded : List (FieldElement P)) : List (FieldElement P) :=
  (List.range P.o).flatMap fun i =>
    (List.range P.l).flatMap fun i1 =>
      (List.range P.r).map fun j1 =>
        decoded.getD (i * P.r * P.l + j1 * P.l + i1) 0

/-- Compiler implementation of `reorderVerificationHash` backed by `Array` indexing. -/
def reorderVerificationHashImpl (P : VerificationParams)
    (decoded : List (FieldElement P)) : List (FieldElement P) :=
  let arr := decoded.toArray
  (List.range P.o).flatMap fun i =>
    (List.range P.l).flatMap fun i1 =>
      (List.range P.r).map fun j1 =>
        arr.getD (i * P.r * P.l + j1 * P.l + i1) 0

/-- Proved compiler replacement of `reorderVerificationHash` by `reorderVerificationHashImpl`. -/
@[csimp] theorem reorderVerificationHash_eq_reorderVerificationHashImpl :
    @reorderVerificationHash = @reorderVerificationHashImpl := by
  funext P decoded
  simp only [reorderVerificationHash, reorderVerificationHashImpl,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem length_flatMap_range_const {α : Type*} (n c : ℕ) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  simp [List.length_flatMap, hf]

private theorem getElem_flatMap_range_const {α : Type*} (n c : ℕ) (f : ℕ → List α)
    (hf : ∀ i, (f i).length = c) {a b : ℕ} (ha : a < n) (hb : b < c)
    (hidx : a * c + b < ((List.range n).flatMap f).length) :
    ((List.range n).flatMap f)[a * c + b]'hidx = (f a)[b]'(by rw [hf]; exact hb) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlen : ((List.range n).flatMap f).length = n * c := length_flatMap_range_const n c f hf
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hlt : a < n
    · have hleft : a * c + b < ((List.range n).flatMap f).length := by
        rw [hlen]
        calc a * c + b < a * c + c := Nat.add_lt_add_left hb _
          _ = (a + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * c := Nat.mul_le_mul_right c hlt
      rw [List.getElem_append_left hleft]
      exact ih hlt hleft
    · obtain rfl : a = n := by omega
      have hge : ((List.range a).flatMap f).length ≤ a * c + b := by rw [hlen]; omega
      rw [List.getElem_append_right hge]
      congr 1
      omega

/-- Algorithm 12's reindexed verification hash has length `o * l * r`. -/
@[simp] theorem length_reorderVerificationHash (P : VerificationParams)
    (decoded : List (FieldElement P)) :
    (reorderVerificationHash P decoded).length = P.hashCoefficientCount := by
  unfold reorderVerificationHash VerificationParams.hashCoefficientCount
  rw [length_flatMap_range_const P.o (P.l * P.r) _ (fun _ =>
    length_flatMap_range_const P.l P.r _ (fun _ => by simp)), Nat.mul_assoc]

/-- Algorithm 12's reindexing places `d[i * r * l + j1 * l + i1]` at flattened output position
`i * l * r + i1 * r + j1`. -/
theorem getElem_reorderVerificationHash (P : VerificationParams)
    (decoded : List (FieldElement P)) {i i1 j1 : ℕ}
    (hi : i < P.o) (hi1 : i1 < P.l) (hj1 : j1 < P.r)
    (hidx : i * P.l * P.r + i1 * P.r + j1 < (reorderVerificationHash P decoded).length) :
    (reorderVerificationHash P decoded)[i * P.l * P.r + i1 * P.r + j1]'hidx =
      decoded.getD (i * P.r * P.l + j1 * P.l + i1) 0 := by
  have hrow : i1 * P.r + j1 < P.l * P.r := by
    calc i1 * P.r + j1 < i1 * P.r + P.r := Nat.add_lt_add_left hj1 _
      _ = (i1 + 1) * P.r := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ P.l * P.r := Nat.mul_le_mul_right P.r hi1
  have hpos : i * P.l * P.r + i1 * P.r + j1 = i * (P.l * P.r) + (i1 * P.r + j1) := by
    rw [Nat.mul_assoc, Nat.add_assoc]
  unfold reorderVerificationHash at hidx ⊢
  have h1 := getElem_flatMap_range_const P.o (P.l * P.r)
    (fun i => (List.range P.l).flatMap fun i1 =>
      (List.range P.r).map fun j1 => decoded.getD (i * P.r * P.l + j1 * P.l + i1) 0)
    (fun _ => length_flatMap_range_const P.l P.r _ (fun _ => by simp))
    hi hrow (hpos ▸ hidx)
  have h2 := getElem_flatMap_range_const P.l P.r
    (fun i1 => (List.range P.r).map fun j1 => decoded.getD (i * P.r * P.l + j1 * P.l + i1) 0)
    (fun _ => by simp) hi1 hj1 (by
      rw [length_flatMap_range_const P.l P.r _ (fun _ => by simp)]
      exact hrow)
  calc
    _ = ((List.range P.o).flatMap fun i =>
          (List.range P.l).flatMap fun i1 =>
            (List.range P.r).map fun j1 =>
              decoded.getD (i * P.r * P.l + j1 * P.l + i1) 0)[i * (P.l * P.r) + (i1 * P.r + j1)]'(
          hpos ▸ hidx) := by
      simp only [hpos]
    _ = _ := by
      rw [h1, h2]
      simp

/-- [SNOVA2026], Algorithm 12 with an explicit typed-length XOF. XOF output is decoded without
Algorithm 2's external-input legality rejection, then transposed into public-map order. -/
@[expose] def verificationHashWithXof (P : VerificationParams) (xof : XOF)
    (publicKey message : List Byte) (salt : FixedBytes 16) : List (FieldElement P) :=
  let hashInput := verificationHashInputWithXof xof publicKey message salt
  let hashBytes := (xof hashInput P.hashBytes).toList
  reorderVerificationHash P (decodeCoefficients P P.hashCoefficientCount hashBytes)

/-- Algorithm 12 always outputs `o * l * r` field elements. -/
@[simp] theorem length_verificationHashWithXof (P : VerificationParams) (xof : XOF)
    (publicKey message : List Byte) (salt : FixedBytes 16) :
    (verificationHashWithXof P xof publicKey message salt).length = P.hashCoefficientCount :=
  length_reorderVerificationHash P _

/-- Algorithm 12 instantiated with the concrete FIPS 202 SHAKE256 implementation. -/
@[expose] def verificationHash (P : VerificationParams) (publicKey message : List Byte)
    (salt : FixedBytes 16) : List (FieldElement P) :=
  verificationHashWithXof P shake256XOF publicKey message salt

/-- The separately supplied Algorithm 21 boundary for public-key expansion and public-map
evaluation. The callback owns public-key validation; returning `none` rejects a malformed or
unsupported public key. -/
abbrev PublicMapEvaluator (P : VerificationParams) :=
  List Byte → SignatureMatrices P → Option (List (FieldElement P))

/-- [SNOVA2026], Algorithm 21 with an explicit typed-length XOF and public-map evaluator.

Malformed signatures are rejected by this function. Public-key validation, expansion and any
malformed-key rejection belong to `evaluatePublic`. When that callback succeeds, this checks the
complete source equation
`P*(U) = Hash(SHAKE256(pk, 48) || SHAKE256(message, 64) || salt)`. -/
@[expose] def verifyWithXof (P : VerificationParams) (xof : XOF)
    (evaluatePublic : PublicMapEvaluator P)
    (publicKey message signature : List Byte) : Bool :=
  match decodeSignature P signature with
  | none => false
  | some decoded =>
      match evaluatePublic publicKey decoded.matrices with
      | none => false
      | some evaluated =>
          evaluated == verificationHashWithXof P xof publicKey message decoded.salt

/-- Algorithm 21 accepts a signature if and only if Algorithm 20 decodes it, the supplied
public-map evaluator accepts the public key and decoded matrices, and the evaluated output equals
the complete Algorithm 12 verification hash. -/
theorem verifyWithXof_eq_true_iff (P : VerificationParams) (xof : XOF)
    (evaluatePublic : PublicMapEvaluator P)
    (publicKey message signature : List Byte) :
    verifyWithXof P xof evaluatePublic publicKey message signature = true ↔
      ∃ decoded evaluated,
        decodeSignature P signature = some decoded ∧
        evaluatePublic publicKey decoded.matrices = some evaluated ∧
        evaluated = verificationHashWithXof P xof publicKey message decoded.salt := by
  unfold verifyWithXof
  cases hdec : decodeSignature P signature with
  | none => simp
  | some decoded =>
    cases heval : evaluatePublic publicKey decoded.matrices with
    | none => simp [heval]
    | some evaluated => simp [heval]

/-- Algorithm 21 instantiated with the concrete FIPS 202 SHAKE256 implementation. -/
@[expose] def verify (P : VerificationParams) (evaluatePublic : PublicMapEvaluator P)
    (publicKey message signature : List Byte) : Bool :=
  verifyWithXof P shake256XOF evaluatePublic publicKey message signature

end Cslib.Crypto.SNOVA
