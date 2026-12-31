/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.Native
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.SIS.Module.ApproximateSampling
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# The word-level K-PKE family

For a K-PKE parameter family `P : ℕ → Params`, `kpke P` is K-PKE as a word-level public-key
encryption family (`FujisakiOkamoto.WordPKE`), with native algorithms built from the residue-list
natives of `CslibFrontier.Crypto.Computational.SIS.MLKEM.Native`. At security parameter `κ`:

* public keys, secret keys and ciphertexts are the words of their residue lists
  (`encodePublicKey`, `encodeSecretKey`, `encodeCiphertext`); messages are words of `n` bits;
* key generation `keyGenWord (P κ) κ` draws every coefficient of the matrix `A` with the bounded
  modular sampler at `q.size + κ` fair bits, draws `s, e ← CBD_{η₁}^k` from fair bits by
  `SamplePolyCBD`, replaces the degenerate all-zero secret `s = 0` with `unitSecret (P κ)`
  whenever `0 < k`, `0 < n`, `1 < q`, and `0 < η₁`, and returns the words of `(A, A s' + e)` and
  `s'`;
* deterministic encryption `encDetWord` validates canonical public-key framing, dimensions, and
  residue bounds (`isValidPublicKeyWord`), exact message length `n`, and exact coin length
  `coinLength (P κ)` (returning the invalid empty word `[]` on malformed inputs), then decodes
  `coinLength (P κ)` fair coins into `r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`, `e₂ ← CBD_{η₂}` and
  encrypts; decryption `decWord` validates canonical secret-key and ciphertext framing, exact
  dimensions, and compressed coefficient ranges (`< 2 ^ d_u`, `< 2 ^ d_v`), returning `none` on
  malformed inputs.

The word algorithms realize the typed scheme `toExplicitCoinPKE (P κ)` of
`CslibFrontier.Crypto.Computational.SIS.MLKEM.KPKE`: encryption of an `n`-bit message with fair
coins has exactly the law of the word of `encrypt` with coins from `sampleCoins`
(`eval_encDetWord_sampleList`), decryption computes `decrypt` on canonical encodings
(`decWord_encode`), and key generation is K-PKE key generation with an approximately uniform
matrix and non-zero secret normalization (`eval_keyGenWord`), within `k * k * n / 2 ^ κ` of the
exact-matrix non-zero secret distribution (`closeTo_keyGenWord_nonZero`) and within an additional
zero-secret mass term of `keyGen` (`closeTo_keyGenWord`). With parameters computable in polynomial
time from the unary security parameter, the family is efficient (`kpke_isEfficient`), and its
ciphertexts fit the ciphertext space `ctLength` (`kpke_ciphertextFits`).

This is the family of `indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic`), IND-CPA of K-PKE with ideal coin
expansion. K-PKE itself expands its noise from seeds with a `PRF`; that family is `kpkePRF`
(`CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFExpansion`), which shares the matrix sampler
`sampleMatrixResidues` and the key words `keyWords` with `keyGenWord`. This module makes no
security claim.

## Model differences from FIPS 203

* The matrix is drawn coefficientwise, approximately uniformly, rather than expanded from a seed
  by `SampleNTT`; coins are fair bits rather than `PRF` outputs.
* Polynomials are in coefficient form rather than the NTT domain, and keys and ciphertexts are
  words of residue lists rather than `ByteEncode` outputs.
* Key generation replaces the degenerate all-zero secret `s = 0` by `unitSecret (P κ)` via
  `nonZeroSecret` whenever `0 < k`, `0 < n`, `1 < q`, and `0 < η₁`, whereas FIPS 203 Algorithm 13
  does not filter `s = 0`.

## Main definitions

* `Cslib.Crypto.MLKEM.encPublicKeyResidues`, `Cslib.Crypto.MLKEM.encodePublicKey`,
  `Cslib.Crypto.MLKEM.encodeSecretKey`, `Cslib.Crypto.MLKEM.encodeCiphertext`: the words of keys
  and ciphertexts.
* `Cslib.Crypto.MLKEM.coinLength`, `Cslib.Crypto.MLKEM.ctLength`: the coin length and the
  ciphertext length bound.
* `Cslib.Crypto.MLKEM.isValidPolyResidues`, `Cslib.Crypto.MLKEM.isValidPolyVecResidues`,
  `Cslib.Crypto.MLKEM.isValidPublicKeyWord`, `Cslib.Crypto.MLKEM.isValidSecretKeyWord`,
  `Cslib.Crypto.MLKEM.isValidCiphertextWord`: canonical framing, dimension, and range validators.
* `Cslib.Crypto.MLKEM.unitSecret`, `Cslib.Crypto.MLKEM.nonZeroSecret`,
  `Cslib.Crypto.MLKEM.unitSecretResidues`, `Cslib.Crypto.MLKEM.nonZeroSecretResidues`: non-zero
  secret-key normalization excluding the degenerate all-zero secret key.
* `Cslib.Crypto.MLKEM.encDetWord`, `Cslib.Crypto.MLKEM.decWord`, `Cslib.Crypto.MLKEM.keyGenWord`:
  the word algorithms, with `Cslib.Crypto.MLKEM.sampleMatrixResidues` and
  `Cslib.Crypto.MLKEM.keyWords` the matrix sampler and the key words of key generation.
* `Cslib.Crypto.MLKEM.kpke`: the word-level K-PKE family.

## Main results

* `Cslib.Crypto.MLKEM.eval_encDetWord_sampleList`, `Cslib.Crypto.MLKEM.decWord_encode`,
  `Cslib.Crypto.MLKEM.eval_keyGenWord`, `Cslib.Crypto.MLKEM.closeTo_keyGenWord_nonZero`,
  `Cslib.Crypto.MLKEM.closeTo_keyGenWord`: the word algorithms realize K-PKE.
* `Cslib.Crypto.MLKEM.decWord_nil`, `Cslib.Crypto.MLKEM.decWord_eq_none_of_noncanonical_ct`,
  `Cslib.Crypto.MLKEM.decWord_eq_none_of_ct_c2_ge`,
  `Cslib.Crypto.MLKEM.decWord_eq_none_of_ct_c1_ge`,
  `Cslib.Crypto.MLKEM.decWord_eq_none_of_ct_c2_length_ne`,
  `Cslib.Crypto.MLKEM.decWord_eq_none_of_ct_c1_length_ne`,
  `Cslib.Crypto.MLKEM.encDetWord_ne_nil_of_valid`,
  `Cslib.Crypto.MLKEM.keyGenWord_not_mem_support_zero_secret`: fail-closed wire-validation and
  non-zero secret support theorems.
* `Cslib.Crypto.MLKEM.kpke_isEfficient`: `kpke P` is efficient for a polynomial-time family.
* `Cslib.Crypto.MLKEM.kpke_ciphertextFits`: ciphertexts fit their ciphertext space.

## References

* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203]
-/

@[expose] public section

namespace Cslib.Crypto.MLKEM

open Probability Turing.MultiTapeTM Cslib.Crypto.Protocols.FujisakiOkamoto
open scoped ENNReal NNReal

/-! ### Words of keys and ciphertexts -/

/-- The layout of public-key words: the residue rows of `A`, framed, then the residue lists of
`b`. -/
abbrev encPublicKeyResidues : List (List (List ℕ)) × List (List ℕ) ↪ List Bool :=
  encProd encMatrixResidues encPolyVecResidues

/-- The word of a public key `(A, b)`: the residue rows of `A`, framed, then the residue lists of
`b` (`encPublicKeyResidues`). -/
def encodePublicKey {P : Params} (pk : PublicKey P) : List Bool :=
  encPublicKeyResidues (matrixResidues pk.1, polyVecResidues pk.2)

/-- The word of a secret key `s`: the residue lists of `s`. -/
def encodeSecretKey {P : Params} (s : SecretKey P) : List Bool :=
  encPolyVecResidues (polyVecResidues s)

/-- The word of a ciphertext `(c₁, c₂)`: the `d_u`-bit residue lists of `c₁`, framed, then the
`d_v`-bit residues of `c₂` (`encCiphertextResidues`). -/
def encodeCiphertext {P : Params} (ct : Ciphertext P) : List Bool :=
  encCiphertextResidues (polyVecResidues ct.1, polyResidues ct.2)

/-- The number of fair coins of one encryption: `2 η₁` bits for each coefficient of `r`, then
`2 η₂` bits for each coefficient of `e₁` and of `e₂`. -/
def coinLength (P : Params) : ℕ :=
  P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)) + P.n * (2 * P.η₂)

/-! ### Word algorithms -/

/-- The decoder of public-key words (`encPublicKeyResidues`). -/
def publicKeyDecoder : Decoder encPublicKeyResidues :=
  Decoder.pair (Decoder.list (Decoder.list (Decoder.list Decoder.nat)))
    (Decoder.list (Decoder.list Decoder.nat))

/-- The decoder of ciphertext words (`encCiphertextResidues`). -/
def ciphertextDecoder : Decoder encCiphertextResidues :=
  Decoder.pair (Decoder.list (Decoder.list Decoder.nat)) (Decoder.list Decoder.nat)

/-- Checks that `poly` has exact length `n` and every coefficient is strictly below `bound`. -/
def isValidPolyResidues (n bound : ℕ) (poly : List ℕ) : Bool :=
  poly.length == n && poly.all (· < bound)

/-- Checks that `v` has exact length `k` and every polynomial satisfies
`isValidPolyResidues n bound`. -/
def isValidPolyVecResidues (k n bound : ℕ) (v : List (List ℕ)) : Bool :=
  v.length == k && v.all (isValidPolyResidues n bound)

/-- Checks that `pk` is the canonical word encoding (`encPublicKeyResidues`) of a public key
`(A, b)` for `P`: a `P.k × P.k` matrix of degree-`P.n` polynomials and a `P.k`-vector of
degree-`P.n` polynomials, all with coefficients strictly below `P.q`. -/
def isValidPublicKeyWord (P : Params) (pk : List Bool) : Bool :=
  let key := publicKeyDecoder.decode pk
  encPublicKeyResidues key == pk &&
    key.1.length == P.k && key.1.all (isValidPolyVecResidues P.k P.n P.q) &&
    isValidPolyVecResidues P.k P.n P.q key.2

/-- Checks that `sk` is the canonical word encoding (`encPolyVecResidues`) of a secret key for
`P`: `P.k` polynomials of length `P.n` with coefficients strictly below `P.q`. -/
def isValidSecretKeyWord (P : Params) (sk : List Bool) : Bool :=
  let s := (Decoder.list (Decoder.list Decoder.nat)).decode sk
  encPolyVecResidues s == sk && isValidPolyVecResidues P.k P.n P.q s

/-- Checks that `ct` is the canonical word encoding (`encCiphertextResidues`) of a compressed
ciphertext `(c₁, c₂)` for `P`: `P.k` polynomials of length `P.n` with coefficients strictly below
`2 ^ P.du` and a scalar polynomial of length `P.n` with coefficients strictly below `2 ^ P.dv`. -/
def isValidCiphertextWord (P : Params) (ct : List Bool) : Bool :=
  let c := ciphertextDecoder.decode ct
  encCiphertextResidues c == ct &&
    isValidPolyVecResidues P.k P.n (2 ^ P.du) c.1 &&
    isValidPolyResidues P.n (2 ^ P.dv) c.2

/-- The unit secret key with coefficient `1` at polynomial `0`, degree `0`, and `0` elsewhere. -/
def unitSecret (P : Params) : SecretKey P :=
  fun j i => if j.val = 0 ∧ i.val = 0 then 1 else 0

/-- Replaces the all-zero secret key with `unitSecret P` when the parameter set admits nonzero
centered-binomial secrets (`0 < P.k`, `0 < P.n`, `1 < P.q`, and `0 < P.η₁`). -/
def nonZeroSecret (P : Params) (s : SecretKey P) : SecretKey P :=
  if 0 < P.k ∧ 0 < P.n ∧ 1 < P.q ∧ 0 < P.η₁ ∧ s = 0 then unitSecret P else s

/-- Native residue list of `unitSecret P`: `P.k` length-`P.n` polynomials with `1` at `(0, 0)`
and `0` elsewhere. -/
def unitSecretResidues (P : Params) : List (List ℕ) :=
  (List.range P.k).map fun j =>
    (List.range P.n).map fun i => if j == 0 && i == 0 then 1 else 0

/-- Replaces an all-zero residue vector with `unitSecretResidues P` when `0 < P.k`, `0 < P.n`,
`1 < P.q`, and `0 < P.η₁`. -/
def nonZeroSecretResidues (P : Params) (s : List (List ℕ)) : List (List ℕ) :=
  if 0 < P.k && 0 < P.n && 1 < P.q && 0 < P.η₁ && s.all (fun poly => poly.all (· == 0)) then
    unitSecretResidues P
  else
    s

/-- Deterministic K-PKE encryption on words: checks canonical public-key framing, dimensions, and
residue bounds (`isValidPublicKeyWord`), exact message length `P.n`, and exact coin length
`coinLength P` (returning the invalid empty word `[]` on malformed inputs); otherwise decodes the
coins into `r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`, `e₂ ← CBD_{η₂}` by `SamplePolyCBD`, and
encrypts. -/
def encDetWord (P : Params) (pk m coins : List Bool) : List Bool :=
  if isValidPublicKeyWord P pk && m.length == P.n && coins.length == coinLength P then
    let key := publicKeyDecoder.decode pk
    let L₁ := P.k * (P.n * (2 * P.η₁))
    let L₂ := P.k * (P.n * (2 * P.η₂))
    encCiphertextResidues
      (encryptResidues P key.1 key.2 m (cbdVecResidues P.k P.n P.q P.η₁ (coins.take L₁))
        (cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop L₁).take L₂))
        (cbdResidues P.n P.q P.η₂ (coins.drop (L₁ + L₂))))
  else
    []

/-- K-PKE decryption on words: checks canonical secret-key and ciphertext framing, exact
dimensions, and coefficient ranges (`isValidSecretKeyWord`, `isValidCiphertextWord`), returning
`none` on malformed or out-of-range inputs. -/
def decWord (P : Params) (sk ct : List Bool) : Option (List Bool) :=
  if isValidSecretKeyWord P sk && isValidCiphertextWord P ct then
    let c := ciphertextDecoder.decode ct
    some (decryptResidues P ((Decoder.list (Decoder.list Decoder.nat)).decode sk) c.1 c.2)
  else
    none

/-- The residue rows of a `k × k` matrix whose coefficients are drawn independently by the
bounded modular sampler at `q.size + precision` fair bits. -/
noncomputable def sampleMatrixResidues (P : Params) (precision : ℕ) :
    ProbComp (List (List (List ℕ))) :=
  OracleComp.replicate P.k (OracleComp.replicate P.k
    (OracleComp.replicate P.n (ProbComp.sampleModNat (P.q.size + precision) P.q)))

/-- The public-key and secret-key words of K-PKE key generation from the residue rows of the
matrix `A` and the bits `sBits`, `eBits` from which `SamplePolyCBD` decodes `s, e ← CBD_{η₁}^k`,
excluding the all-zero secret via `nonZeroSecretResidues`: the words of `(A, A s' + e)` and of
`s'`. -/
def keyWords (P : Params) (A : List (List (List ℕ))) (sBits eBits : List Bool) :
    List Bool × List Bool :=
  let s := nonZeroSecretResidues P (cbdVecResidues P.k P.n P.q P.η₁ sBits)
  (encPublicKeyResidues (A, publicKeyResidues P A s (cbdVecResidues P.k P.n P.q P.η₁ eBits)),
    encPolyVecResidues s)

/-- K-PKE key generation on words with a uniform matrix drawn coefficientwise by the bounded
modular sampler at `q.size + precision` fair bits (`sampleMatrixResidues`), and
`s, e ← CBD_{η₁}^k` by `SamplePolyCBD` from fair bits, excluding the all-zero secret key via
`keyWords`. -/
noncomputable def keyGenWord (P : Params) (precision : ℕ) : ProbComp (List Bool × List Bool) := do
  let A ← sampleMatrixResidues P precision
  let sBits ← BitString.sampleList (P.k * (P.n * (2 * P.η₁)))
  let eBits ← BitString.sampleList (P.k * (P.n * (2 * P.η₁)))
  return keyWords P A sBits eBits

/-! ### Validation and non-zero secret lemmas -/

private theorem encCiphertextResidues_ne_nil (c : List (List ℕ) × List ℕ) :
    encCiphertextResidues c ≠ [] := by
  simp [encCiphertextResidues, encProd_apply, delimit]

/-- Typed residue polynomials always pass `isValidPolyResidues`. -/
@[simp] theorem isValidPolyResidues_polyResidues {n m : ℕ} [NeZero m] (f : Fin n → ZMod m) :
    isValidPolyResidues n m (polyResidues f) = true := by
  simp only [isValidPolyResidues, polyResidues, List.length_ofFn, beq_self_eq_true,
    List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, Bool.true_and]
  rintro _ ⟨i, rfl⟩
  exact ZMod.val_lt (f i)

/-- Typed residue polynomial vectors always pass `isValidPolyVecResidues`. -/
@[simp] theorem isValidPolyVecResidues_polyVecResidues {k n m : ℕ} [NeZero m]
    (v : Fin k → Fin n → ZMod m) :
    isValidPolyVecResidues k n m (polyVecResidues v) = true := by
  simp only [isValidPolyVecResidues, polyVecResidues, List.length_ofFn, beq_self_eq_true,
    List.all_eq_true, List.mem_ofFn, Bool.true_and]
  rintro _ ⟨j, rfl⟩
  exact isValidPolyResidues_polyResidues (v j)

/-- Canonically encoded public keys always pass `isValidPublicKeyWord`. -/
@[simp] theorem isValidPublicKeyWord_encodePublicKey (P : Params) [NeZero P.q]
    (pk : PublicKey P) : isValidPublicKeyWord P (encodePublicKey pk) = true := by
  simp only [isValidPublicKeyWord, encodePublicKey, publicKeyDecoder.decode_enc, beq_self_eq_true,
    matrixResidues, List.length_ofFn, List.all_eq_true, List.mem_ofFn,
    isValidPolyVecResidues_polyVecResidues, Bool.true_and, Bool.and_true]
  rintro _ ⟨i, rfl⟩
  exact isValidPolyVecResidues_polyVecResidues (pk.1 i)

/-- Canonically encoded secret keys always pass `isValidSecretKeyWord`. -/
@[simp] theorem isValidSecretKeyWord_encodeSecretKey (P : Params) [NeZero P.q]
    (s : SecretKey P) : isValidSecretKeyWord P (encodeSecretKey s) = true := by
  simp only [isValidSecretKeyWord, encodeSecretKey, Decoder.decode_enc, beq_self_eq_true,
    isValidPolyVecResidues_polyVecResidues, Bool.and_self]

/-- Canonically encoded ciphertexts always pass `isValidCiphertextWord`. -/
@[simp] theorem isValidCiphertextWord_encodeCiphertext (P : Params) (ct : Ciphertext P) :
    isValidCiphertextWord P (encodeCiphertext ct) = true := by
  have : NeZero (2 ^ P.du) := ⟨Nat.two_pow_pos _ |>.ne'⟩
  have : NeZero (2 ^ P.dv) := ⟨Nat.two_pow_pos _ |>.ne'⟩
  simp only [isValidCiphertextWord, encodeCiphertext, ciphertextDecoder.decode_enc,
    beq_self_eq_true, isValidPolyVecResidues_polyVecResidues, isValidPolyResidues_polyResidues,
    Bool.and_self]

/-- The empty word is never a valid encoded public key. -/
@[simp] theorem isValidPublicKeyWord_nil (P : Params) : isValidPublicKeyWord P [] = false := by
  have hdec : publicKeyDecoder.decode [] = ([], []) := by
    simp only [publicKeyDecoder, Decoder.pair, Decoder.list, Decoder.nat, undelimit,
      dropDelimited, frames_nil, List.map_nil]
  simp [isValidPublicKeyWord, hdec, encPublicKeyResidues, encProd_apply, delimit]

/-- The empty word is never a valid encoded ciphertext. -/
@[simp] theorem isValidCiphertextWord_nil (P : Params) : isValidCiphertextWord P [] = false := by
  have hdec : ciphertextDecoder.decode [] = ([], []) := by
    simp only [ciphertextDecoder, Decoder.pair, Decoder.list, Decoder.nat, undelimit,
      dropDelimited, frames_nil, List.map_nil]
  simp [isValidCiphertextWord, hdec, encCiphertextResidues, encProd_apply, delimit]

/-- `unitSecret P` is nonzero whenever `0 < P.k`, `0 < P.n`, and `P.q ≠ 1`. -/
theorem unitSecret_ne_zero (P : Params) (hk : 0 < P.k) (hn : 0 < P.n) (hq : P.q ≠ 1) :
    unitSecret P ≠ 0 := by
  have : Nontrivial (ZMod P.q) := ZMod.nontrivial_iff.mpr hq
  intro h
  have h0 := congrFun (congrFun h ⟨0, hk⟩) ⟨0, hn⟩
  simp only [unitSecret, Pi.zero_apply, true_and, ↓reduceIte] at h0
  exact one_ne_zero h0

/-- `nonZeroSecret P s` is never `0` when `0 < P.k`, `0 < P.n`, `1 < P.q`, and `0 < P.η₁`. -/
theorem nonZeroSecret_ne_zero (P : Params) (hk : 0 < P.k) (hn : 0 < P.n)
    (hq : 1 < P.q) (hη : 0 < P.η₁) (s : SecretKey P) :
    nonZeroSecret P s ≠ 0 := by
  unfold nonZeroSecret
  split_ifs with h
  · exact unitSecret_ne_zero P hk hn (Nat.ne_of_gt hq)
  · intro hs0
    exact h ⟨hk, hn, hq, hη, hs0⟩

private theorem unitSecretResidues_eq (P : Params) (hq : 1 < P.q) :
    unitSecretResidues P = polyVecResidues (unitSecret P) := by
  refine List.ext_getElem (by simp [unitSecretResidues, polyVecResidues]) fun j hj _ => ?_
  simp only [unitSecretResidues, polyVecResidues, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, polyResidues]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, unitSecret]
  by_cases hj0 : j = 0 <;> by_cases hi0 : i = 0
  · simp [hj0, hi0, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hq]
  · simp [hj0, hi0]
  · simp [hj0, hi0]
  · simp [hj0, hi0]

/-- Native `nonZeroSecretResidues` computes `nonZeroSecret` on typed secret keys. -/
theorem nonZeroSecretResidues_polyVecResidues (P : Params) (s : SecretKey P) :
    nonZeroSecretResidues P (polyVecResidues s) = polyVecResidues (nonZeroSecret P s) := by
  have hall : (polyVecResidues s).all (fun poly => poly.all (· == 0)) = decide (s = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [polyVecResidues, polyResidues, List.all_eq_true, List.mem_ofFn, beq_iff_eq,
      funext_iff, Pi.zero_apply]
    constructor
    · intro h j i
      exact (ZMod.val_eq_zero _).mp (h _ ⟨j, rfl⟩ _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · rintro h _ ⟨j, rfl⟩ _ hi
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hi
      simp [h j i]
  unfold nonZeroSecretResidues nonZeroSecret
  rw [hall]
  by_cases h : 0 < P.k ∧ 0 < P.n ∧ 1 < P.q ∧ 0 < P.η₁ ∧ s = 0
  · obtain ⟨hk, hn, hq, hη, hs⟩ := h
    simp only [hk, hn, hq, hη, hs, and_self, decide_true, Bool.and_self, ↓reduceIte,
      unitSecretResidues_eq P hq]
  · have hb : (decide (0 < P.k) && decide (0 < P.n) && decide (1 < P.q) && decide (0 < P.η₁) &&
        decide (s = 0)) = false := by
      simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      exact h
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte]

/-! ### Polynomial-time certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

attribute [local fun_prop]
  ComputableInPolyTime.cbdVecResidues
  ComputableInPolyTime.cbdResidues
  ComputableInPolyTime.encryptResidues
  ComputableInPolyTime.decryptResidues
  ComputableInPolyTime.publicKeyResidues

@[local fun_prop]
private theorem computableInPolyTime_isValidPolyResidues {n bound : α → ℕ}
    {poly : α → List ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hbound : ComputableInPolyTime bound input encNat)
    (hpoly : ComputableInPolyTime poly input (encList encNat)) :
    ComputableInPolyTime (fun x => isValidPolyResidues (n x) (bound x) (poly x)) input encBool := by
  have _ : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 < bound p.1))
      (encProd input encNat) encBool :=
    ComputableInPolyTime.binary_lt' (by fun_prop) (hbound.comp (by fun_prop))
  realize_ppt [isValidPolyResidues]

@[local fun_prop]
private theorem computableInPolyTime_isValidPolyVecResidues {k n bound : α → ℕ}
    {v : α → List (List ℕ)} (hk : ComputableInPolyTime k input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hbound : ComputableInPolyTime bound input encNat)
    (hv : ComputableInPolyTime v input encPolyVecResidues) :
    ComputableInPolyTime (fun x => isValidPolyVecResidues (k x) (n x) (bound x) (v x)) input
      encBool := by
  realize_ppt [isValidPolyVecResidues]

@[local fun_prop]
private theorem computableInPolyTime_isValidPublicKeyWord {P : α → Params}
    {pk : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hpk : ComputableInPolyTime pk input encBits) :
    ComputableInPolyTime (fun x => isValidPublicKeyWord (P x) (pk x)) input encBool := by
  have hdec : ComputableInPolyTime (fun x => publicKeyDecoder.decode (pk x)) input
      encPublicKeyResidues := by realize_ppt
  have _ : ComputableInPolyTime (fun x => encPublicKeyResidues (publicKeyDecoder.decode (pk x)))
      input encBits := hdec.encoding_comp.of_enc_eq fun _ => rfl
  realize_ppt [isValidPublicKeyWord]

@[local fun_prop]
private theorem computableInPolyTime_isValidSecretKeyWord {P : α → Params}
    {sk : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hsk : ComputableInPolyTime sk input encBits) :
    ComputableInPolyTime (fun x => isValidSecretKeyWord (P x) (sk x)) input encBool := by
  have hdec : ComputableInPolyTime
      (fun x => (Decoder.list (Decoder.list Decoder.nat)).decode (sk x)) input
      encPolyVecResidues := by realize_ppt
  have _ : ComputableInPolyTime
      (fun x => encPolyVecResidues ((Decoder.list (Decoder.list Decoder.nat)).decode (sk x)))
      input encBits := hdec.encoding_comp.of_enc_eq fun _ => rfl
  realize_ppt [isValidSecretKeyWord]

@[local fun_prop]
private theorem computableInPolyTime_isValidCiphertextWord {P : α → Params}
    {ct : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun x => isValidCiphertextWord (P x) (ct x)) input encBool := by
  have hdec : ComputableInPolyTime (fun x => ciphertextDecoder.decode (ct x)) input
      encCiphertextResidues := by realize_ppt
  have _ : ComputableInPolyTime (fun x => encCiphertextResidues (ciphertextDecoder.decode (ct x)))
      input encBits := hdec.encoding_comp.of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x => 2 ^ (P x).du) input encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  have _ : ComputableInPolyTime (fun x => 2 ^ (P x).dv) input encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  realize_ppt [isValidCiphertextWord]

@[local fun_prop]
private theorem computableInPolyTime_nonZeroSecretResidues {P : α → Params}
    {s : α → List (List ℕ)} (hP : ComputableInPolyTime P input encParams)
    (hs : ComputableInPolyTime s input encPolyVecResidues) :
    ComputableInPolyTime (fun x => nonZeroSecretResidues (P x) (s x)) input
      encPolyVecResidues := by
  have _ : ComputableInPolyTime (fun x => decide (1 < (P x).q)) input encBool :=
    ComputableInPolyTime.binary_lt' (.const 1) (by fun_prop)
  realize_ppt [nonZeroSecretResidues, unitSecretResidues]

/-- Deterministic encryption on words, with computed parameters and inputs. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.encDetWord {P : α → Params}
    {pk m coins : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hpk : ComputableInPolyTime pk input encBits) (hm : ComputableInPolyTime m input encBits)
    (hcoins : ComputableInPolyTime coins input encBits) :
    ComputableInPolyTime (fun x => encDetWord (P x) (pk x) (m x) (coins x)) input encBits := by
  realize_ppt [Cslib.Crypto.MLKEM.encDetWord, Cslib.Crypto.MLKEM.coinLength]

/-- Decryption on words, with computed parameters and inputs. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.decWord {P : α → Params}
    {sk ct : α → List Bool} (hP : ComputableInPolyTime P input encParams)
    (hsk : ComputableInPolyTime sk input encBits) (hct : ComputableInPolyTime ct input encBits) :
    ComputableInPolyTime (fun x => decWord (P x) (sk x) (ct x)) input
      (encSilentOption encBits) := by
  realize_ppt [Cslib.Crypto.MLKEM.decWord]

/-- The matrix sampler is uniform strict PPT in the parameters and the unary precision. -/
theorem isPPTOn_sampleMatrixResidues :
    IsPPTOn (encProd encParams encUnary) encMatrixResidues
      (fun x => sampleMatrixResidues x.1 x.2) := by
  have _ : IsPPTOn (encProd encUnary encNat) encNat
      (fun p : ℕ × ℕ => ProbComp.sampleModNat p.1 p.2) :=
    isPPTOn_sampleModNat (.fst _ _) (.snd _ _)
  realize_ppt [sampleMatrixResidues]

/-- The key words, with computed parameters, matrix rows and bits. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.keyWords {P : α → Params}
    {A : α → List (List (List ℕ))} {sBits eBits : α → List Bool}
    (hP : ComputableInPolyTime P input encParams)
    (hA : ComputableInPolyTime A input encMatrixResidues)
    (hs : ComputableInPolyTime sBits input encBits)
    (he : ComputableInPolyTime eBits input encBits) :
    ComputableInPolyTime (fun x => keyWords (P x) (A x) (sBits x) (eBits x)) input
      (encProd encBits encBits) := by
  realize_ppt [Cslib.Crypto.MLKEM.keyWords]

attribute [local fun_prop] ComputableInPolyTime.keyWords

/-- Word key generation is uniform strict PPT in the parameters and the unary precision. -/
theorem isPPTOn_keyGenWord :
    IsPPTOn (encProd encParams encUnary) (encProd encBits encBits)
      (fun x => keyGenWord x.1 x.2) := by
  have _ := isPPTOn_sampleMatrixResidues
  realize_ppt [keyGenWord]

end PolyTime

/-! ### Laws of the word algorithms -/

section Laws

variable (P : Params) [NeZero P.q]

/-- **Coins from fair bits.** Decoding `coinLength P` uniform bits as `encDetWord` does gives the
residues of K-PKE's coin law `sampleCoins P`: `r ← CBD_{η₁}^k`, `e₁ ← CBD_{η₂}^k`,
`e₂ ← CBD_{η₂}`. -/
theorem uniformList_map_coinResidues :
    (BitString.uniformList (coinLength P)).map (fun coins =>
      (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁)))),
        cbdVecResidues P.k P.n P.q P.η₂
          ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take (P.k * (P.n * (2 * P.η₂)))),
        cbdResidues P.n P.q P.η₂
          (coins.drop (P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)))))) =
      (ProbComp.eval (sampleCoins P)).map fun (r, e₁, e₂) =>
        (polyVecResidues r, polyVecResidues e₁, polyResidues e₂) := by
  set L₁ := P.k * (P.n * (2 * P.η₁))
  set L₂ := P.k * (P.n * (2 * P.η₂))
  set L₃ := P.n * (2 * P.η₂)
  have hlen : coinLength P = L₁ + (L₂ + L₃) := by simp only [coinLength, L₁, L₂, L₃]; omega
  have h₁ := uniformList_map_cbdVecResidues P.k P.n P.q P.η₁
  have h₂ := uniformList_map_cbdVecResidues P.k P.n P.q P.η₂
  have h₃ := uniformList_map_cbdResidues P.n P.q P.η₂
  calc _ = (BitString.uniformList L₁).bind fun a => (BitString.uniformList L₂).bind fun b =>
        (BitString.uniformList L₃).bind fun c =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ a, cbdVecResidues P.k P.n P.q P.η₂ b,
            cbdResidues P.n P.q P.η₂ c) := by
        have hB := BitString.uniformList_bind_split L₁ (L₂ + L₃) fun front rest =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ front,
            cbdVecResidues P.k P.n P.q P.η₂ (rest.take L₂), cbdResidues P.n P.q P.η₂ (rest.drop L₂))
        rw [hlen, PMF.map]
        simp only [Function.comp_def, List.drop_drop] at hB ⊢
        rw [hB]
        congr 1 with front : 1
        exact BitString.uniformList_bind_split L₂ L₃ fun b c =>
          PMF.pure (cbdVecResidues P.k P.n P.q P.η₁ front, cbdVecResidues P.k P.n P.q P.η₂ b,
            cbdResidues P.n P.q P.η₂ c)
    _ = ((BitString.uniformList L₁).map (cbdVecResidues P.k P.n P.q P.η₁)).bind fun r =>
        ((BitString.uniformList L₂).map (cbdVecResidues P.k P.n P.q P.η₂)).bind fun e₁ =>
          ((BitString.uniformList L₃).map (cbdResidues P.n P.q P.η₂)).bind fun e₂ =>
            PMF.pure (r, e₁, e₂) := by
        simp only [PMF.bind_map, Function.comp_def]
    _ = _ := by
        rw [h₁, h₂, h₃]
        simp only [sampleCoins, pmf_norm]

/-- **Encryption realizes K-PKE.** Encrypting an `n`-bit message `m` under the word of a public
key `pk`, with `coinLength P` fair coins, has the law of the word of K-PKE's encryption
`encrypt P pk` of `m` with coins drawn by `sampleCoins P`. -/
theorem eval_encDetWord_sampleList (pk : PublicKey P) (m : List Bool) (hm : m.length = P.n) :
    ProbComp.eval (do
      let coins ← BitString.sampleList (coinLength P)
      return encDetWord P (encodePublicKey pk) m coins) =
      (ProbComp.eval (sampleCoins P)).map fun coins =>
        encodeCiphertext (encrypt P pk (fun i => m.getD i false) coins) := by
  have hkey : publicKeyDecoder.decode (encodePublicKey pk) =
      (matrixResidues pk.1, polyVecResidues pk.2) :=
    publicKeyDecoder.decode_enc _
  have hlaw := congrArg (PMF.map fun (r, e₁, e₂) =>
      encCiphertextResidues
        (encryptResidues P (matrixResidues pk.1) (polyVecResidues pk.2) m r e₁ e₂))
    (uniformList_map_coinResidues P)
  simp only [PMF.map_comp, Function.comp_def, encryptResidues_eq] at hlaw
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  refine (PMF.bind_pure_comp _ _).trans
    ((PMF.map_congr_on_support _ _ _ fun coins hcoins => ?_).trans (hlaw.trans rfl))
  have hclen := BitString.length_of_mem_support_uniformList hcoins
  simp only [encDetWord, isValidPublicKeyWord_encodePublicKey, hm, hclen, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, hkey]

/-- **Key generation realizes K-PKE with an approximately uniform matrix and non-zero secret
normalization.** The word key generator draws `A` with independent coefficients from the bounded
modular sampler at `q.size + precision` fair bits and `s, e ← CBD_{η₁}^k`, normalizes the secret
via `nonZeroSecret`, and returns the words of `(A, A s' + e)` and `s'`. -/
theorem eval_keyGenWord (precision : ℕ) :
    ProbComp.eval (keyGenWord P precision) = (do
      let A ← PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.k => PMF.pi fun _ : Fin P.n =>
        (ProbComp.eval (ProbComp.sampleModNat (P.q.size + precision) P.q)).map
          (Nat.cast : ℕ → ZMod P.q)
      let s ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      let e ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      let s' := nonZeroSecret P s
      return (encodePublicKey (P := P) (moduleLWEKeyGen A s' e), encodeSecretKey (P := P) s')) := by
  have hA := eval_sampleModNat_coefficients P.k P.k P.n (P.q.size + precision) P.q
  have hs := uniformList_map_cbdVecResidues P.k P.n P.q P.η₁
  calc _ = (ProbComp.eval (OracleComp.replicate P.k (OracleComp.replicate P.k
        (OracleComp.replicate P.n (ProbComp.sampleModNat (P.q.size + precision) P.q))))).bind
          fun A => ((BitString.uniformList (P.k * (P.n * (2 * P.η₁)))).map
            (cbdVecResidues P.k P.n P.q P.η₁)).bind fun s =>
              ((BitString.uniformList (P.k * (P.n * (2 * P.η₁)))).map
                (cbdVecResidues P.k P.n P.q P.η₁)).bind fun e =>
                  PMF.pure (encPublicKeyResidues
                      (A, publicKeyResidues P A (nonZeroSecretResidues P s) e),
                    encPolyVecResidues (nonZeroSecretResidues P s)) := by
        simp only [keyGenWord, sampleMatrixResidues, keyWords, BitString.eval_sampleList, pmf_norm]
    _ = _ := by
        rw [hA, hs]
        simp only [pmf_norm]
        congr 1 with A : 1
        congr 1 with s : 1
        congr 1 with e : 1
        have hpk := publicKeyResidues_eq P A (nonZeroSecret P s) e
        simp only [encodePublicKey, encodeSecretKey, moduleLWEKeyGen,
          nonZeroSecretResidues_polyVecResidues, ← hpk]
        rfl

/-- The public key of `keyGenWord` is within `k * k * n / 2 ^ precision` of the exact-matrix
non-zero-secret public-key law. -/
theorem closeTo_keyGenWord_nonZero (precision : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))).bind fun A =>
        (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun s =>
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).map fun e =>
            encodePublicKey (P := P) (moduleLWEKeyGen A (nonZeroSecret P s) e))
      ((ProbComp.eval (keyGenWord P precision)).map Prod.fst)
      (((P.k * P.k * P.n : ℝ≥0) / 2 ^ precision : ℝ≥0)) := by
  have h := (closeTo_uniform_pi_sampleModNat_precision P.k P.k P.n precision P.q).bind_left
    fun A => (do
      let s ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      let e ← ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)
      return encodePublicKey (P := P) (moduleLWEKeyGen A (nonZeroSecret P s) e))
  rw [eval_keyGenWord]
  convert h using 1
  · simp only [PMF.map, pmf_norm]
  · simp only [pmf_norm]
    rfl
  · push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
    rfl

/-- The public key of the word key generator is within `k * k * n / 2 ^ precision` plus the
zero-secret mass term of the word of the public key of K-PKE's key generation `keyGen P`. -/
theorem closeTo_keyGenWord (precision : ℕ) :
    CloseTo ((ProbComp.eval (keyGen P)).map fun keys => encodePublicKey (P := P) keys.1)
      ((ProbComp.eval (keyGenWord P precision)).map Prod.fst)
      ((P.k : ℝ≥0∞) * P.k * P.n / 2 ^ precision +
        if 0 < P.k ∧ 0 < P.n ∧ 1 < P.q ∧ 0 < P.η₁ then
          ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁) 0
        else 0) := by
  have hnz : CloseTo ((ProbComp.eval (keyGen P)).map fun keys => encodePublicKey (P := P) keys.1)
      ((PMF.uniformOfFintype (Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))).bind fun A =>
        (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun s =>
          (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).map fun e =>
            encodePublicKey (P := P) (moduleLWEKeyGen A (nonZeroSecret P s) e))
      (if 0 < P.k ∧ 0 < P.n ∧ 1 < P.q ∧ 0 < P.η₁ then
        ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁) 0
      else 0) := by
    by_cases hcond : 0 < P.k ∧ 0 < P.n ∧ 1 < P.q ∧ 0 < P.η₁
    · rw [ite_eq_left hcond]
      simp only [keyGen, ProbComp.eval_uniform, pmf_norm, PMF.map]
      refine CloseTo.bind_right _ fun A _ => ?_
      have hbad := CloseTo.bind_of_bad (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁))
        ({0} : Set (SecretKey P))
        (f := fun s => (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun e =>
          PMF.pure (encodePublicKey (P := P) (moduleLWEKeyGen A s e)))
        (g := fun s => (ProbComp.eval (sampleVecCBD P.k P.n P.q P.η₁)).bind fun e =>
          PMF.pure (encodePublicKey (P := P) (moduleLWEKeyGen A (nonZeroSecret P s) e)))
        (δ := 0) fun s _ hs => by
          have hs0 : s ≠ 0 := by simpa using hs
          simp only [nonZeroSecret, hs0, and_false, ↓reduceIte]
          exact CloseTo.refl _
      simpa only [PMF.toOuterMeasure_apply_singleton, add_zero] using hbad
    · rw [ite_eq_right hcond]
      have hEq : ∀ s, nonZeroSecret P s = s := fun s => by
        simp only [nonZeroSecret]
        exact ite_eq_right fun h => hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      simp only [keyGen, ProbComp.eval_uniform, pmf_norm, PMF.map, hEq]
      exact CloseTo.refl _
  convert hnz.trans (closeTo_keyGenWord_nonZero P precision) using 1
  rw [add_comm]
  congr 1
  push_cast [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)]
  rfl

/-- Every key pair in the honest support of `keyGenWord` consists of canonical valid public and
secret keys, and when `0 < P.k`, `0 < P.n`, `1 < P.q`, and `0 < P.η₁`, the secret key is never
the all-zero secret `encodeSecretKey 0`. -/
theorem mem_support_keyGenWord (precision : ℕ) {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval (keyGenWord P precision)).support) :
    isValidPublicKeyWord P pk = true ∧ isValidSecretKeyWord P sk = true ∧
      (0 < P.k → 0 < P.n → 1 < P.q → 0 < P.η₁ → sk ≠ encodeSecretKey (P := P) 0) := by
  rw [eval_keyGenWord] at hmem
  supp_cases hmem with ⟨A, -, s, -, e, -, rfl, rfl⟩
  refine ⟨isValidPublicKeyWord_encodePublicKey P _, isValidSecretKeyWord_encodeSecretKey P _,
    fun hk hn hq hη h0 => nonZeroSecret_ne_zero P hk hn hq hη s ?_⟩
  have hres := encPolyVecResidues.injective h0
  funext j i
  have hval := congrArg (fun v => (v.getD j.val []).getD i.val 0) hres
  simp only [polyVecResidues, polyResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    j.isLt, i.isLt, ↓reduceDIte, Option.getD_some, Pi.zero_apply, ZMod.val_zero] at hval
  exact (ZMod.val_eq_zero _).mp hval

end Laws

/-- The all-zero secret key `encodeSecretKey 0` never lies in the honest support of
`keyGenWord P precision` whenever `0 < P.k`, `0 < P.n`, `1 < P.q`, and `0 < P.η₁`. -/
theorem keyGenWord_not_mem_support_zero_secret (P : Params) (hk : 0 < P.k) (hn : 0 < P.n)
    (hq : 1 < P.q) (hη : 0 < P.η₁) (precision : ℕ) (pk : List Bool) :
    (pk, encodeSecretKey (P := P) 0) ∉ (ProbComp.eval (keyGenWord P precision)).support := by
  have : NeZero P.q := ⟨by omega⟩
  exact fun h => (mem_support_keyGenWord P precision h).2.2 hk hn hq hη rfl

/-- The bound on the length of ciphertext words: `k` framed residue lists and one residue list, each
of at most `n` residues of `d_u` and `d_v` bits. -/
def ctLength (P : Params) : ℕ :=
  2 * (P.k * (2 * (P.n * (2 * P.du + 1)) + 1)) + 1 + P.n * (2 * P.dv + 1)

/-- **K-PKE as a word-level public-key encryption family.** At security parameter `κ`, the scheme
uses the parameters `P κ`: messages are words of `n` bits, coins are `coinLength (P κ)` fair bits,
ciphertexts are words of length at most `ctLength (P κ)`, and key generation draws the matrix at
precision `κ`. -/
noncomputable def kpke (P : ℕ → Params) : WordPKE where
  msgLen κ := (P κ).n
  coinLen κ := coinLength (P κ)
  ctLen κ := ctLength (P κ)
  keyGen κ := keyGenWord (P κ) κ
  encDet κ := encDetWord (P κ)
  dec κ := decWord (P κ)

/-- **K-PKE is an efficient word-level family** whenever its parameters are computable in
polynomial time from the unary security parameter. -/
theorem kpke_isEfficient {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams) :
    (kpke P).IsEfficient where
  msgLen := by realize_ppt [kpke]
  coinLen := by realize_ppt [kpke, coinLength]
  ctLen := by realize_ppt [kpke, ctLength]
  keyGen := by
    have _ := isPPTOn_keyGenWord
    realize_ppt [kpke]
  encDet := by
    have _ := @ComputableInPolyTime.encDetWord
    realize_ppt [kpke]
  dec := by
    have _ := @ComputableInPolyTime.decWord
    realize_ppt [kpke]

private theorem length_encList_encNat_le {n d : ℕ} {xs : List ℕ} (hlen : xs.length ≤ n)
    (hx : ∀ x ∈ xs, x < 2 ^ d) : (encList encNat xs).length ≤ n * (2 * d + 1) := by
  rw [length_encList]
  exact (List.sum_map_le_length_mul (c := 2 * d + 1) fun x hxs => by
    have := length_encNat_le_of_lt_two_pow (hx x hxs)
    omega).trans (Nat.mul_le_mul_right _ hlen)

private theorem lt_of_mem_compressResidues {q d x : ℕ} {a : List ℕ}
    (hx : x ∈ compressResidues q d a) : x < 2 ^ d := by
  simp only [compressResidues, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  have hp : (0 : ℤ) < ((2 ^ d : ℕ) : ℤ) := by positivity
  rw [ZMod.modulusSwitchResidue]
  have h₁ := Int.emod_nonneg ((2 * ((2 ^ d : ℕ) : ℤ) * y + q) / (2 * (q : ℤ))) hp.ne'
  have h₂ := Int.emod_lt_of_pos ((2 * ((2 ^ d : ℕ) : ℤ) * y + q) / (2 * (q : ℤ))) hp
  omega

private theorem length_addResidues_le (q : ℕ) (a b : List ℕ) :
    (addResidues q a b).length ≤ a.length := by
  simp [addResidues]

/-- Ciphertext words are at most `ctLength P` bits long, for every public-key word, message and
coin word. -/
theorem length_encDetWord_le (P : Params) (pk m coins : List Bool) :
    (encDetWord P pk m coins).length ≤ ctLength P := by
  unfold encDetWord
  split_ifs
  · simp only [encCiphertextResidues, encProd_apply, List.length_append, length_delimit,
      encryptResidues, ctLength]
    have hcomp {d : ℕ} {xs : List ℕ} (hxs : xs.length ≤ P.n) :
        (encList encNat (compressResidues P.q d xs)).length ≤ P.n * (2 * d + 1) :=
      length_encList_encNat_le (by simpa [compressResidues] using hxs)
        fun _ hx => lt_of_mem_compressResidues hx
    have hu : (encPolyVecResidues (((List.range P.k).map fun i =>
        addResidues P.q (negacyclicInnerResidues P.n P.q
          ((publicKeyDecoder.decode pk).1.map fun row => row.getD i [])
          (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁))))))
          ((cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take
            (P.k * (P.n * (2 * P.η₂))))).getD i [])).map (compressResidues P.q P.du))).length ≤
        P.k * (2 * (P.n * (2 * P.du + 1)) + 1) := by
      rw [encPolyVecResidues, length_encList, List.map_map, List.map_map]
      refine (List.sum_map_le_length_mul (c := 2 * (P.n * (2 * P.du + 1)) + 1) fun i _ => ?_)
        |>.trans_eq (by simp)
      have hle : (addResidues P.q (negacyclicInnerResidues P.n P.q
          ((publicKeyDecoder.decode pk).1.map fun row => row.getD i [])
          (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁))))))
          ((cbdVecResidues P.k P.n P.q P.η₂ ((coins.drop (P.k * (P.n * (2 * P.η₁)))).take
            (P.k * (P.n * (2 * P.η₂))))).getD i [])).length ≤ P.n :=
        (length_addResidues_le _ _ _).trans (by simp [negacyclicInnerResidues])
      have := hcomp (d := P.du) hle
      dsimp only [Function.comp_apply]
      omega
    have hv := hcomp (d := P.dv) ((length_addResidues_le P.q _ (messageResidues P.n P.q m)).trans
      ((length_addResidues_le P.q _ (cbdResidues P.n P.q P.η₂
        (coins.drop (P.k * (P.n * (2 * P.η₁)) + P.k * (P.n * (2 * P.η₂)))))).trans
        (by simp [negacyclicInnerResidues] :
          (negacyclicInnerResidues P.n P.q (publicKeyDecoder.decode pk).2
            (cbdVecResidues P.k P.n P.q P.η₁ (coins.take (P.k * (P.n * (2 * P.η₁)))))).length ≤
              P.n)))
    omega
  · simp

/-- **K-PKE ciphertexts fit their ciphertext space.** -/
theorem kpke_ciphertextFits (P : ℕ → Params) : (kpke P).CiphertextFits :=
  fun κ pk _ _ m r _ _ => length_encDetWord_le (P κ) pk m r

/-- Decrypting the word of a ciphertext under the word of a secret key computes `decrypt`. -/
theorem decWord_encode (P : Params) [NeZero P.q] (s : SecretKey P) (ct : Ciphertext P) :
    decWord P (encodeSecretKey s) (encodeCiphertext ct) = some (List.ofFn (decrypt P s ct)) := by
  rw [decWord, isValidSecretKeyWord_encodeSecretKey, isValidCiphertextWord_encodeCiphertext]
  simp only [Bool.and_self, ↓reduceIte, encodeSecretKey, encodeCiphertext,
    ciphertextDecoder.decode_enc, Decoder.decode_enc, decryptResidues_eq]

/-! ### Fail-closed rejection theorems -/

/-- `decWord` rejects the empty ciphertext word `[]` for every parameter set and secret key. -/
@[simp] theorem decWord_nil (P : Params) (sk : List Bool) : decWord P sk [] = none := by
  simp [decWord]

private theorem decWord_eq_none_of_not_validCiphertext (P : Params) (sk : List Bool)
    {ct : List Bool} (hct : isValidCiphertextWord P ct = false) :
    decWord P sk ct = none := by
  simp [decWord, hct]

/-- `decWord` rejects any non-canonically framed ciphertext word. -/
theorem decWord_eq_none_of_noncanonical_ct (P : Params) (sk ct : List Bool)
    (hnc : encCiphertextResidues (ciphertextDecoder.decode ct) ≠ ct) :
    decWord P sk ct = none := by
  refine decWord_eq_none_of_not_validCiphertext P sk ?_
  dsimp only [isValidCiphertextWord]
  rw [beq_eq_false_iff_ne.mpr hnc]
  rfl

/-- `decWord` rejects any ciphertext whose scalar polynomial `c₂` has a coefficient `≥ 2 ^ P.dv`. -/
theorem decWord_eq_none_of_ct_c2_ge (P : Params) (sk : List Bool)
    (c₁ : List (List ℕ)) (c₂ : List ℕ) {y : ℕ} (hy : y ∈ c₂) (hge : 2 ^ P.dv ≤ y) :
    decWord P sk (encCiphertextResidues (c₁, c₂)) = none := by
  refine decWord_eq_none_of_not_validCiphertext P sk ?_
  have hall : c₂.all (· < 2 ^ P.dv) = false := by
    rw [List.all_eq_false]
    exact ⟨y, hy, by simp [Nat.not_lt.mpr hge]⟩
  rw [isValidCiphertextWord, ciphertextDecoder.decode_enc]
  simp [isValidPolyResidues, hall]

/-- `decWord` rejects any ciphertext whose vector part `c₁` has a coefficient `≥ 2 ^ P.du`. -/
theorem decWord_eq_none_of_ct_c1_ge (P : Params) (sk : List Bool)
    (c₁ : List (List ℕ)) (c₂ : List ℕ) {poly : List ℕ} (hpoly : poly ∈ c₁)
    {y : ℕ} (hy : y ∈ poly) (hge : 2 ^ P.du ≤ y) :
    decWord P sk (encCiphertextResidues (c₁, c₂)) = none := by
  refine decWord_eq_none_of_not_validCiphertext P sk ?_
  have hall : c₁.all (isValidPolyResidues P.n (2 ^ P.du)) = false := by
    rw [List.all_eq_false]
    refine ⟨poly, hpoly, ?_⟩
    have hp : poly.all (· < 2 ^ P.du) = false := by
      rw [List.all_eq_false]
      exact ⟨y, hy, by simp [Nat.not_lt.mpr hge]⟩
    simp [isValidPolyResidues, hp]
  rw [isValidCiphertextWord, ciphertextDecoder.decode_enc]
  simp [isValidPolyVecResidues, hall]

/-- `decWord` rejects any ciphertext whose scalar polynomial `c₂` does not have length `P.n`. -/
theorem decWord_eq_none_of_ct_c2_length_ne (P : Params) (sk : List Bool)
    (c₁ : List (List ℕ)) (c₂ : List ℕ) (hlen : c₂.length ≠ P.n) :
    decWord P sk (encCiphertextResidues (c₁, c₂)) = none := by
  refine decWord_eq_none_of_not_validCiphertext P sk ?_
  rw [isValidCiphertextWord, ciphertextDecoder.decode_enc]
  simp [isValidPolyResidues, beq_eq_false_iff_ne.mpr hlen]

/-- `decWord` rejects any ciphertext whose vector part `c₁` does not have length `P.k`. -/
theorem decWord_eq_none_of_ct_c1_length_ne (P : Params) (sk : List Bool)
    (c₁ : List (List ℕ)) (c₂ : List ℕ) (hlen : c₁.length ≠ P.k) :
    decWord P sk (encCiphertextResidues (c₁, c₂)) = none := by
  refine decWord_eq_none_of_not_validCiphertext P sk ?_
  rw [isValidCiphertextWord, ciphertextDecoder.decode_enc]
  simp [isValidPolyVecResidues, beq_eq_false_iff_ne.mpr hlen]

/-- `encDetWord` produces a nonempty ciphertext word on valid inputs. -/
theorem encDetWord_ne_nil_of_valid (P : Params) {pk m coins : List Bool}
    (hpk : isValidPublicKeyWord P pk = true) (hm : m.length = P.n)
    (hc : coins.length = coinLength P) :
    encDetWord P pk m coins ≠ [] := by
  simp only [encDetWord, hpk, hm, hc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact encCiphertextResidues_ne_nil _

end Cslib.Crypto.MLKEM
