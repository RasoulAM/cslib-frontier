/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Threshold ElGamal Scheme, Efficiency Certificates, and Algebraic Bridges

This module defines word-level encodings, uniform polynomial-time / strict-PPT algorithms, and
exact algebraic bridges for `(t, n)` threshold ElGamal public-key encryption and decryption,
connecting `CslibFrontier/Crypto/Protocols/SecretSharing/ThresholdElGamal.lean`,
`CslibFrontier/Crypto/Computational/ElGamal.lean`, and
`CslibFrontier/Crypto/Computational/DiscreteLog/Interpolation.lean` (key dealing works over any
`PrimeOrderGroupFamily`, while partial decryption, share combination, and threshold decryption
require `DecodablePrimeOrderGroupFamily`):

1. **Structures and `enc_structure` word layouts:**
   `ThresholdParams` (`encThresholdParams`, unary threshold and party count), `PartyShare`
   (`encPartyShare`), `PublicKey` (`encPublicKey`), `KeyBundle` (`encKeyBundle`), `Ciphertext`
   (`encCiphertext`), and `DecryptionShare` (`encDecryptionShare`).
2. **Word-level threshold algorithms and uniform strict-PPT / polytime certificates:**
   - Threshold parameter and dealing-coefficient validators `validThresholdParams` and
     `validDealCoeffs`, validated Shamir key-share and verification-key dealing
     `dealKeySharesWord` (returning `Option (KeyBundle F.Desc)`), non-degenerate Shamir tail
     sampler `sampleThresholdTail`, and probabilistic key generation `thresholdKeyGenWord`
     (`computableInPolyTime_dealKeySharesWord`, `isPPTOn_sampleThresholdTail`,
     `isPPTOn_thresholdKeyGenWord`, `mem_support_sampleThresholdTail`, `validDealCoeffs_of_sample`,
     `exists_share_ne_of_dealKeySharesWord`, `mem_support_thresholdKeyGenWord`), rejecting invalid
     parameters (`t = 0`, `t > n`, or `q ≤ n`), wrong-length or empty coefficient lists, zero
     master secrets, and degree-drop/constant polynomials (for `2 ≤ t`),
   - Validated partial decryption `partialDecryptWord` (`computableInPolyTime_partialDecryptWord`),
     checking `F.isElem (d, ct.ephemeral)` and `F.isElem (d, ct.body)`,
   - Decryption-share coalition validation `validDecryptionShares`, validated Lagrange-at-zero
     combination `combineDecryptionsWord`, and validated threshold decryption `thresholdDecryptWord`
     (`computableInPolyTime_combineDecryptionsWord`, `computableInPolyTime_thresholdDecryptWord`),
     rejecting invalid parameters, under-threshold quorums, duplicate or out-of-range party indices,
     and non-group-element ciphertexts or shares via `Option`.
3. **Exact correctness bridges:**
   `partialDecryptWord_encode`, `combineDecryptionsWord_encode`,
   `combineDecryptionsWord_eq_combineDecryptions`, `thresholdDecryptWord_eq_thresholdDecrypt`, and
   `thresholdDecryptWord_smul`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (pp. 445-451), 11.8 (Exercise 11.5, p. 459),
  22.1.1 (Lemma 22.1 and Corollary 22.2, pp. 928-929), and 22.5.2 (pp. 977-984).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

/-! ## Parameters, structures, and word encodings -/

/-- `(t, n)` threshold parameters: `threshold` is the reconstruction quorum `t` (polynomial
degree `t - 1`) and `numParties` is the number of parties `n`, evaluated at points `1, ..., n`. -/
@[ext]
structure ThresholdParams where
  /-- Reconstruction quorum `t` (`1 ≤ t ≤ numParties`). -/
  threshold : ℕ
  /-- Total number of parties `n` (`1..n`). -/
  numParties : ℕ
  deriving DecidableEq

/-- Unary framing of `ThresholdParams`, ensuring party counts and thresholds bound polynomial-time
loops cleanly. -/
enc_structure encThresholdParams : ThresholdParams where
  threshold : encUnary, numParties : encUnary

/-- Validity condition for `params` in group `d`: `1 ≤ t ≤ n < F.order d`, ensuring every point
`1, ..., n` is nonzero and distinct modulo `F.order d`. -/
@[expose] def ThresholdParams.Valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) : Prop :=
  1 ≤ params.threshold ∧ params.threshold ≤ params.numParties ∧ params.numParties < F.order d

/-- Construct the algebraic `Shamir.Params` on `Fin params.numParties` over `ZMod (F.order d)`
with evaluation points `1, ..., params.numParties`. -/
@[expose] def ThresholdParams.shamirParams (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) :
    Shamir.Params (ZMod (F.order d)) (Fin params.numParties) :=
  Shamir.zmodShamirParams (Nat.lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) h.2.1) h.2.2

/-- A single party's secret share `(party, secretShare)` where `party` is its `1`-based evaluation
point `i + 1`. -/
@[ext]
structure PartyShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Secret share scalar residue modulo `F.order d`. -/
  secretShare : ℕ
  deriving DecidableEq

/-- Bit-string framing for `PartyShare`. -/
enc_structure encPartyShare : PartyShare where
  party : encNat, secretShare : encNat

/-- Public threshold key bundle containing group parameters, `(t, n)` configuration, joint public
key `u = sk • g`, and per-party verification keys `sk_i • g`. -/
@[ext]
structure PublicKey (Desc : Type) where
  /-- Public group parameters. -/
  desc : Desc
  /-- `(t, n)` threshold configuration. -/
  params : ThresholdParams
  /-- Joint public key encoding `F.encode desc (sk • g)`. -/
  jointKey : List Bool
  /-- Per-party verification key encodings `[F.encode desc (sk_1 • g), ...]`. -/
  verifyKeys : List (List Bool)
  deriving DecidableEq

/-- Bit-string framing for `PublicKey`. -/
enc_structure encPublicKey (Desc : Type) (encDesc : Desc ↪ List Bool) : PublicKey Desc where
  desc : encDesc, params : encThresholdParams, jointKey : encBits, verifyKeys : (encList encBits)

/-- Full output of threshold key generation: public key bundle and per-party secret shares. -/
@[ext]
structure KeyBundle (Desc : Type) where
  /-- Public key and per-party verification keys. -/
  publicKey : PublicKey Desc
  /-- Party secret shares for points `1, ..., n`. -/
  shares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `KeyBundle`. -/
enc_structure encKeyBundle (Desc : Type) (encDesc : Desc ↪ List Bool) : KeyBundle Desc where
  publicKey : (encPublicKey Desc encDesc), shares : (encList encPartyShare)

/-- Word-level multiplicative ElGamal ciphertext `(ephemeral, body)`. -/
@[ext]
structure Ciphertext where
  /-- Encoded ephemeral element `β • g`. -/
  ephemeral : List Bool
  /-- Encoded masked element `β • u + m`. -/
  body : List Bool
  deriving DecidableEq

/-- Bit-string framing for `Ciphertext`. -/
enc_structure encCiphertext : Ciphertext where
  ephemeral : encBits, body : encBits

/-- A single party's partial decryption share `(party, shareElem)`. -/
@[ext]
structure DecryptionShare where
  /-- `1`-based evaluation point `i + 1`. -/
  party : ℕ
  /-- Encoded partial decryption `sk_i • ct.ephemeral`. -/
  shareElem : List Bool
  deriving DecidableEq

/-- Bit-string framing for `DecryptionShare`. -/
enc_structure encDecryptionShare : DecryptionShare where
  party : encNat, shareElem : encBits

/-! ## Shamir key-share dealing -/

/-- `Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (sk :: rList)` modulo `F.order d` equals
`Shamir.share` for secret `sk` and tail coefficients `rList`. -/
theorem evalCoeffListMod_cast_eq_share (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (sk : ℕ) (rList : List ℕ)
    (hr : rList.length = params.threshold - 1) (i : Fin params.numParties) :
    (Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (sk :: rList) : ZMod (F.order d)) =
      Shamir.share (params.shamirParams F d h)
        (fun j => (rList[j.val]'(by
          dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams] at j
          exact lt_of_lt_of_eq j.isLt hr.symm) : ZMod (F.order d))) (sk : ZMod (F.order d)) i := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [Polynomial.natCast_evalCoeffListMod, List.map_cons, _root_.Polynomial.ofCoeffList_cons,
    _root_.Polynomial.eval_add, _root_.Polynomial.eval_C, _root_.Polynomial.eval_mul,
    _root_.Polynomial.eval_X, Polynomial.eval_ofCoeffList,
    Polynomial.evalCoeffList_map_eq_sum_range (Nat.cast : ℕ → ZMod (F.order d)) 0 Nat.cast_zero
      _ rList (le_of_eq hr),
    ← Fin.sum_univ_eq_sum_range, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval]
  dsimp only [ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  congr 2
  rw [Shamir.Polynomial.eval_tailPolynomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_eq j.isLt hr.symm)]
  rfl

/-- Boolean validator for `(t, n)` threshold parameters `params` in group `d`: decides
`params.Valid F d` (`1 ≤ threshold ≤ numParties < F.order d`), ensuring every evaluation point
`1, ..., numParties` is nonzero and distinct modulo `F.order d`. -/
@[expose] def validThresholdParams (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) : Bool :=
  decide (1 ≤ params.threshold) &&
    decide (params.threshold ≤ params.numParties) &&
    decide (params.numParties < F.order d)

/-- `validThresholdParams F d params = true` iff `params.Valid F d`. -/
theorem validThresholdParams_eq_true_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) :
    validThresholdParams F d params = true ↔ params.Valid F d := by
  simp only [validThresholdParams, ThresholdParams.Valid, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc]

private theorem computableInPolyTime_validThresholdParams (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams) :
    ComputableInPolyTime (fun a => validThresholdParams F (d a) (params a)) enc encBool := by
  have _ : ComputableInPolyTime (fun a => (params a).threshold) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have _ : ComputableInPolyTime (fun a => (params a).numParties) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  realize_ppt [validThresholdParams]

/-- Boolean validator for key-dealing inputs `(params, coeffs)` in group `d`: enforces
`params.Valid F d`, exact coefficient length `coeffs.length = params.threshold` (ruling out
`coeffs = []`), nonzero master secret `coeffs.headD 0 % F.order d ≠ 0`, and (for
`2 ≤ params.threshold`) nonzero leading coefficient `coeffs.getLastD 0 % F.order d ≠ 0` (ruling
out constant polynomials and degree drops). -/
@[expose] def validDealCoeffs (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) : Bool :=
  validThresholdParams F d params &&
    (coeffs.length == params.threshold) &&
    (coeffs.headD 0 % F.order d != 0) &&
    ((params.threshold == 1) || (coeffs.getLastD 0 % F.order d != 0))

/-- `validDealCoeffs F d params coeffs = true` iff `params.Valid F d`,
`coeffs.length = params.threshold`, `coeffs.headD 0 % F.order d ≠ 0`, and either
`params.threshold = 1` or `coeffs.getLastD 0 % F.order d ≠ 0`. -/
theorem validDealCoeffs_eq_true_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) :
    validDealCoeffs F d params coeffs = true ↔
      params.Valid F d ∧ coeffs.length = params.threshold ∧
        coeffs.headD 0 % F.order d ≠ 0 ∧
        (params.threshold = 1 ∨ coeffs.getLastD 0 % F.order d ≠ 0) := by
  simp only [validDealCoeffs, validThresholdParams_eq_true_iff, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, and_assoc]

private theorem computableInPolyTime_validDealCoeffs (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {coeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => validDealCoeffs F (d a) (params a) (coeffs a)) enc encBool := by
  have _ := computableInPolyTime_validThresholdParams F hd hp
  have _ : ComputableInPolyTime (fun a => (params a).threshold) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have _ : ComputableInPolyTime (fun a => (coeffs a).length) enc encNat :=
    ComputableInPolyTime.length_list_binary' hc
  have _ : ComputableInPolyTime (fun a => (coeffs a).getLastD 0) enc encNat :=
    (ComputableInPolyTime.listHeadDWithInput
      ((ComputableInPolyTime.listReverse encNat).comp hc) (.const 0)).of_enc_eq fun a => by
        rw [List.getLastD_eq_getLast?, ← List.head?_reverse, List.headD_eq_head?]
        rfl
  realize_ppt [validDealCoeffs]

/-- Deal a validated `(t, n)` threshold key bundle from coefficient list
`coeffs = [sk, a_1, ..., a_{t-1}]`, returning `none` unless `validDealCoeffs F d params coeffs`
holds. -/
@[expose] def dealKeySharesWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) : Option (KeyBundle F.Desc) :=
  if validDealCoeffs F d params coeffs then
    let parties := (List.range params.numParties).map (· + 1)
    let shares := parties.map fun p => ⟨p, Polynomial.evalCoeffListMod (F.order d) p coeffs⟩
    let jointKey := F.encodeElGamalPublicKey (d, coeffs.headD 0)
    let verifyKeys := shares.map fun sh => F.encodeElGamalPublicKey (d, sh.secretShare)
    some ⟨⟨d, params, jointKey, verifyKeys⟩, shares⟩
  else
    none

/-- `dealKeySharesWord` returns `none` whenever `validDealCoeffs F d params coeffs = false`. -/
theorem dealKeySharesWord_of_not_valid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ)
    (h : validDealCoeffs F d params coeffs = false) :
    dealKeySharesWord F d params coeffs = none := by
  simp [dealKeySharesWord, h]

/-- `dealKeySharesWord` is computable in polynomial time (under `encSilentOption`). -/
@[fun_prop]
theorem computableInPolyTime_dealKeySharesWord (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {coeffs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => dealKeySharesWord F (d a) (params a) (coeffs a)) enc
      (encSilentOption (encKeyBundle F.Desc F.encDesc)) := by
  have _ := computableInPolyTime_validDealCoeffs F hd hp hc
  have _ := F.computableInPolyTime_encodeElGamalPublicKey
  have _ := ComputableInPolyTime.optionSome (encKeyBundle F.Desc F.encDesc)
  realize_ppt [dealKeySharesWord]

/-- Sample a `(t - 1)`-coefficient Shamir tail for `(t, n)` threshold ElGamal: `[]` when `t ≤ 1`,
and `lower ++ [lead]` with `t - 2` draws from `F.sampleExp` and a nonzero leading coefficient
`lead` from `F.sampleNonzeroExp` when `2 ≤ t`. -/
@[expose] noncomputable def sampleThresholdTail (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (t : ℕ) : ProbComp (List ℕ) :=
  if t ≤ 1 then
    pure []
  else do
    let lower ← OracleComp.replicate (t - 2) (F.sampleExp n d)
    let lead ← F.sampleNonzeroExp n d
    pure (lower ++ [lead])

/-- `sampleThresholdTail` is uniform strict PPT whenever `n`, `d`, and `t` are polynomial-time. -/
@[fun_prop]
theorem isPPTOn_sampleThresholdTail (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {n t : α → ℕ} {d : α → F.Desc}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc)
    (ht : ComputableInPolyTime t enc encUnary) :
    IsPPTOn enc (encList encNat) (fun a => sampleThresholdTail F (n a) (d a) (t a)) := by
  have _ : ComputableInPolyTime (fun a => decide (t a ≤ 1)) enc encBool :=
    ComputableInPolyTime.unary_le' ht (ComputableInPolyTime.const 1)
  realize_ppt [sampleThresholdTail]

/-- Every tail in the support of `sampleThresholdTail F n d t` (for `1 ≤ t`) has length `t - 1`
and, when `2 ≤ t`, nonzero leading coefficient modulo `F.order d`. -/
theorem mem_support_sampleThresholdTail (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (t : ℕ)
    (ht1 : 1 ≤ t) {tail : List ℕ}
    (htail : tail ∈ (ProbComp.eval (sampleThresholdTail F n d t)).support) :
    tail.length = t - 1 ∧ (2 ≤ t → tail.getLastD 0 % F.order d ≠ 0) := by
  by_cases hle : t ≤ 1
  · simp only [sampleThresholdTail, hle, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at htail
    subst htail
    refine ⟨?_, fun h2 => by omega⟩
    simp only [List.length_nil]
    omega
  · simp only [sampleThresholdTail, hle, ↓reduceIte] at htail
    supp_cases htail with ⟨lower, hlower, lead, hlead, rfl⟩
    rw [ProbComp.mem_support_replicate_iff] at hlower
    obtain ⟨hlead1, hleadlt⟩ := F.mem_support_sampleNonzeroExp n d hlead
    refine ⟨?_, fun _ => ?_⟩
    · simp only [List.length_append, List.length_singleton, hlower.1]
      omega
    · simp only [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.getD_some, Nat.mod_eq_of_lt hleadlt]
      omega

/-- Any `(sk, tail)` drawn from `F.sampleNonzeroExp` and `sampleThresholdTail` under
`params.Valid F d` satisfies `validDealCoeffs F d params (sk :: tail) = true`. -/
theorem validDealCoeffs_of_sample (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (params : ThresholdParams) (hvalid : params.Valid F d) {sk : ℕ} {tail : List ℕ}
    (hsk : sk ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support)
    (htail : tail ∈ (ProbComp.eval (sampleThresholdTail F n d params.threshold)).support) :
    validDealCoeffs F d params (sk :: tail) = true := by
  obtain ⟨hsk1, hsklt⟩ := F.mem_support_sampleNonzeroExp n d hsk
  obtain ⟨hlen, hlead⟩ := mem_support_sampleThresholdTail F n d params.threshold hvalid.1 htail
  rw [validDealCoeffs_eq_true_iff]
  have ht1 := hvalid.1
  refine ⟨hvalid, ?_, ?_, ?_⟩
  · simp only [List.length_cons, hlen]
    omega
  · simp only [List.headD_cons, Nat.mod_eq_of_lt hsklt]
    omega
  · by_cases h1 : params.threshold = 1
    · exact Or.inl h1
    · right
      cases tail with
      | nil =>
        simp only [List.length_nil] at hlen
        omega
      | cons b bs =>
        exact hlead (by omega)

/-- Probabilistic `(t, n)` threshold key generation: validates `params.Valid F (d n)` (failing
closed to `pure none` on invalid parameters), draws a nonzero secret scalar via
`F.sampleNonzeroExp` (excluding the identity joint key `0`), and draws a non-degenerate Shamir
tail via `sampleThresholdTail` (excluding constant polynomials and degree drops for `2 ≤ t`). -/
@[expose] noncomputable def thresholdKeyGenWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) : ProbComp (Option (KeyBundle F.Desc)) :=
  if validThresholdParams F (d n) (params n) then
    do
      let sk ← F.sampleNonzeroExp n (d n)
      let tail ← sampleThresholdTail F n (d n) (params n).threshold
      pure (dealKeySharesWord F (d n) (params n) (sk :: tail))
  else
    pure none

/-- `thresholdKeyGenWord` fails closed to `pure none` whenever `¬ (params n).Valid F (d n)`. -/
theorem thresholdKeyGenWord_of_not_valid (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) (h : ¬ (params n).Valid F (d n)) :
    thresholdKeyGenWord F d params n = pure none := by
  have hf : validThresholdParams F (d n) (params n) = false :=
    Bool.eq_false_iff.mpr fun ht => h ((validThresholdParams_eq_true_iff F (d n) (params n)).mp ht)
  simp [thresholdKeyGenWord, hf]

/-- Whenever `dealKeySharesWord F d params coeffs = some bundle` with `2 ≤ params.threshold`,
the dealt shares are never constant: for every `c : ℕ`, some party share has `secretShare ≠ c`. -/
theorem exists_share_ne_of_dealKeySharesWord (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (coeffs : List ℕ) {bundle : KeyBundle F.Desc}
    (hdeal : dealKeySharesWord F d params coeffs = some bundle) (ht2 : 2 ≤ params.threshold)
    (c : ℕ) : ∃ sh ∈ bundle.shares, sh.secretShare ≠ c := by
  unfold dealKeySharesWord at hdeal
  split_ifs at hdeal with hv
  obtain ⟨hvalid, hlen, _, hleadCase⟩ := (validDealCoeffs_eq_true_iff F d params coeffs).mp hv
  have hlead : coeffs.getLastD 0 % F.order d ≠ 0 := hleadCase.resolve_left (by omega)
  have hshares : bundle.shares = ((List.range params.numParties).map (· + 1)).map
      fun p => ⟨p, Polynomial.evalCoeffListMod (F.order d) p coeffs⟩ := by
    rw [← Option.some.inj hdeal]
  by_contra hall
  push Not at hall
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  let k := params.threshold - 1
  let P : _root_.Polynomial (ZMod q) :=
    Polynomial.ofNatCoeffList q coeffs - _root_.Polynomial.C (c : ZMod q)
  have hPne : P ≠ 0 := fun h0 => by
    have hck := congrArg (fun f : _root_.Polynomial (ZMod q) => f.coeff k) h0
    have hne : coeffs ≠ [] := List.ne_nil_of_length_pos (by omega)
    simp only [P, _root_.Polynomial.coeff_sub, _root_.Polynomial.coeff_C, show k ≠ 0 by omega,
      ↓reduceIte, sub_zero, _root_.Polynomial.coeff_zero, Polynomial.ofNatCoeffList,
      _root_.Polynomial.coeff_ofCoeffList] at hck
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, show k = coeffs.length - 1 by omega,
      ← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast hne, Option.map_some,
      Option.getD_some] at hck
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some] at hlead
    exact hlead (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ q).mp hck))
  have hdeg : P.natDegree < params.threshold := by
    have hlt : P.degree < (coeffs.length : WithBot ℕ) :=
      (_root_.Polynomial.degree_sub_le _ _).trans_lt <| max_lt
        ((Polynomial.degree_ofCoeffList_lt _).trans_eq (by simp))
        (_root_.Polynomial.degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr (show 0 < coeffs.length by omega)))
    have hnat : P.natDegree < coeffs.length :=
      WithBot.coe_lt_coe.mp (by rwa [_root_.Polynomial.degree_eq_natDegree hPne] at hlt)
    omega
  let S : Finset (ZMod q) := (Finset.range params.numParties).image fun i => ((i + 1 : ℕ) : ZMod q)
  have hScard : S.card = params.numParties := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (Finset.mem_range.mp hi) hvalid.2.2),
      ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (Finset.mem_range.mp hj) hvalid.2.2)] at hv
    omega
  have hSsub : S ⊆ P.roots.toFinset := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hPne, _root_.Polynomial.IsRoot.def,
      _root_.Polynomial.eval_sub, _root_.Polynomial.eval_C, sub_eq_zero,
      Polynomial.ofNatCoeffList, ← Polynomial.natCast_evalCoeffListMod]
    exact congrArg Nat.cast <| hall ⟨i + 1, Polynomial.evalCoeffListMod q (i + 1) coeffs⟩ <|
      hshares.symm ▸ List.mem_map.mpr
        ⟨i + 1, List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩, rfl⟩
  have := hvalid.2.1
  have := hScard.symm.le.trans <| (Finset.card_le_card hSsub).trans <|
    (Multiset.toFinset_card_le _).trans (_root_.Polynomial.card_roots' P)
  omega

/-- Every output in the support of `thresholdKeyGenWord F d params n` under
`(params n).Valid F (d n)` is `some bundle` dealt from a validated full-degree nonzero-secret
coefficient list `sk :: tail` with `1 ≤ sk < F.order (d n)`, `tail.length = t - 1`,
non-identity joint key `bundle.publicKey.jointKey ≠ F.encode (d n) 0`, in-range party IDs
`1 ≤ sh.party ≤ numParties < F.order (d n)`, and (for `2 ≤ t`) nonzero leading coefficient
ensuring party shares are never constant across all parties. -/
theorem mem_support_thresholdKeyGenWord (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (params : ℕ → ThresholdParams) (n : ℕ) (hvalid : (params n).Valid F (d n))
    {bundleOpt : Option (KeyBundle F.Desc)}
    (hmem : bundleOpt ∈ (ProbComp.eval (thresholdKeyGenWord F d params n)).support) :
    ∃ (bundle : KeyBundle F.Desc) (sk : ℕ) (tail : List ℕ),
      bundleOpt = some bundle ∧
      dealKeySharesWord F (d n) (params n) (sk :: tail) = some bundle ∧
      1 ≤ sk ∧ sk < F.order (d n) ∧
      tail.length = (params n).threshold - 1 ∧
      bundle.publicKey.jointKey ≠ F.encode (d n) 0 ∧
      (∀ sh ∈ bundle.shares, 1 ≤ sh.party ∧ sh.party ≤ (params n).numParties ∧
        sh.party < F.order (d n)) ∧
      (2 ≤ (params n).threshold →
        tail.getLastD 0 % F.order (d n) ≠ 0 ∧
        ∀ c : ℕ, ∃ sh ∈ bundle.shares, sh.secretShare ≠ c) := by
  simp only [thresholdKeyGenWord, (validThresholdParams_eq_true_iff _ _ _).mpr hvalid,
    ↓reduceIte] at hmem
  supp_cases hmem with ⟨sk, hsk, tail, htail, rfl⟩
  obtain ⟨hsk1, hsklt⟩ := F.mem_support_sampleNonzeroExp n (d n) hsk
  obtain ⟨htailLen, htailLead⟩ :=
    mem_support_sampleThresholdTail F n (d n) (params n).threshold hvalid.1 htail
  let shares : List PartyShare := ((List.range (params n).numParties).map (· + 1)).map fun p =>
    ⟨p, Polynomial.evalCoeffListMod (F.order (d n)) p (sk :: tail)⟩
  let bundle : KeyBundle F.Desc :=
    ⟨⟨d n, params n, F.encodeElGamalPublicKey (d n, sk),
      shares.map fun sh => F.encodeElGamalPublicKey (d n, sh.secretShare)⟩, shares⟩
  have hdeal : dealKeySharesWord F (d n) (params n) (sk :: tail) = some bundle := by
    simp [dealKeySharesWord, validDealCoeffs_of_sample F n (d n) (params n) hvalid hsk htail,
      bundle, shares]
  refine ⟨bundle, sk, tail, hdeal, hdeal, hsk1, hsklt, htailLen, ?_, ?_, fun ht2 =>
    ⟨htailLead ht2, exists_share_ne_of_dealKeySharesWord F (d n) (params n) _ hdeal ht2⟩⟩
  · simp only [bundle, F.encodeElGamalPublicKey_eq_encode]
    exact (F.encode_injective (d n)).ne
      (smul_ne_zero (F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) hsk) (F.generator_ne_zero _))
  · intro sh hsh
    simp only [bundle, shares, List.mem_map, List.mem_range] at hsh
    rcases hsh with ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨Nat.succ_pos _, hi, Nat.lt_of_le_of_lt hi hvalid.2.2⟩

/-- `thresholdKeyGenWord` is uniform strict PPT whenever `d` and `params` are polynomial-time. -/
@[fun_prop]
theorem isPPTOn_thresholdKeyGenWord (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams) :
    IsPPTOn encUnary (encSilentOption (encKeyBundle F.Desc F.encDesc))
      (thresholdKeyGenWord F d params) := by
  have _ := computableInPolyTime_validThresholdParams F hd hp
  realize_ppt [thresholdKeyGenWord]

/-! ## Partial decryption and threshold decryption -/

/-- Party `sh.party`'s validated word-level partial decryption `sh.secretShare • ct.ephemeral`,
returning `none` unless both `ct.ephemeral` and `ct.body` encode valid elements of `F.Carrier d`. -/
@[expose] def partialDecryptWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sh : PartyShare) (ct : Ciphertext) : Option DecryptionShare :=
  if F.isElem (d, ct.ephemeral) && F.isElem (d, ct.body) then
    some ⟨sh.party, F.smul (d, sh.secretShare, ct.ephemeral)⟩
  else
    none

/-- On encoded group elements, `partialDecryptWord` succeeds and equals encoded `partialDecrypt`. -/
theorem partialDecryptWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (sh : PartyShare) (v e : F.Carrier d) :
    partialDecryptWord F d sh ⟨F.encode d v, F.encode d e⟩ =
      some ⟨sh.party, F.encode d (partialDecrypt (sh.secretShare : ZMod (F.order d)) (v, e))⟩ := by
  simp only [partialDecryptWord, partialDecrypt, F.isElem_encode, Bool.and_self, ↓reduceIte,
    F.smul_encode]

/-- `partialDecryptWord` is computable in polynomial time (under `encSilentOption`). -/
@[fun_prop]
theorem computableInPolyTime_partialDecryptWord (F : DecodablePrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {sh : α → PartyShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hsh : ComputableInPolyTime sh enc encPartyShare)
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => partialDecryptWord F (d a) (sh a) (ct a)) enc
      (encSilentOption encDecryptionShare) := by
  have _ := F.computableInPolyTime_isElem
  have _ := ComputableInPolyTime.optionSome encDecryptionShare
  realize_ppt [partialDecryptWord]

/-- Boolean validation predicate for a decryption-share list `shares` under `(t, n)` parameters
`params` in group `d`: enforces `params.Valid` (`1 ≤ threshold ≤ numParties < order`), quorum size
`threshold ≤ shares.length`, pairwise distinct party indices, `1 ≤ s.party ≤ numParties`, and
canonical subgroup membership `F.isElem (d, s.shareElem)` for every share. -/
@[expose] def validDecryptionShares (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (shares : List DecryptionShare) : Bool :=
  validThresholdParams F.toPrimeOrderGroupFamily d params &&
    decide (params.threshold ≤ shares.length) &&
    decide (shares.map DecryptionShare.party).Nodup &&
    shares.all fun s =>
      decide (1 ≤ s.party) && decide (s.party ≤ params.numParties) && F.isElem (d, s.shareElem)

private theorem computableInPolyTime_validDecryptionShares (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {shares : α → List DecryptionShare}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare)) :
    ComputableInPolyTime (fun a => validDecryptionShares F (d a) (params a) (shares a))
      enc encBool := by
  have _ := computableInPolyTime_validThresholdParams F.toPrimeOrderGroupFamily hd hp
  have ht : ComputableInPolyTime (fun a => (params a).threshold) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hn : ComputableInPolyTime (fun a => (params a).numParties) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  have hlen : ComputableInPolyTime (fun a => (shares a).length) enc encNat :=
    ComputableInPolyTime.length_list_binary' hsh
  have hnodup : ComputableInPolyTime
      (fun a => decide ((shares a).map DecryptionShare.party).Nodup) enc encBool :=
    ComputableInPolyTime.decide_nodup (by realize_ppt)
  have hall : ComputableInPolyTime
      (fun a => (shares a).all fun s =>
        decide (1 ≤ s.party) && decide (s.party ≤ (params a).numParties) &&
          F.isElem (d a, s.shareElem)) enc encBool :=
    ComputableInPolyTime.allWith
      (encP := encProd F.encDesc encNat) (encA := encDecryptionShare)
      (test := fun q : (F.Desc × ℕ) × DecryptionShare =>
        decide (1 ≤ q.2.party) && decide (q.2.party ≤ q.1.2) && F.isElem (q.1.1, q.2.shareElem))
      (by
        have _ := F.computableInPolyTime_isElem
        realize_ppt)
      (hd.prod hn) hsh
  realize_ppt [validDecryptionShares]

private theorem mapM_decode_eq_some_of_all_isElem (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (shares : List DecryptionShare)
    (h : ∀ s ∈ shares, F.isElem (d, s.shareElem) = true) :
    (shares.mapM fun s => (F.decode d s.shareElem).map (s.party, ·)) =
      some (shares.map fun s => (s.party, (F.decode d s.shareElem).getD 0)) :=
  List.mapM_eq_some_iff_forall₂.mpr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun s hs => by
      obtain ⟨x, hx, _⟩ := F.exists_decode_eq_some_of_isElem (h s hs)
      simp [hx]

/-- Combine validated partial decryption shares at `0` using Lagrange-at-zero weights modulo
`F.order d`, returning `none` if `params` is invalid, fewer than `params.threshold` shares are
supplied, party indices repeat or lie outside `1 .. params.numParties`, or any share fails
canonical decoding in `F.Carrier d`. -/
@[expose] def combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (shares : List DecryptionShare) : Option (List Bool) :=
  if validDecryptionShares F d params shares then
    (shares.mapM fun s => (F.decode d s.shareElem).map (s.party, ·)).map fun decoded =>
      F.encode d (F.toPrimeOrderGroupFamily.lagrangeCombine d 0 decoded)
  else
    none

/-- `combineDecryptionsWord` is computable in polynomial time on arbitrary share lists (under
`encSilentOption`). -/
@[fun_prop]
theorem computableInPolyTime_combineDecryptionsWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {shares : α → List DecryptionShare}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare)) :
    ComputableInPolyTime (fun a => combineDecryptionsWord F (d a) (params a) (shares a)) enc
      (encSilentOption encBits) := by
  have hstep : ComputableInPolyTime
      (fun q : F.Desc × DecryptionShare =>
        (q.2.party, if F.isElem (q.1, q.2.shareElem) then q.2.shareElem else F.encode q.1 0))
      (encProd F.encDesc encDecryptionShare) (encProd encNat encBits) :=
    (by realize_ppt : ComputableInPolyTime (fun q : F.Desc × DecryptionShare => q.2.party)
      (encProd F.encDesc encDecryptionShare) encNat).prod
      ((F.computableInPolyTime_isElem_app (by fun_prop) (by realize_ppt)).ite
        (by realize_ppt) (F.toPrimeOrderGroupFamily.computableInPolyTime_encode_zero (by fun_prop)))
  have hsan : ComputableInPolyTime
      (fun a => ((shares a).map fun s => (s.party, (F.decode (d a) s.shareElem).getD 0)).map
        fun s => (s.1, F.encode (d a) s.2))
      enc (encList (encProd encNat encBits)) := by
    refine (ComputableInPolyTime.mapWith
        (encP := F.encDesc) (encA := encDecryptionShare) (encB := encProd encNat encBits)
        hstep hd hsh).of_enc_eq fun a => ?_
    simp [List.map_map, Function.comp_def, F.encode_decode_getD]
  have hlag := F.toPrimeOrderGroupFamily.computableInPolyTime_encode_lagrangeCombine hd (.const 0)
    hsan
  refine ((computableInPolyTime_validDecryptionShares F hd hp hsh).ite
      ((ComputableInPolyTime.optionSome encBits).comp hlag) (.const none)).of_enc_eq fun a => ?_
  by_cases hv : validDecryptionShares F (d a) (params a) (shares a) = true
  · have his : ∀ s ∈ shares a, F.isElem (d a, s.shareElem) = true := by
      have hv' := hv
      simp only [validDecryptionShares, Bool.and_eq_true, List.all_eq_true] at hv'
      exact fun s hs => (hv'.2 s hs).2
    simp only [combineDecryptionsWord, hv, ↓reduceIte,
      mapM_decode_eq_some_of_all_isElem F (d a) (shares a) his, Option.map_some, Function.comp_def]
  · simp [combineDecryptionsWord, hv]

/-- On a valid quorum of pairwise-distinct in-range encoded group-element shares,
`combineDecryptionsWord` succeeds and equals `some (F.encode d (lagrangeCombine ...))`. -/
theorem combineDecryptionsWord_encode (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (elems : List (ℕ × F.Carrier d)) (hnodup : (elems.map Prod.fst).Nodup)
    (hparty : ∀ e ∈ elems, 1 ≤ e.1 ∧ e.1 ≤ params.numParties)
    (hlen : params.threshold ≤ elems.length) :
    combineDecryptionsWord F d params
        (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)) =
      some (F.encode d (F.toPrimeOrderGroupFamily.lagrangeCombine d 0 elems)) := by
  have hval : validDecryptionShares F d params
      (elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare)) = true := by
    simp only [validDecryptionShares, validThresholdParams_eq_true_iff, List.length_map,
      List.map_map, Function.comp_def, List.all_map, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, F.isElem_encode, and_true]
    exact ⟨⟨⟨h, hlen⟩, hnodup⟩, fun e he => hparty e he⟩
  have his : ∀ s ∈ elems.map fun e => (⟨e.1, F.encode d e.2⟩ : DecryptionShare),
      F.isElem (d, s.shareElem) = true := by
    intro s hs
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hs
    exact F.isElem_encode d e.2
  simp [combineDecryptionsWord, hval, mapM_decode_eq_some_of_all_isElem F d _ his,
    List.map_map, Function.comp_def, F.decode_encode]

/-- Validated threshold ElGamal decryption on ciphertext `ct` from coalition partial decryptions
`shares` under `params`, returning `none` unless both `ct.ephemeral` and `ct.body` encode valid
elements of `F.Carrier d` and `combineDecryptionsWord` accepts `shares`. -/
@[expose] def thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (shares : List DecryptionShare) (ct : Ciphertext) :
    Option (List Bool) :=
  if F.isElem (d, ct.ephemeral) && F.isElem (d, ct.body) then
    (combineDecryptionsWord F d params shares).map (F.wordSub d ct.body)
  else
    none

/-- `thresholdDecryptWord` is computable in polynomial time (under `encSilentOption`). -/
@[fun_prop]
theorem computableInPolyTime_thresholdDecryptWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {shares : α → List DecryptionShare} {ct : α → Ciphertext}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hsh : ComputableInPolyTime shares enc (encList encDecryptionShare))
    (hct : ComputableInPolyTime ct enc encCiphertext) :
    ComputableInPolyTime (fun a => thresholdDecryptWord F (d a) (params a) (shares a) (ct a))
      enc (encSilentOption encBits) := by
  have _ := F.computableInPolyTime_isElem
  have hmap : ComputableInPolyTime
      (fun a => (combineDecryptionsWord F (d a) (params a) (shares a)).map
        (F.wordSub (d a) (ct a).body)) enc (encSilentOption encBits) :=
    ComputableInPolyTime.optionMapWithInput
      (computableInPolyTime_combineDecryptionsWord F hd hp hsh)
      (by realize_ppt)
  realize_ppt [thresholdDecryptWord]

/-- `combineDecryptionsWord` on any authorized `Nodup` coalition list `sList` equals
`some (F.encode d (combineDecryptions ...))`. -/
theorem combineDecryptionsWord_eq_combineDecryptions (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length)
    (dMap : Fin params.numParties → F.Carrier d) :
    combineDecryptionsWord F d params
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
      some (F.encode d (combineDecryptions (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap)) := by
  have h1 :
      (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) =
        (sList.map fun i => (i.val + 1, dMap i)).map fun e => ⟨e.1, F.encode d e.2⟩ := by
    simp [List.map_map, Function.comp_def]
  have hmap : ((sList.map fun i => (i.val + 1, dMap i)).map Prod.fst) =
      sList.map fun i : Fin params.numParties => i.val + 1 := by
    simp [List.map_map, Function.comp_def]
  have hnodup : ((sList.map fun i => (i.val + 1, dMap i)).map Prod.fst).Nodup := by
    rw [hmap]
    exact hs.map fun _ _ hij => Fin.ext (by omega)
  have hparty :
      ∀ e ∈ sList.map fun i => (i.val + 1, dMap i), 1 ≤ e.1 ∧ e.1 ≤ params.numParties := by
    intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    exact ⟨Nat.succ_pos _, i.isLt⟩
  rw [h1, combineDecryptionsWord_encode F d params h _ hnodup hparty (by simpa using hlen)]
  congr 2
  have hnodes :
      (((sList.map fun i : Fin params.numParties => i.val + 1)).map
        (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    rw [List.map_map]
    refine hs.map ?_
    intro i j hij
    exact (params.shamirParams F.toPrimeOrderGroupFamily d h).point_injective hij
  unfold PrimeOrderGroupFamily.lagrangeCombine combineDecryptions
  rw [hmap, List.map_map, ← List.sum_toFinset _ hs, ← Finset.sum_coe_sort sList.toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_def]
  have hiMem : i.val.val + 1 ∈ sList.map fun j : Fin params.numParties => j.val + 1 :=
    List.mem_map.mpr ⟨i.val, List.mem_toFinset.mp i.property, rfl⟩
  have himg : (sList.map fun j : Fin params.numParties => j.val + 1).toFinset =
      sList.toFinset.image fun j : Fin params.numParties => j.val + 1 := by
    ext x
    simp [List.mem_map]
  refine congrArg (fun c : ZMod (F.order d) => c • dMap i.val) ?_
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodes hiMem 0,
    Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis, Nat.cast_zero,
    Lagrange.eval_basis, Lagrange.eval_basis, himg]
  symm
  refine Finset.prod_bij (fun (j : sList.toFinset) _ => j.val.val + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun heq => hj.1 (Subtype.ext (Fin.ext (by omega))),
      Finset.mem_image_of_mem _ j.property⟩
  · intro a _ b _ hab
    exact Subtype.ext (Fin.ext (by omega))
  · intro y hy
    rw [Finset.mem_erase, Finset.mem_image] at hy
    obtain ⟨hne, j, hj, rfl⟩ := hy
    exact ⟨⟨j, hj⟩,
      Finset.mem_erase.mpr ⟨fun heq => hne (congrArg (fun k : sList.toFinset => k.val.val + 1) heq),
        Finset.mem_univ _⟩, rfl⟩
  · intro j _
    rfl

/-- **Word-level threshold decryption bridges directly to `thresholdDecrypt`**. -/
theorem thresholdDecryptWord_eq_thresholdDecrypt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length)
    (dMap : Fin params.numParties → F.Carrier d) (v e : F.Carrier d) :
    thresholdDecryptWord F d params
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare))
        ⟨F.encode d v, F.encode d e⟩ =
      some (F.encode d (thresholdDecrypt (params.shamirParams F.toPrimeOrderGroupFamily d h)
        sList.toFinset dMap (v, e))) := by
  simp only [thresholdDecryptWord, F.isElem_encode, Bool.and_self, ↓reduceIte,
    combineDecryptionsWord_eq_combineDecryptions F d params h hs hlen dMap, Option.map_some,
    F.wordSub_encode, thresholdDecrypt]

/-- **Authorized word-level threshold decryption correctness**: any `Nodup` coalition list `sList`
of length at least `params.threshold` recovers `some (F.encode d m)` from partial decryptions of
`(β • g, β • (sk • g) + m)`. -/
theorem thresholdDecryptWord_smul (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (r : Randomness (params.shamirParams F.toPrimeOrderGroupFamily d h)) (sk : ZMod (F.order d))
    (m : F.Carrier d) (β : ZMod (F.order d))
    {sList : List (Fin params.numParties)} (hs : sList.Nodup)
    (hlen : params.threshold ≤ sList.length) :
    let ct := Ciphertext.mk (F.encode d (β • F.generator d))
      (F.encode d (β • (sk • F.generator d) + m))
    let dMap : Fin params.numParties → F.Carrier d :=
      fun i => partialDecrypt (Shamir.share (params.shamirParams F.toPrimeOrderGroupFamily d h) r
        sk i) (β • F.generator d, β • (sk • F.generator d) + m)
    thresholdDecryptWord F d params
        (sList.map fun i => (⟨i.val + 1, F.encode d (dMap i)⟩ : DecryptionShare)) ct =
      some (F.encode d m) := by
  have hauth :
      Shamir.authorized (params.shamirParams F.toPrimeOrderGroupFamily d h) sList.toFinset := by
    rw [Shamir.authorized, List.toFinset_card_of_nodup hs]
    change (params.threshold - 1) + 1 ≤ sList.length
    have := h.1
    omega
  dsimp only
  rw [thresholdDecryptWord_eq_thresholdDecrypt F d params h hs hlen _
    (β • F.generator d) (β • (sk • F.generator d) + m)]
  exact congrArg (fun x => some (F.encode d x))
    (Protocols.SecretSharing.ThresholdElGamal.thresholdDecrypt_smul
      (params.shamirParams F.toPrimeOrderGroupFamily d h) r sk (F.generator d) m β hauth)

end Cslib.Crypto.ThresholdElGamal
