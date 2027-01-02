/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PRHL
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ring-LWE public-key encryption

Public-key encryption over the Ring-LWE ring `R_q = Negacyclic (ZMod q) d`
([LyubashevskyPeikertRegev2010]) shared by BFV ([FanVercauteren2012]), CKKS (both with `η = 1`) and
BGV ([BrakerskiGentryVaikuntanathan2014], `η = t`): the key is `pk = (a, a * s + η • e)` and a
plaintext polynomial `m_q` is encrypted as `(pk.mask * u + η • e₀, pk.body * u + η • e₁ + m_q)`.
Security is proved in two hops through the hidden-bit key-replacement distinguisher
`Encryption.keyDistinguisherOn` of `Encryption.advantage_publicKeyGameOn_le`: the honest key is
replaced by a uniform one (statistically for the sampled mask, then by one-sample Module-LWE on
`(s, e)` scaled by `η`), and a uniform key together with an encryption of zero is replaced by an
independent uniform key and ciphertext (two-sample Module-LWE on `(u, (e₀, e₁))` scaled by `η`),
after which the challenge ciphertext is independent of the challenge bit. `Family.encrypt`
validates canonical public-key framing and body residue bounds (`validPKWord`) as well as canonical
length-`d` plaintext-polynomial residue encoding (`validMsgWord`), failing closed to `pure []` on
malformed or non-canonical inputs; the scheme therefore satisfies `Encryption.INDCPAOn
F.validMessages`.

## Scope

Single-key public-key encryption without evaluation keys: `keyGenDet η s a e` is a BGV-style
encryption of zero (`BGV.encryptMod η s a e 0`), while relinearization, rotation and bootstrapping
keys, and their circular-security assumptions, stay in the scheme modules. Compare
`CslibFrontier/Crypto/Computational/SIS/ModuleEncryption.lean`, which covers rank-`k` module PKE for
Boolean messages at the law level (`publicKey_indistinguishable_of_decisionModuleLWE`). The nearest
chosen-message result is `Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`:
`Encryption.INDCPAOn` for K-PKE from `DecisionModuleLWEWith` at module rank `k`, with the
centered-binomial laws and bit messages which that scheme fixes; here the notion is
`Encryption.INDCPAOn F.validMessages` over canonical degree-`d` plaintext polynomials modulo `q`,
the rank is one, and the noise is scaled by `η`. The secret,
ephemeral and error samplers of a `Family` are arbitrary caller-supplied `ProbComp` programs,
matching the arbitrary laws of `DecisionModuleLWEWith`; the encryption-error samplers `sampleE0` and
`sampleE1` may differ, and the two-sample error law `Family.encErrorLaw` is i.i.d. when they agree.
The mask `a` is sampled by the scheme with `ProbComp.sampleModNat`, so every positive modulus is
supported. Uniform strict PPT realizability is required only where it is used: the key samplers for
`Family.isPPTOn_keyGen`, and the encryption samplers for `Family.isPPTOn_encrypt` and the security
theorem. No word-level decryption is defined here: correctness is stated for
`encryptDet ∘ keyGenDet` on bounded integer inputs and connects to `Family` via the joint key law
`Family.eval_keyGen` and `Family.eval_encrypt`. Security uses two instances of the standard decision
Module-LWE assumption (rank one, with one and with two samples) and needs `η` invertible modulo `q`;
no new assumption is introduced. The references are background only; no `register_result` entry is
claimed.

## Main definitions

* `keyGenDet`, `encryptDet`, `pkNoiseBound`: deterministic algebra and the encryption noise bound
  (residue-list decoding reuses `Cslib.Crypto.decodePolyResidues` from
  `CslibFrontier/Crypto/Computational/SIS/Native.lean`).
* `Cslib.Crypto.RLWE.PublicKey.mulAddRes` (interface lemma `mulAddRes_eq`),
  `Cslib.Crypto.RLWE.PublicKey.sumResidues` (interface lemma `sumResidues_eq`),
  `Cslib.Crypto.RLWE.PublicKey.ctWord` (interface lemma `ctWord_eq`): residue-list multiply-add,
  coefficientwise summation, and single-ciphertext word encoding helpers.
* `Cslib.Crypto.RLWE.PublicKey.coeffResidues_eq_polyResidues`,
  `Cslib.Crypto.RLWE.PublicKey.decode_encodeCiphertext`: residue-list and ciphertext-word
  conversion interface lemmas.
* `Cslib.Crypto.RLWE.PublicKey.validPKWord` (interface lemmas `validPKWord_encodeCiphertext`,
  `validPKWord_nil`, `validPKWord_eq_true_iff`), `Cslib.Crypto.RLWE.PublicKey.validMsgWord`
  (interface lemmas `validMsgWord_encList`, `validMsgWord_polyResidues`,
  `validMsgWord_coeffResidues`, `validMsgWord_eq_true_iff`): canonical public-key and plaintext
  word validators.
* `Family`, `Family.validMessages` (certificate `Family.computableInPolyTime_validMessages`),
  `Family.samplePKWord` (interface lemma `Family.eval_samplePKWord`), `Family.idealPKWord`,
  `Family.keyGen`, `Family.encrypt`: challenge-pair admissibility, conditional public-key draw (and
  its uniform-mask ideal law), and the word-level scheme.
* `Family.rankOneLaw`, `Family.secretLaw`, `Family.pkErrorLaw`, `Family.ephemLaw`,
  `Family.encErrorLaw`: the Module-LWE secret and error laws induced by the samplers.
* `Cslib.Crypto.RLWE.PublicKey.encryptDetResidues` (`encryptDetResidues_eq`,
  `computableInPolyTime_encryptDetResidues`): residue-list deterministic encryption reusing
  `mulAddRes`.
* `Cslib.Crypto.RLWE.PublicKey.encryptWithAuxKey` (interface lemmas `encryptWithAuxKey_encProd`,
  `encryptWithAuxKey_of_not_canonical_epk`): encryption under a framed `(aux, pk)` word.

## Main results

* `phase_encryptDet_keyGenDet`, `abs_pkNoise_le`, `bfv_decrypt_encryptDet`,
  `bgv_decrypt_encryptDet`: phase, noise and BFV/BGV decryption correctness of fresh encryptions.
* `Family.isPPTOn_samplePKWord`, `Family.isPPTOn_keyGen`, `Family.isPPTOn_encrypt`,
  `Family.eval_keyGen`, `Family.eval_encrypt`, `Family.encrypt_of_invalid_pk`,
  `Family.encrypt_of_invalid_msg`: efficiency, fail-closed rejection on malformed inputs, and exact
  correspondence to `keyGenDet` and `encryptDet`.
* `Family.closeTo_samplePKWord`: statistical distance at most `1 / 2 ^ κ` between
  `samplePKWord κ s` and `idealPKWord κ s`.
* `Cslib.Crypto.RLWE.PublicKey.Family.uniformPK_advantage_negligible`,
  `Family.indCPAOn_of_decisionModuleLWEWith`: uniform-public-key second hop and chosen-message
  security under `Family.validMessages`.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_encryptWithAuxKey`,
  `Cslib.Crypto.RLWE.PublicKey.indCPAOn_withAuxKey_of_keyIndistinguishable`: PPT realizability and
  auxiliary-data `IND-CPA` lift from key-generator indistinguishability.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014 (ITCS
  2012; IACR ePrint 2011/277).
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM

/-! ### Deterministic algebra and decryption correctness -/

/-- Public key `(a, a * s + η • e_pk)` for secret `s`, uniform mask `a` and key error `e_pk`
(equals `BGV.encryptMod η s a e_pk 0`). -/
@[expose] def keyGenDet (η : ℕ) {d q : ℕ} (s a e_pk : Negacyclic (ZMod q) d) : Ciphertext d q :=
  ⟨a, a * s + (η : ZMod q) • e_pk⟩

/-- Encryption `(pk.mask * u + η • e₀, pk.body * u + η • e₁ + m_q)` of a plaintext polynomial `m_q`
under ephemeral secret `u` and errors `e₀, e₁`. -/
@[expose] def encryptDet (η : ℕ) {d q : ℕ} (pk : Ciphertext d q)
    (u e₀ e₁ m_q : Negacyclic (ZMod q) d) : Ciphertext d q :=
  ⟨pk.mask * u + (η : ZMod q) • e₀, pk.body * u + (η : ZMod q) • e₁ + m_q⟩

/-- Phase of an encryption under an arbitrary key. -/
theorem phase_encryptDet (η : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d) (pk : Ciphertext d q)
    (u e₀ e₁ m_q : Negacyclic (ZMod q) d) :
    (encryptDet η pk u e₀ e₁ m_q).phase s =
      pk.phase s * u + (η : ZMod q) • (e₁ - e₀ * s) + m_q := by
  simp only [Ciphertext.phase, encryptDet, Algebra.smul_def]
  ring

/-- Phase of an encryption under an honestly generated key: `η • (e_pk * u + e₁ - e₀ * s) + m_q`. -/
theorem phase_encryptDet_keyGenDet (η : ℕ) {d q : ℕ}
    (s a e_pk u e₀ e₁ m_q : Negacyclic (ZMod q) d) :
    (encryptDet η (keyGenDet η s a e_pk) u e₀ e₁ m_q).phase s =
      (η : ZMod q) • (e_pk * u + e₁ - e₀ * s) + m_q := by
  rw [phase_encryptDet]
  simp only [Ciphertext.phase, keyGenDet, Algebra.smul_def]
  ring

/-- `ℓ_∞` bound `d * B_e * B_u + B_e' + d * B_e' * B_s` on the encryption noise
`e_pk * u + e₁ - e₀ * s`. -/
@[expose] def pkNoiseBound (d B_s B_e B_u B_e' : ℕ) : ℕ := d * B_e * B_u + B_e' + d * B_e' * B_s

/-- The encryption noise `e_pk * u + e₁ - e₀ * s` of integer polynomials is bounded by
`pkNoiseBound`. -/
theorem abs_pkNoise_le {d B_s B_e B_u B_e' : ℕ} {s e_pk u e₀ e₁ : Negacyclic ℤ d}
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e') (i : Fin d) :
    |(e_pk * u + e₁ - e₀ * s).coeffs i| ≤ pkNoiseBound d B_s B_e B_u B_e' := by
  have h₁ := abs_negacyclicMul_le he hu i
  have h₂ := abs_negacyclicMul_le he₀ hs i
  simp only [coeffs_sub, coeffs_add, coeffs_mul, Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
  have := abs_sub (negacyclicMul e_pk.coeffs u.coeffs i + e₁.coeffs i)
    (negacyclicMul e₀.coeffs s.coeffs i)
  have := abs_add_le (negacyclicMul e_pk.coeffs u.coeffs i) (e₁.coeffs i)
  push_cast [pkNoiseBound]
  linarith [he₁ i]

/-- **BFV public-key decryption correctness** (`η = 1`): an encryption of `Δ • plainLift m` under an
honest key decrypts to `m` whenever the integer secret and errors satisfy the noise budget
`2 * (t * pkNoiseBound + (q % t) * (t - 1)) < q`. -/
theorem bfv_decrypt_encryptDet {d t q B_s B_e B_u B_e' : ℕ} [NeZero t]
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e')
    (hq : 2 * (t * pkNoiseBound d B_s B_e B_u B_e' + (q % t) * (t - 1)) < q) :
    BFV.decrypt t (castPoly s)
      (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))) = m :=
  BFV.decrypt_correct_of_nat_bound _ _ m (e_pk * u + e₁ - e₀ * s)
    (by
      rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, map_add, add_comm]
      simp)
    (abs_pkNoise_le hs he hu he₀ he₁) hq

/-- **BGV public-key decryption correctness** (`η = t`): an encryption of `centerLiftPoly m` under
an honest key decrypts to `m` whenever `2 * (t / 2 + t * pkNoiseBound) < q`. -/
theorem bgv_decrypt_encryptDet {d t q B_s B_e B_u B_e' : ℕ} [NeZero t]
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e')
    (hq : 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') < q) :
    BGV.decrypt t (castPoly s)
      (encryptDet t (keyGenDet t (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly (centerLiftPoly m))) = m := by
  have hv (i : Fin d) : 2 * |(centerLiftPoly m + (t : ℤ) • (e_pk * u + e₁ - e₀ * s)).coeffs i| <
      q := by
    have hm := abs_centerLiftPoly_le m i
    have hn := mul_le_mul_of_nonneg_left (abs_pkNoise_le hs he hu he₀ he₁ i)
      (Int.natCast_nonneg t)
    have htri := abs_add_le ((centerLiftPoly m).coeffs i)
      ((t : ℤ) * (e_pk * u + e₁ - e₀ * s).coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] at htri
    simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq' : (2 : ℤ) * (((t / 2 : ℕ) : ℤ) + (t : ℤ) * (pkNoiseBound d B_s B_e B_u B_e' : ℤ)) <
        q := by exact_mod_cast hq
    linarith
  simpa only [castPoly_centerLiftPoly] using
    BGV.decrypt_correct (t := t) _ _ (centerLiftPoly m) (e_pk * u + e₁ - e₀ * s)
      (by
        rw [phase_encryptDet_keyGenDet, map_add, BGV.castPoly_smul_nat, add_comm]
        simp) hv

/-! ### Residue words -/

/-- `coeffResidues` coincides with `polyResidues` on the polynomial's coefficient vector. -/
theorem coeffResidues_eq_polyResidues {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    coeffResidues p = polyResidues p.coeffs :=
  List.ext_getElem (by simp [coeffResidues, polyResidues]) fun i hi _ => by
    have hid : i < d := by simpa [coeffResidues] using hi
    simp [coeffResidues, polyResidues, flattenPolyVec, Fin.modNat, Nat.mod_eq_of_lt hid]

private theorem padResidues_eq_coeffResidues {d q : ℕ} (l : List ℕ) :
    padResidues d q l = coeffResidues (decodePolyResidues d q l) :=
  (padResidues_eq_polyResidues l).trans (coeffResidues_eq_polyResidues _).symm

/-- `a * u + c • e` on residue lists, reading `u` and `e` with `decodePolyResidues`. -/
@[expose] def mulAddRes (d q c : ℕ) (a u e : List ℕ) : List ℕ :=
  addResidues q (negacyclicMulResidues d q a (padResidues d q u))
    (scaleResidues q c (padResidues d q e))

/-- `mulAddRes` agrees with polynomial multiply-add on `polyResidues`. -/
theorem mulAddRes_eq {d q : ℕ} [NeZero q] (c : ℕ) (a : Negacyclic (ZMod q) d)
    (u e : List ℕ) :
    mulAddRes d q c (polyResidues a.coeffs) u e =
      polyResidues
        (a * decodePolyResidues d q u + (c : ZMod q) • decodePolyResidues d q e).coeffs := by
  rw [mulAddRes, padResidues_eq_polyResidues, padResidues_eq_polyResidues,
    scaleResidues_polyResidues]
  change addResidues q (negacyclicMulResidues d q (List.ofFn fun i => (a.coeffs i).val)
    (List.ofFn fun i => ((decodePolyResidues d q u).coeffs i).val)) _ = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  exact addResidues_polyResidues _ _

/-- Native residue-list realization of `encryptDet`, reusing `mulAddRes` on the padded public-key
mask and body. -/
@[expose] def encryptDetResidues (d q η : ℕ) (pk : List ℕ × List ℕ) (u e₀ e₁ m : List ℕ) :
    List ℕ × List ℕ :=
  (mulAddRes d q η (padResidues d q pk.1) u e₀,
    addResidues q (mulAddRes d q η (padResidues d q pk.2) u e₁) (padResidues d q m))

/-- `encryptDetResidues` agrees with `encryptDet` on canonical public-key residue pairs. -/
theorem encryptDetResidues_eq {d q : ℕ} [NeZero q] (η : ℕ) (pk : Ciphertext d q)
    (u e₀ e₁ m : List ℕ) :
    encryptDetResidues d q η (polyResidues pk.mask.coeffs, polyResidues pk.body.coeffs) u e₀ e₁ m =
      (polyResidues (encryptDet η pk (decodePolyResidues d q u) (decodePolyResidues d q e₀)
          (decodePolyResidues d q e₁) (decodePolyResidues d q m)).mask.coeffs,
        polyResidues (encryptDet η pk (decodePolyResidues d q u) (decodePolyResidues d q e₀)
          (decodePolyResidues d q e₁) (decodePolyResidues d q m)).body.coeffs) := by
  simp only [encryptDetResidues, padResidues_eq_polyResidues, decodePolyResidues_polyResidues,
    mulAddRes_eq, addResidues_polyResidues, encryptDet, coeffs_add]

private theorem computableInPolyTime_mulAddRes {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {a u e : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hu : ComputableInPolyTime u enc (encList encNat))
    (he : ComputableInPolyTime e enc (encList encNat)) :
    ComputableInPolyTime (fun x => mulAddRes (d x) (q x) (η x) (a x) (u x) (e x))
      enc (encList encNat) := by
  have hpU : ComputableInPolyTime (fun x => padResidues (d x) (q x) (u x))
      enc (encList encNat) := by realize_ppt
  have hpE : ComputableInPolyTime (fun x => padResidues (d x) (q x) (e x))
      enc (encList encNat) := by realize_ppt
  have hmul : ComputableInPolyTime (fun x => negacyclicMulResidues (d x) (q x) (a x)
      (padResidues (d x) (q x) (u x))) enc (encList encNat) := by realize_ppt
  have hsc : ComputableInPolyTime (fun x => scaleResidues (q x) (η x)
      (padResidues (d x) (q x) (e x))) enc (encList encNat) := by realize_ppt
  unfold mulAddRes
  realize_ppt

/-- `encryptDetResidues` is computable in uniform polynomial time with unary `d` and binary
`q, η, pk, u, e₀, e₁, m`. -/
@[fun_prop]
theorem computableInPolyTime_encryptDetResidues {α : Type} {enc : α ↪ List Bool}
    {d q η : α → ℕ} {pk : α → List ℕ × List ℕ} {u e₀ e₁ m : α → List ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat)
    (hpk : ComputableInPolyTime pk enc (encProd (encList encNat) (encList encNat)))
    (hu : ComputableInPolyTime u enc (encList encNat))
    (he₀ : ComputableInPolyTime e₀ enc (encList encNat))
    (he₁ : ComputableInPolyTime e₁ enc (encList encNat))
    (hm : ComputableInPolyTime m enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => encryptDetResidues (d x) (q x) (η x) (pk x) (u x) (e₀ x) (e₁ x) (m x))
      enc (encProd (encList encNat) (encList encNat)) := by
  have hp1 : ComputableInPolyTime (fun x => padResidues (d x) (q x) (pk x).1)
      enc (encList encNat) := by realize_ppt
  have hp2 : ComputableInPolyTime (fun x => padResidues (d x) (q x) (pk x).2)
      enc (encList encNat) := by realize_ppt
  have h0 := computableInPolyTime_mulAddRes hd hq hη hp1 hu he₀
  have h1a := computableInPolyTime_mulAddRes hd hq hη hp2 hu he₁
  have hpm : ComputableInPolyTime (fun x => padResidues (d x) (q x) (m x))
      enc (encList encNat) := by realize_ppt
  have h1 : ComputableInPolyTime (fun x => addResidues (q x)
      (mulAddRes (d x) (q x) (η x) (padResidues (d x) (q x) (pk x).2) (u x) (e₁ x))
      (padResidues (d x) (q x) (m x))) enc (encList encNat) := by realize_ppt
  exact h0.prod h1

/-- Coefficientwise sum modulo `q` of residue lists, padded with `0` or truncated to length `d`. -/
@[expose] def sumResidues (d q : ℕ) (bodies : List (List ℕ)) : List ℕ :=
  (List.range d).map fun i => (bodies.map fun b => b.getD i 0).sum % q

/-- `sumResidues` computes the residue list of the summed decoded polynomials. -/
theorem sumResidues_eq {d q : ℕ} (bodies : List (List ℕ)) :
    sumResidues d q bodies =
      polyResidues ((bodies.map (decodePolyResidues d q)).sum).coeffs := by
  have hsum (bs : List (List ℕ)) (i : Fin d) :
      (((bs.map fun b => b.getD i.val 0).sum : ℕ) : ZMod q) =
        ((bs.map (decodePolyResidues d q)).sum).coeffs i := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, coeffs_add, Pi.add_apply, ih]
      simp [decodePolyResidues]
  apply List.ext_getElem (by simp [sumResidues, polyResidues]) fun i hi _ => ?_
  have hid : i < d := by simpa [sumResidues] using hi
  simp only [sumResidues, List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
    ← ZMod.val_natCast]
  exact congrArg ZMod.val (hsum bodies ⟨i, hid⟩)

/-- The word of the ciphertext with mask residues `c₀` and body residues `c₁`. -/
@[expose] def ctWord (d q : ℕ) (c₀ c₁ : List ℕ) : List Bool := encodeRLWEBatchResidues d q [c₀] [c₁]

/-- `ctWord` on `polyResidues` equals `encodeCiphertext`. -/
theorem ctWord_eq {d q : ℕ} [NeZero q] (ct : Ciphertext d q) :
    ctWord d q (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      encodeCiphertext ct :=
  encodeRLWEBatchResidues_polyResidues (fun _ : Fin 1 => ct)

/-- Decoding a single `encodeCiphertext` word recovers its mask and body `polyResidues`. -/
theorem decode_encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) :
    decodeRLWEBatchResidues 1 d (encodeCiphertext ct) =
      ([polyResidues ct.mask.coeffs], [polyResidues ct.body.coeffs]) :=
  decodeRLWEBatchResidues_encodeRLWEBatch (fun _ : Fin 1 => ct)

/-- Canonical public-key / single-ciphertext word validator: accepts `pk` iff it equals
`ctWord d q a b` for its decoded mask residues `a` and raw body residue list `b`, with `b.length
= d` and every body residue strictly below `q` (characterizing `Set.range (@encodeCiphertext d q)`
when `[NeZero q]`). -/
@[expose] def validPKWord (d q : ℕ) (pk : List Bool) : Bool :=
  let a := (decodeRLWEBatchResidues 1 d pk).1.headD []
  let b := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode pk).2
  (ctWord d q a b == pk) && (b.length == d) && (b.all fun r => decide (r < q))

/-- Every canonically encoded ciphertext passes `validPKWord`. -/
@[simp] theorem validPKWord_encodeCiphertext {d q : ℕ} [NeZero q] (ct : Ciphertext d q) :
    validPKWord d q (encodeCiphertext ct) = true := by
  have hb : ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      (encodeCiphertext ct)).2 = polyResidues ct.body.coeffs := by
    change ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode
      (ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct))).2 = _
    rw [ModuleLWE.encodeSample, Decoder.decode_enc]
    exact coeffResidues_eq_polyResidues ct.body
  rw [validPKWord, decode_encodeCiphertext, hb]
  simp only [List.headD_cons, ctWord_eq]
  simp only [beq_self_eq_true, Bool.true_and, polyResidues, List.length_ofFn, List.all_eq_true,
    List.mem_ofFn, decide_eq_true_eq, forall_exists_index, forall_apply_eq_imp_iff]
  intro i
  exact ZMod.val_lt (ct.body.coeffs i)

/-- The empty word is never a valid public-key word. -/
@[simp] theorem validPKWord_nil (d q : ℕ) : validPKWord d q [] = false := by
  simp only [validPKWord, ctWord, encodeRLWEBatchResidues, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  left
  left
  intro h
  have hne : delimit (encList (encList encNat)
      ([(decodeRLWEBatchResidues 1 d []).1.headD []].map (rotMatrixResidues d q)).flatten) ≠ [] :=
    delimit_ne_nil _
  exact hne (List.append_eq_nil_iff.mp h).1

private theorem rotMatrixResidues_polyResidues_decode {d q : ℕ} (a : List ℕ) :
    rotMatrixResidues d q (polyResidues (decodePolyResidues d q a).coeffs) =
      rotMatrixResidues d q a := by
  unfold rotMatrixResidues
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have hi' : i < d := List.mem_range.mp hi
  have hj' : j < d := List.mem_range.mp hj
  have hget : ∀ k < d,
      (polyResidues (decodePolyResidues d q a).coeffs).getD k 0 % q = a.getD k 0 % q :=
    fun k hk => by simp [polyResidues, decodePolyResidues, hk, ZMod.val_natCast]
  split_ifs with hji
  · exact hget (i - j) (by omega)
  · rw [hget (d + i - j) (by omega)]

/-- `validPKWord d q` accepts a word iff it is the canonical `encodeCiphertext` encoding of some
`Ciphertext d q`. -/
theorem validPKWord_eq_true_iff {d q : ℕ} [NeZero q] (pk : List Bool) :
    validPKWord d q pk = true ↔ ∃ ct : Ciphertext d q, encodeCiphertext ct = pk := by
  constructor
  · intro h
    simp only [validPKWord, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨hct, hblen⟩, hblt⟩ := h
    set a := (decodeRLWEBatchResidues 1 d pk).1.headD []
    set b := ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode pk).2
    refine ⟨⟨decodePolyResidues d q a, decodePolyResidues d q b⟩, ?_⟩
    rw [← ctWord_eq, ← hct]
    rw [polyResidues_decodePolyResidues_eq_self hblen fun r hr => Nat.mod_eq_of_lt (hblt r hr)]
    simp only [ctWord, encodeRLWEBatchResidues, List.map_cons, List.map_nil,
      rotMatrixResidues_polyResidues_decode]
  · rintro ⟨ct, rfl⟩
    exact validPKWord_encodeCiphertext ct

/-- Canonical plaintext-polynomial word validator: accepts `msg` iff it is `encList encNat m` for
a length-`d` list `m` of residues strictly below `q`. -/
@[expose] def validMsgWord (d q : ℕ) (msg : List Bool) : Bool :=
  let m := (Decoder.list Decoder.nat).decode msg
  (encList encNat m == msg) && (m.length == d) && (m.all fun r => decide (r < q))

/-- Every length-`d` residue list with entries strictly below `q` encodes to a valid plaintext
word. -/
theorem validMsgWord_encList {d q : ℕ} {m : List ℕ} (hlen : m.length = d)
    (hlt : ∀ r ∈ m, r < q) : validMsgWord d q (encList encNat m) = true := by
  simp only [validMsgWord, Decoder.decode_enc, beq_self_eq_true, Bool.true_and, hlen,
    List.all_eq_true, decide_eq_true_eq]
  exact hlt

/-- Every polynomial's `polyResidues` word passes `validMsgWord`. -/
@[simp] theorem validMsgWord_polyResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    validMsgWord d q (encList encNat (polyResidues p.coeffs)) = true :=
  validMsgWord_encList (by simp [polyResidues]) fun r hr => by
    simp only [polyResidues, List.mem_ofFn] at hr
    rcases hr with ⟨i, rfl⟩
    exact ZMod.val_lt (p.coeffs i)

/-- Every polynomial's `coeffResidues` word passes `validMsgWord`. -/
@[simp] theorem validMsgWord_coeffResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    validMsgWord d q (encList encNat (coeffResidues p)) = true := by
  rw [coeffResidues_eq_polyResidues]
  exact validMsgWord_polyResidues p

/-- `validMsgWord d q` accepts a word iff it is `encList encNat (polyResidues p.coeffs)` for some
polynomial `p : Negacyclic (ZMod q) d`. -/
theorem validMsgWord_eq_true_iff {d q : ℕ} [NeZero q] (msg : List Bool) :
    validMsgWord d q msg = true ↔
      ∃ p : Negacyclic (ZMod q) d, encList encNat (polyResidues p.coeffs) = msg := by
  constructor
  · intro h
    simp only [validMsgWord, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨⟨henc, hlen⟩, hlt⟩ := h
    set m := (Decoder.list Decoder.nat).decode msg
    refine ⟨decodePolyResidues d q m, ?_⟩
    rw [← henc]
    refine congrArg (encList encNat)
      (List.ext_getElem (by simp [polyResidues, hlen]) fun i hi _ => ?_)
    have hi' : i < m.length := by simpa [polyResidues, hlen] using hi
    have hlti : m[i]'hi' < q := hlt _ (List.getElem_mem hi')
    simp [polyResidues, decodePolyResidues, List.getD_eq_getElem?_getD, hi', ZMod.val_natCast,
      Nat.mod_eq_of_lt hlti]
  · rintro ⟨p, rfl⟩
    exact validMsgWord_polyResidues p

/-- The canonical all-zero residue word of length `d` is a valid plaintext word whenever `q > 0`. -/
theorem validMsgWord_replicate_zero {d q : ℕ} [NeZero q] :
    validMsgWord d q (encList encNat (List.replicate d 0)) = true :=
  validMsgWord_encList List.length_replicate fun r hr => by
    rw [List.eq_of_mem_replicate hr]
    exact NeZero.pos q

/-- Decoding `d` zero residues yields the zero polynomial in `Negacyclic (ZMod q) d`. -/
theorem decodePolyResidues_replicate_zero (d q : ℕ) :
    decodePolyResidues d q (List.replicate d 0) = (0 : Negacyclic (ZMod q) d) := by
  ext i
  simp [decodePolyResidues, List.getD_eq_getElem?_getD]

private theorem computableInPolyTime_allLt {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {l : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => (l x).all fun r => decide (r < q x)) enc encBool :=
  ComputableInPolyTime.allWithInput hl (by realize_ppt)

private theorem computableInPolyTime_validPKWord {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {pk : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hpk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun x => validPKWord (d x) (q x) (pk x)) enc encBool := by
  have _ := computableInPolyTime_allLt hq (by realize_ppt : ComputableInPolyTime
    (fun x => ((Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode (pk x)).2)
    enc (encList encNat))
  realize_ppt [validPKWord, ctWord]

private theorem computableInPolyTime_validMsgWord {α : Type} {enc : α ↪ List Bool}
    {d q : α → ℕ} {msg : α → List Bool}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hmsg : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x => validMsgWord (d x) (q x) (msg x)) enc encBool := by
  have hm : ComputableInPolyTime (fun x => (Decoder.list Decoder.nat).decode (msg x))
      enc (encList encNat) :=
    (Decoder.list Decoder.nat).computableInPolyTime.comp hmsg
  have henc : ComputableInPolyTime
      (fun x => encList encNat ((Decoder.list Decoder.nat).decode (msg x))) enc encBits :=
    hm.encoding_comp
  have _ := computableInPolyTime_allLt hq hm
  realize_ppt [validMsgWord]

/-! ### Word-level scheme -/

/-- Parameter and sampler schedules of a Ring-LWE public-key encryption family. The samplers return
residue lists, read as polynomials by `decodePolyResidues`. -/
structure Family where
  /-- Ring degree `d κ`. -/
  d : ℕ → ℕ
  /-- Ciphertext modulus `q κ`. -/
  q : ℕ → ℕ
  /-- Noise scale `η κ`: `1` for BFV and CKKS, the plaintext modulus for BGV. -/
  η : ℕ → ℕ
  /-- The ciphertext modulus is positive. -/
  [neZero_q : ∀ κ, NeZero (q κ)]
  /-- Secret-key sampler. -/
  sampleS : ℕ → ProbComp (List ℕ)
  /-- Public-key error sampler. -/
  sampleEPk : ℕ → ProbComp (List ℕ)
  /-- Ephemeral-secret sampler. -/
  sampleU : ℕ → ProbComp (List ℕ)
  /-- Mask-error sampler. -/
  sampleE0 : ℕ → ProbComp (List ℕ)
  /-- Body-error sampler. -/
  sampleE1 : ℕ → ProbComp (List ℕ)

attribute [instance] Family.neZero_q

namespace Family

variable (F : Family)

/-- Challenge-pair admissibility predicate for `Family`: both challenge plaintext words must be
canonical length-`F.d κ` residue lists modulo `F.q κ` (`validMsgWord (F.d κ) (F.q κ)`). -/
@[expose] def validMessages (κ : ℕ) (_pk msg₀ msg₁ : List Bool) : Bool :=
  validMsgWord (F.d κ) (F.q κ) msg₀ && validMsgWord (F.d κ) (F.q κ) msg₁

/-- `Family.validMessages` is computable in uniform polynomial time when `F.d` (unary) and `F.q`
(binary) are polynomial-time. -/
theorem computableInPolyTime_validMessages {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) :
    ComputableInPolyTime
      (fun ⟨κ, pk, m₀, m₁⟩ => F.validMessages κ pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool := by
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_validMsgWord α enc
  realize_ppt [validMessages]

/-- Sample a public-key word conditional on secret residues `s`: draws an approximately uniform
mask `a` from `κ + d + |q|` fair bits per coefficient and returns
`encodeCiphertext (keyGenDet η s a e)`. -/
noncomputable def samplePKWord (κ : ℕ) (s : List ℕ) : ProbComp (List Bool) := do
  let aL ← OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ))
  let e ← F.sampleEPk κ
  let a := padResidues (F.d κ) (F.q κ) aL
  return ctWord (F.d κ) (F.q κ) a (mulAddRes (F.d κ) (F.q κ) (F.η κ) a s e)

/-- Key generation: samples secret residues `s`, draws `pk ← F.samplePKWord κ s`, and returns
`(pk, encList encNat s)`. -/
noncomputable def keyGen (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let pk ← F.samplePKWord κ s
  return (pk, encList encNat s)

/-- Encryption of the canonical plaintext-polynomial residue word `msg` under the canonical
public-key word `pk`: validates `validPKWord (F.d κ) (F.q κ) pk` and
`validMsgWord (F.d κ) (F.q κ) msg`, failing closed to `pure []` on malformed or non-canonical
inputs, and otherwise returns `encodeCiphertext (encryptDet η pk u e₀ e₁ m)`. -/
noncomputable def encrypt (κ : ℕ) (pk msg : List Bool) : ProbComp (List Bool) :=
  if validPKWord (F.d κ) (F.q κ) pk && validMsgWord (F.d κ) (F.q κ) msg then do
    let u ← F.sampleU κ
    let e₀ ← F.sampleE0 κ
    let e₁ ← F.sampleE1 κ
    let key := decodeRLWEBatchResidues 1 (F.d κ) pk
    return ctWord (F.d κ) (F.q κ) (mulAddRes (F.d κ) (F.q κ) (F.η κ) (key.1.headD []) u e₀)
      (addResidues (F.q κ) (mulAddRes (F.d κ) (F.q κ) (F.η κ) (key.2.headD []) u e₁)
        (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg)))
  else
    pure []

/-- `Family.encrypt` fails closed to `pure []` on any non-canonical public-key word. -/
theorem encrypt_of_invalid_pk (κ : ℕ) (pk msg : List Bool)
    (hpk : validPKWord (F.d κ) (F.q κ) pk = false) :
    F.encrypt κ pk msg = pure [] := by
  simp [encrypt, hpk]

/-- `Family.encrypt` fails closed to `pure []` on any non-canonical plaintext word. -/
theorem encrypt_of_invalid_msg (κ : ℕ) (pk msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = false) :
    F.encrypt κ pk msg = pure [] := by
  simp [encrypt, hmsg]

/-- `samplePKWord` is uniform strict PPT on `(1^κ, s)` when the degree (in unary), modulus and noise
scale (in binary) are polynomial-time and `sampleEPk` is uniform strict PPT. -/
theorem isPPTOn_samplePKWord {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits (fun p => F.samplePKWord p.1 p.2) := by
  have : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [samplePKWord, ctWord, mulAddRes]

/-- Key generation is uniform strict PPT when the degree (in unary), the modulus and the noise scale
(in binary) are polynomial-time and the key samplers are uniform strict PPT. -/
theorem isPPTOn_keyGen {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) F.keyGen := by
  have := isPPTOn_samplePKWord hd hq hη hEPk
  realize_ppt [keyGen]

/-- Encryption is uniform strict PPT on `(1^κ, pk, msg)` when the degree (in unary), the modulus
and the noise scale (in binary) are polynomial-time and the encryption samplers are uniform strict
PPT. -/
theorem isPPTOn_encrypt {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, msg⟩ => F.encrypt κ pk msg) := by
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_validPKWord α enc
  have _ := fun {α : Type} {enc : α ↪ List Bool} => @computableInPolyTime_validMsgWord α enc
  realize_ppt [encrypt, ctWord, mulAddRes]

/-- `samplePKWord κ s` returns the word of `keyGenDet` applied to the sampled mask and error with
`decodePolyResidues (F.d κ) (F.q κ) s`. -/
theorem eval_samplePKWord (κ : ℕ) (s : List ℕ) :
    ProbComp.eval (F.samplePKWord κ s) = do
      let aL ← ProbComp.eval (OracleComp.replicate (F.d κ)
        (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))
      let e ← ProbComp.eval (F.sampleEPk κ)
      return encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)) := by
  unfold samplePKWord
  simp only [pmf_norm]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun e => ?_))
  rw [padResidues_eq_polyResidues, mulAddRes_eq, ← ctWord_eq]
  rfl

/-- Key generation returns the word of `keyGenDet` applied to the sampled polynomials, together
with the word of the secret residues `s`. -/
theorem eval_keyGen (κ : ℕ) :
    ProbComp.eval (F.keyGen κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate (F.d κ)
        (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))
      let s ← ProbComp.eval (F.sampleS κ)
      let e ← ProbComp.eval (F.sampleEPk κ)
      return (encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)),
        encList encNat s) := by
  simp only [keyGen, rhl_inline, eval_samplePKWord]
  rhl_swap left aL to_front

/-- Encryption under a canonical public key and valid plaintext word is `encryptDet` applied to
the sampled polynomials. -/
theorem eval_encrypt (κ : ℕ) (pk : Ciphertext (F.d κ) (F.q κ)) (msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    ProbComp.eval (F.encrypt κ (encodeCiphertext pk) msg) = do
      let u ← ProbComp.eval (F.sampleU κ)
      let e₀ ← ProbComp.eval (F.sampleE0 κ)
      let e₁ ← ProbComp.eval (F.sampleE1 κ)
      return encodeCiphertext (encryptDet (F.η κ) pk (decodePolyResidues (F.d κ) (F.q κ) u)
        (decodePolyResidues (F.d κ) (F.q κ) e₀) (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))) := by
  unfold encrypt
  simp only [validPKWord_encodeCiphertext, hmsg, Bool.and_self, ↓reduceIte, pmf_norm,
    decode_encodeCiphertext, List.headD_cons, mulAddRes_eq, padResidues_eq_polyResidues,
    addResidues_polyResidues]
  refine congrArg _ (funext fun u => congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => ?_)))
  rw [← ctWord_eq]
  rfl

/-! ### Security -/

/-- Rank-one coefficient law of a residue-list sampler. -/
@[expose] noncomputable def rankOneLaw (F : Family) (sampler : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    PMF (Fin 1 → Fin (F.d κ) → ZMod (F.q κ)) :=
  (ProbComp.eval (sampler κ)).map fun l _ => (decodePolyResidues (F.d κ) (F.q κ) l).coeffs

/-- Law of the key secret `s` as a rank-one Module-LWE secret. -/
@[expose] noncomputable def secretLaw (F : Family) := F.rankOneLaw F.sampleS

/-- Law of the key error `e_pk` as a one-sample Module-LWE error. -/
@[expose] noncomputable def pkErrorLaw (F : Family) := F.rankOneLaw F.sampleEPk

/-- Law of the ephemeral secret `u` as a rank-one Module-LWE secret. -/
@[expose] noncomputable def ephemLaw (F : Family) := F.rankOneLaw F.sampleU

/-- Law of the independent encryption errors `(e₀, e₁)` as a two-sample Module-LWE error. -/
@[expose] noncomputable def encErrorLaw (F : Family) (κ : ℕ) :
    PMF (Fin 2 → Fin (F.d κ) → ZMod (F.q κ)) := do
  let e₀ ← ProbComp.eval (F.sampleE0 κ)
  let e₁ ← ProbComp.eval (F.sampleE1 κ)
  return ![(decodePolyResidues (F.d κ) (F.q κ) e₀).coeffs,
    (decodePolyResidues (F.d κ) (F.q κ) e₁).coeffs]

end Family

/-- Split a two-sample word `((a₀, y₀), (a₁, y₁))` into the framed pair of one-sample words
`((a₀, a₁), (y₀, y₁))`. -/
private def reframeTwoWord (d q : ℕ) (w : List Bool) : List Bool :=
  let key := decodeRLWEBatchResidues 2 d w
  encProd encBits encBits
    (ctWord d q (key.1.getD 0 []) (key.1.getD 1 []),
      ctWord d q (key.2.getD 0 []) (key.2.getD 1 []))

private theorem encodeSample_one {d q : ℕ}
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    ModuleLWE.encodeSample p = encodeCiphertext (pairToCtEquiv d q p) := by
  rw [encodeCiphertext, Equiv.symm_apply_apply]

private theorem reframeTwoWord_encodeSample {d q : ℕ} [NeZero q]
    (p : Matrix (Fin 2) (Fin 1) (Fin d → ZMod q) × (Fin 2 → Fin d → ZMod q)) :
    reframeTwoWord d q (ModuleLWE.encodeSample p) = encProd encBits encBits
      (encodeCiphertext ⟨ofCoeffs (p.1 0 0), ofCoeffs (p.1 1 0)⟩,
        encodeCiphertext ⟨ofCoeffs (p.2 0), ofCoeffs (p.2 1)⟩) := by
  have hw : ModuleLWE.encodeSample p = encodeRLWEBatch (rlweBatchEquivModuleLWE p) := by
    rw [encodeRLWEBatch, Equiv.symm_apply_apply]
  simp only [reframeTwoWord, hw, decodeRLWEBatchResidues_encodeRLWEBatch, List.ofFn_succ,
    List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ]
  rw [← ctWord_eq, ← ctWord_eq]
  rfl

/-- The rank-one one-sample uniform ensemble is the law of `encodeCiphertext` of a uniform pair. -/
theorem uniformEnsemble_one (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ =
      (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ) × Negacyclic (ZMod (q κ)) (d κ))).map
        fun p => encodeCiphertext ⟨p.1, p.2⟩ := by
  unfold ModuleLWE.uniformEnsemble
  relabel_uniform ((pairToCtEquiv (d κ) (q κ)).trans (ctEquivProd _ _))
  exact encodeSample_one _

namespace Family

variable (F : Family)

/-- Ideal public-key word law conditional on secret residues `s`, with an exactly uniform mask. -/
@[expose] noncomputable def idealPKWord (κ : ℕ) (s : List ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod (F.q κ)) (F.d κ))).bind fun a =>
    (ProbComp.eval (F.sampleEPk κ)).map fun e =>
      encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s) a
        (decodePolyResidues (F.d κ) (F.q κ) e))

/-- `samplePKWord κ s` is within statistical distance `1 / 2 ^ κ` of `idealPKWord κ s`. -/
theorem closeTo_samplePKWord (κ : ℕ) (s : List ℕ) :
    CloseTo (ProbComp.eval (F.samplePKWord κ s)) (F.idealPKWord κ s) (1 / 2 ^ κ) := by
  rw [eval_samplePKWord, idealPKWord]
  convert (ProbComp.closeTo_replicate_sampleModNat_add_size (F.d κ) κ (F.q κ)).symm.bind_left
    (fun aL => (ProbComp.eval (F.sampleEPk κ)).map fun e =>
      encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)))
    using 1
  · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  · simp only [PMF.bind_map, Function.comp_def]
    symm
    relabel_uniform Negacyclic.coeffsEquiv.symm
    rename_i v
    change ((ProbComp.eval (F.sampleEPk κ)).map fun e => encodeCiphertext (keyGenDet (F.η κ)
      (decodePolyResidues (F.d κ) (F.q κ) s) (decodePolyResidues (F.d κ) (F.q κ) (polyResidues v))
      (decodePolyResidues (F.d κ) (F.q κ) e))) = _
    rw [decodePolyResidues_polyResidues]
    rfl

/-- The key law with an exactly uniform mask: the ideal counterpart of `keyGen`. -/
private noncomputable def idealPk (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleS κ)).bind (F.idealPKWord κ)

/-- With `η` invertible, the ideal key law is the scaled rank-one Module-LWE sample law. -/
private theorem idealPk_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.idealPk κ = (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw
      F.pkErrorLaw κ).map (scaleShiftWord (F.q κ) (F.η κ) []) := by
  let u := ZMod.unitOfCoprime (F.η κ) hcop
  rw [idealPk, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, secretLaw, pkErrorLaw, rankOneLaw,
    rankOneLaw]
  unfold idealPKWord
  simp only [PMF.map, rhl_inline, scaleShiftWord_nil_encodeSample]
  rhl_swap left a to_front
  symm
  rhl_swap left A to_front
  relabel_uniform ((matPolyEquiv (F.d κ) (F.q κ)).trans (MulAction.toPerm u))
  refine congrArg _ (funext fun s => congrArg _ (funext fun e => congrArg PMF.pure ?_))
  rw [encodeSample_one]
  refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_)
  · simp only [pairToCtEquiv_apply, Matrix.smul_apply, Pi.smul_apply, Equiv.trans_apply,
      MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
    rfl
  · simp only [pairToCtEquiv_apply, Pi.smul_apply, keyGenDet, Equiv.trans_apply,
      MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
    change (F.η κ : ZMod (F.q κ)) • ofCoeffs (ModuleLWE.sample _ _ _ 0) = _
    rw [ofCoeffs_sample_one, smul_add, ← smul_mul_assoc]
    rfl

/-- **Hop one**: under rank-one one-sample `DecisionModuleLWEWith`, honest public keys are
indistinguishable from uniform one-sample words. -/
theorem pk_indistinguishable {F : Family} (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat) (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw) :
    ComputationallyIndistinguishable (fun κ => (ProbComp.eval (F.keyGen κ)).map Prod.fst)
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q) := by
  have hstat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (F.keyGen κ)).map Prod.fst) F.idealPk :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      change CloseTo ((ProbComp.eval (F.keyGen κ)).map Prod.fst) _ _
      unfold keyGen idealPk
      simp only [pmf_norm, PMF.map_bind, PMF.pure_map]
      exact (CloseTo.bind_right (ε := 1 / 2 ^ κ) _ fun s _ =>
        F.closeTo_samplePKWord κ s).mono (by simp)⟩
  have hmap := hpk.encoded.map (f := fun κ => scaleShiftWord (F.q κ) (F.η κ) [])
    (computableInPolyTime_scaleShiftWord hq hη (ComputableInPolyTime.const []))
  refine hstat.computationallyIndistinguishable.trans ?_
  convert hmap using 1
  · exact funext fun κ => F.idealPk_eq κ (hcop κ)
  · exact funext fun κ =>
      (uniformEnsemble_map_scaleShiftWord_nil (fun _ => 1) (fun _ => 1) F.d F.q F.η κ
        (hcop κ)).symm

end Family

/-- Two polynomials as a two-row vector of coefficient vectors. -/
private def vecTwoEquiv (d q : ℕ) :
    (Fin 2 → Fin d → ZMod q) ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
  (piFinTwoEquiv fun _ => Fin d → ZMod q).trans
    (Negacyclic.coeffsEquiv.symm.prodCongr Negacyclic.coeffsEquiv.symm)

/-- Two polynomials as a `2 × 1` module matrix. -/
private def matTwoEquiv (d q : ℕ) :
    Matrix (Fin 2) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
  Matrix.of.symm.trans
    ((Equiv.arrowCongr (Equiv.refl (Fin 2)) (Equiv.funUnique (Fin 1) _)).trans (vecTwoEquiv d q))

namespace Family

variable (F : Family)

/-- A uniform public key paired with an encryption of zero under it. -/
private noncomputable def realCt (κ : ℕ) : PMF (List Bool) :=
  (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
    (ProbComp.eval (F.encrypt κ pk (encList encNat (List.replicate (F.d κ) 0)))).map fun ct =>
      encProd encBits encBits (pk, ct)

/-- A uniform public key paired with an independent uniform ciphertext word. -/
private noncomputable def idealCt (κ : ℕ) : PMF (List Bool) :=
  (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun ct =>
      encProd encBits encBits (pk, ct)

/-- With `η` invertible, a uniform key with an encryption of zero is the scaled two-sample
Module-LWE law with secret `u` and errors `(e₀, e₁)`, reframed as `(pk, ct)`. -/
private theorem realCt_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.realCt κ = (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw
      F.encErrorLaw κ).map fun w =>
        reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w) := by
  let u := ZMod.unitOfCoprime (F.η κ) hcop
  rw [realCt, uniformEnsemble_one, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, ephemLaw,
    encErrorLaw, rankOneLaw]
  simp only [PMF.map, rhl_inline, F.eval_encrypt _ _ _ validMsgWord_replicate_zero,
    Decoder.decode_enc, decodePolyResidues_replicate_zero, scaleShiftWord_nil_encodeSample]
  symm
  rhl_swap left A to_front
  relabel_uniform ((matTwoEquiv (F.d κ) (F.q κ)).trans
    ((MulAction.toPerm u).prodCongr (MulAction.toPerm u)))
  refine congrArg _ (funext fun u' =>
    congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => congrArg PMF.pure ?_)))
  rw [reframeTwoWord_encodeSample]
  refine congrArg (encProd encBits encBits) (Prod.ext ?_ ?_)
  · refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_) <;>
      · simp only [Matrix.smul_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
          MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
        rfl
  · refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_) <;>
      · simp only [Pi.smul_apply, encryptDet, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
          MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime, add_zero]
        change (F.η κ : ZMod (F.q κ)) • ofCoeffs (ModuleLWE.sample _ _ _ _) = _
        rw [ofCoeffs_sample, smul_add, smul_mul_assoc]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl

/-- With `η` invertible, an independent uniform key and ciphertext are the scaled uniform
two-sample law, reframed as `(pk, ct)`. -/
private theorem idealCt_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.idealCt κ = (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 1) F.d F.q κ).map fun w =>
      reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w) := by
  change F.idealCt κ = (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 1) F.d F.q κ).map
    (reframeTwoWord (F.d κ) (F.q κ) ∘ scaleShiftWord (F.q κ) (F.η κ) [])
  rw [← PMF.map_comp, uniformEnsemble_map_scaleShiftWord_nil (fun _ => 2) (fun _ => 1) F.d F.q F.η
    κ hcop, idealCt, uniformEnsemble_one, ModuleLWE.uniformEnsemble, PMF.map_comp]
  let P := Negacyclic (ZMod (F.q κ)) (F.d κ) × Negacyclic (ZMod (F.q κ)) (F.d κ)
  have hL : (PMF.uniformOfFintype P).bind (fun p =>
      (PMF.uniformOfFintype P).map fun q' =>
        encProd encBits encBits (encodeCiphertext ⟨p.1, p.2⟩, encodeCiphertext ⟨q'.1, q'.2⟩)) =
      (PMF.uniformOfFintype (P × P)).map fun r =>
        encProd encBits encBits
          (encodeCiphertext ⟨r.1.1, r.1.2⟩, encodeCiphertext ⟨r.2.1, r.2.2⟩) := by
    rw [show PMF.uniformOfFintype (P × P) =
        (PMF.uniformOfFintype P).bind (fun a => (PMF.uniformOfFintype P).map fun b => (a, b)) from
      (Cslib.Probability.PMF.uniformOfFintype_prod P P).symm]
    simp only [pmf_norm]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
  rw [hL]
  symm
  relabel_uniform ((matTwoEquiv (F.d κ) (F.q κ)).prodCongr (vecTwoEquiv (F.d κ) (F.q κ)))
  exact reframeTwoWord_encodeSample _

end Family

/-! #### Hop two: the challenge ciphertext -/

/-- The public key and ciphertext words of a framed pair word. -/
private def splitWord (w : List Bool) : List Bool × List Bool :=
  (Decoder.pair Decoder.bits Decoder.bits).decode w

/-- The adversary run on a framed `(pk, ct)` word: it sees only `pk`. -/
private def hybridAdversary (adversary : Encryption.AdversaryOf (List Bool)) :
    Encryption.AdversaryOf (List Bool) where
  choose κ w := adversary.choose κ (splitWord w).1
  guess := adversary.guess

/-- Encryption that adds the message to the ciphertext word stored in a framed `(pk, ct)` word
via `Cslib.Crypto.RLWE.shiftWord`. -/
private noncomputable def hybridEncrypt (F : Family) (κ : ℕ) (w msg : List Bool) :
    ProbComp (List Bool) :=
  pure (shiftWord (F.q κ) (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))
    (splitWord w).2)

private theorem splitWord_encProd (pk ct : List Bool) :
    splitWord (encProd encBits encBits (pk, ct)) = (pk, ct) :=
  Decoder.decode_enc _ _

namespace Family

variable (F : Family)

private theorem encrypt_map_shiftWord (κ : ℕ) (pk : Ciphertext (F.d κ) (F.q κ)) (msg : List Bool)
    (hmsg : validMsgWord (F.d κ) (F.q κ) msg = true) :
    (ProbComp.eval (F.encrypt κ (encodeCiphertext pk)
        (encList encNat (List.replicate (F.d κ) 0)))).map
      (shiftWord (F.q κ) (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))) =
        ProbComp.eval (F.encrypt κ (encodeCiphertext pk) msg) := by
  rw [F.eval_encrypt κ pk _ validMsgWord_replicate_zero, F.eval_encrypt κ pk msg hmsg]
  simp only [Decoder.decode_enc, decodePolyResidues_replicate_zero, padResidues_eq_coeffResidues,
    encodeCiphertext, pmf_norm, shiftWord_encodeSample, shiftSample, Equiv.apply_symm_apply,
    shiftCt, encryptDet, add_zero]

/-- The hybrid experiment on a uniform key with an encryption of zero is the experiment on a
uniform key. -/
private theorem publicKeyGame_realCt (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool)
    (κ : ℕ) :
    Encryption.publicKeyGameOn F.validMessages (F.realCt κ) (hybridEncrypt F)
        (hybridAdversary adversary) bit κ =
      Encryption.publicKeyGameOn F.validMessages
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary bit κ := by
  simp only [Encryption.publicKeyGameOn, realCt, uniformEnsemble_one, rhl_inline, hybridAdversary,
    hybridEncrypt, splitWord_encProd]
  refine congrArg _ (funext fun p => ?_)
  rhl_swap left choice to_front
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : F.validMessages κ (encodeCiphertext ⟨p.1, p.2⟩) choice.msg₀ choice.msg₁ = true
  · have hmsg : validMsgWord (F.d κ) (F.q κ) (if bit then choice.msg₁ else choice.msg₀) = true := by
      simp only [validMessages, Bool.and_eq_true] at hv
      cases bit <;> simp [hv]
    simp only [validMessages] at hv ⊢
    simp only [hv, ↓reduceIte]
    rw [← F.encrypt_map_shiftWord κ ⟨p.1, p.2⟩ (if bit then choice.msg₁ else choice.msg₀) hmsg,
      PMF.bind_map]
    rfl
  · simp only [validMessages] at hv ⊢
    simp [hv, PMF.bind_const]

/-- The hybrid experiment on a uniform key with an independent uniform ciphertext does not depend
on the challenge bit. -/
private theorem publicKeyGame_idealCt (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool)
    (κ : ℕ) :
    Encryption.publicKeyGameOn F.validMessages (F.idealCt κ) (hybridEncrypt F)
        (hybridAdversary adversary) bit κ =
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
        (ProbComp.eval (adversary.choose κ pk)).bind fun choice =>
          if F.validMessages κ pk choice.msg₀ choice.msg₁ then
            (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun ct =>
              ProbComp.eval (adversary.guess κ choice.state ct)
          else
            pure false := by
  simp only [Encryption.publicKeyGameOn, idealCt, pmf_norm, Function.comp_def, hybridAdversary,
    hybridEncrypt, splitWord_encProd, padResidues_eq_coeffResidues]
  refine congrArg _ (funext fun pk => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : F.validMessages κ pk choice.msg₀ choice.msg₁ = true
  · simp only [validMessages] at hv ⊢
    simp only [hv, ↓reduceIte]
    conv_rhs =>
      rw [← uniformEnsemble_map_shiftWord F.d F.q κ (decodePolyResidues (F.d κ) (F.q κ)
        ((Decoder.list Decoder.nat).decode (if bit then choice.msg₁ else choice.msg₀)))]
    rw [PMF.bind_map]
    rfl
  · simp only [validMessages] at hv ⊢
    simp [hv, PMF.bind_const]

/-- **Hop two**: under rank-one two-sample `DecisionModuleLWEWith`, a uniform key with an
encryption of zero is indistinguishable from a uniform key with a uniform ciphertext. -/
private theorem ct_indistinguishable {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    ComputationallyIndistinguishable F.realCt F.idealCt := by
  have hsc := computableInPolyTime_scaleShiftWord hq hη (ComputableInPolyTime.const [])
  have hrf : ComputableInPolyTime (fun p : ℕ × List Bool => reframeTwoWord (F.d p.1) (F.q p.1) p.2)
      (encProd encUnary encBits) encBits := by realize_ppt [reframeTwoWord, ctWord]
  have hcomp : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        reframeTwoWord (F.d p.1) (F.q p.1) (scaleShiftWord (F.q p.1) (F.η p.1) [] p.2))
      (encProd encUnary encBits) encBits :=
    (hrf.comp ((ComputableInPolyTime.fst encUnary encBits).prod hsc)).of_enc_eq fun _ => rfl
  have hmap := henc.encoded.map
    (f := fun κ w => reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w)) hcomp
  convert hmap using 1
  · exact funext fun κ => F.realCt_eq κ (hcop κ)
  · exact funext fun κ => F.idealCt_eq κ (hcop κ)

/-! #### Chosen-message security -/

/-- **Uniform-public-key chosen-message security (hop two)**: under rank-one two-sample
`DecisionModuleLWEWith` with `η` invertible modulo `q`, every uniform strict PPT adversary has
negligible advantage in `Encryption.publicKeyGameOn F.validMessages` when given a uniform
one-sample public key. -/
theorem uniformPK_advantage_negligible {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw)
    (adversary : Encryption.AdversaryOf (List Bool))
    (hadversary : adversary.IsPPT encBits) :
    Negligible fun κ => Game.advantage
      (Encryption.publicKeyGameOn F.validMessages
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary false κ)
      (Encryption.publicKeyGameOn F.validMessages
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary true κ) := by
  have hencrypt' : IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, w, msg⟩ => (hybridEncrypt F) κ w msg) := by
    realize_ppt [hybridEncrypt, splitWord]
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, (splitWord p.2).1))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt [splitWord]
  have hadversary' : (hybridAdversary adversary).IsPPT encBits :=
    { choose := hadversary.choose.on.preprocess hprep
      guess := hadversary.guess }
  have h₂ := ct_indistinguishable hd hq hη hcop henc _
    (Encryption.isPPT_keyDistinguisherOn (F.computableInPolyTime_validMessages hd hq)
      hencrypt' hadversary')
  have hle : ∀ κ, Game.advantage
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary false κ)
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary true κ) ≤
      2 * Game.advantage
        (distinguishingGame (F.realCt κ)
          (Encryption.keyDistinguisherOn F.validMessages (hybridEncrypt F)
            (hybridAdversary adversary) κ))
        (distinguishingGame (F.idealCt κ)
          (Encryption.keyDistinguisherOn F.validMessages (hybridEncrypt F)
            (hybridAdversary adversary) κ)) :=
    fun κ => by
    rw [← F.publicKeyGame_realCt adversary false κ, ← F.publicKeyGame_realCt adversary true κ]
    refine (Encryption.advantage_publicKeyGameOn_le F.validMessages _ (F.idealCt κ) _ _ κ).trans ?_
    rw [F.publicKeyGame_idealCt adversary false κ, F.publicKeyGame_idealCt adversary true κ,
      Game.advantage_self, add_zero]
  negligible using hle

/-- **Chosen-message security of Ring-LWE public-key encryption**: the word-level scheme is
`Encryption.INDCPAOn F.validMessages` against uniform strict PPT adversaries, assuming
polynomial-time parameters, uniform strict PPT encryption samplers, `η` invertible modulo `q`, and
the two standard decision Module-LWE instances: rank one with one sample for the key `(s, e_pk)`
and rank one with two samples for the encryption randomness `(u, (e₀, e₁))`. The proof replaces the
key by a uniform one-sample word, then delegates to `Family.uniformPK_advantage_negligible`. -/
theorem indCPAOn_of_decisionModuleLWEWith {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits F.keyGen F.encrypt := by
  intro adversary hadversary
  have h₁ := pk_indistinguishable hq hη hcop hpk _
    (Encryption.isPPT_keyDistinguisherOn (F.computableInPolyTime_validMessages hd hq)
      (isPPTOn_encrypt hd hq hη hU hE0 hE1) hadversary)
  have h₂ := uniformPK_advantage_negligible hd hq hη hcop henc adversary hadversary
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.gameOn F.validMessages F.keyGen F.encrypt adversary false κ))
        (ProbComp.eval (Encryption.gameOn F.validMessages F.keyGen F.encrypt adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (F.keyGen κ)).map Prod.fst)
          (Encryption.keyDistinguisherOn F.validMessages F.encrypt adversary κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          (Encryption.keyDistinguisherOn F.validMessages F.encrypt adversary κ)) +
      Game.advantage
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary false κ)
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary true κ) :=
    fun κ => by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn]
    exact Encryption.advantage_publicKeyGameOn_le F.validMessages _ _ F.encrypt adversary κ
  negligible using hle

end Family

/-! ### Auxiliary-Key Encryption and `IND-CPA` Lift -/

private theorem dropDelimited_eq_nil_of_not_canonical :
    ∀ w : List Bool, encProd encBits encBits (undelimit w, dropDelimited w) ≠ w →
      dropDelimited w = []
  | [], _ => rfl
  | [true], _ => rfl
  | false :: v, h => absurd rfl h
  | true :: b :: v, h => by
    apply dropDelimited_eq_nil_of_not_canonical v
    intro hv
    apply h
    simpa [encProd, delimit] using hv

/-- Encrypt `msg` under a framed extended public key `epk = encProd encBits encBits (aux, pk)` by
extracting `pk` and running `F.encrypt`. Any non-canonically framed `epk` yields `dropDelimited epk
= []`, which `validPKWord` rejects with `pure []`. -/
@[expose] noncomputable def encryptWithAuxKey (F : Family) (κ : ℕ) (epk msg : List Bool) :
    ProbComp (List Bool) :=
  F.encrypt κ ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2 msg

/-- Encrypting under a framed extended public key `encProd encBits encBits (aux, pk)` runs
`F.encrypt κ pk msg` directly. -/
theorem encryptWithAuxKey_encProd (F : Family) (κ : ℕ) (aux pk msg : List Bool) :
    encryptWithAuxKey F κ (encProd encBits encBits (aux, pk)) msg = F.encrypt κ pk msg := by
  simp only [encryptWithAuxKey, Decoder.decode_enc]

/-- `encryptWithAuxKey` rejects every non-canonically framed extended public key word with
`pure []`. -/
theorem encryptWithAuxKey_of_not_canonical_epk (F : Family) (κ : ℕ) (epk msg : List Bool)
    (h : encProd encBits encBits ((Decoder.pair Decoder.bits Decoder.bits).decode epk) ≠ epk) :
    encryptWithAuxKey F κ epk msg = pure [] := by
  have hdec : (Decoder.pair Decoder.bits Decoder.bits).decode epk =
      (undelimit epk, dropDelimited epk) := rfl
  have hnil : dropDelimited epk = [] :=
    dropDelimited_eq_nil_of_not_canonical epk (hdec ▸ h)
  rw [encryptWithAuxKey, hdec, hnil, F.encrypt_of_invalid_pk _ _ _ (validPKWord_nil _ _)]

/-- `encryptWithAuxKey` is uniform strict PPT whenever `F.encrypt` is. -/
theorem isPPTOn_encryptWithAuxKey {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, epk, msg⟩ => encryptWithAuxKey F κ epk msg) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).2, p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
    realize_ppt
  exact ((Family.isPPTOn_encrypt hd hq hη hU hE0 hE1).preprocess hprep).congr
    fun ⟨_, _, _⟩ => rfl

/-- Step deriving `Encryption.INDCPAOn F.validMessages` with auxiliary public data assuming
key-generator indistinguishability: if the extended public key `(aux, pk)` of `extKeyGen` is
computationally indistinguishable from an independent uniform strict PPT auxiliary sampler
`sampleAux` paired with a uniform one-sample public key, then `(extKeyGen, encryptWithAuxKey F)`
satisfies `Encryption.INDCPAOn F.validMessages` under rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem indCPAOn_withAuxKey_of_keyIndistinguishable {F : Family}
    (extKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (sampleAux : ℕ → ProbComp (List Bool))
    (hsample_ppt : IsPPTOn encUnary encBits sampleAux)
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (extKeyGen κ)).map Prod.fst)
      (fun κ => (ProbComp.eval (sampleAux κ)).bind fun aux =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (aux, pk)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOn F.validMessages encBits extKeyGen (encryptWithAuxKey F) := by
  let samplePair (κ : ℕ) : PMF (List Bool) :=
    (ProbComp.eval (sampleAux κ)).bind fun aux =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
        encProd encBits encBits (aux, pk)
  intro adversary hadversary
  let folded : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => do
        let aux ← sampleAux κ
        adversary.choose κ (encProd encBits encBits (aux, pk))
      guess := adversary.guess }
  have hfolded : folded.IsPPT encBits :=
    ⟨by
        have hsub := hadversary.choose.on
        realize_ppt [folded],
      hadversary.guess⟩
  have hgame (bit : Bool) (κ : ℕ) :
      Encryption.publicKeyGameOn F.validMessages (samplePair κ) (encryptWithAuxKey F) adversary
          bit κ =
        Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded bit κ := by
    simp only [Encryption.publicKeyGameOn, samplePair, folded, encryptWithAuxKey,
      Family.validMessages, rhl_inline, Decoder.decode_enc]
    rhl_swap right aux to_front
    rfl
  have h₁ := hkey_ind _ (Encryption.isPPT_keyDistinguisherOn
    (F.computableInPolyTime_validMessages hd hq)
    (isPPTOn_encryptWithAuxKey hd hq hη hU hE0 hE1) hadversary)
  have h₂ := F.uniformPK_advantage_negligible hd hq hη hcop henc folded hfolded
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.gameOn F.validMessages extKeyGen (encryptWithAuxKey F)
          adversary false κ))
        (ProbComp.eval (Encryption.gameOn F.validMessages extKeyGen (encryptWithAuxKey F)
          adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (extKeyGen κ)).map Prod.fst)
          (Encryption.keyDistinguisherOn F.validMessages (encryptWithAuxKey F) adversary κ))
        (distinguishingGame (samplePair κ)
          (Encryption.keyDistinguisherOn F.validMessages (encryptWithAuxKey F) adversary κ)) +
      Game.advantage
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded false κ)
        (Encryption.publicKeyGameOn F.validMessages
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded true κ) := fun κ => by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn, Encryption.eval_gameOn_eq_publicKeyGameOn,
      ← hgame false κ, ← hgame true κ]
    exact Encryption.advantage_publicKeyGameOn_le F.validMessages _ _ _ _ κ
  negligible using hle

/-! ### Witnesses -/

-- At `d = 2`, `q = 97`, `t = 3` with ternary secret and errors, the noise budgets of both
-- decryption theorems hold.
private example (s e_pk u e₀ e₁ : Negacyclic ℤ 2) (a : Negacyclic (ZMod 97) 2)
    (m : Negacyclic (ZMod 3) 2) (hs : ∀ i, |s.coeffs i| ≤ 1) (he : ∀ i, |e_pk.coeffs i| ≤ 1)
    (hu : ∀ i, |u.coeffs i| ≤ 1) (he₀ : ∀ i, |e₀.coeffs i| ≤ 1) (he₁ : ∀ i, |e₁.coeffs i| ≤ 1) :
    BFV.decrypt 3 (castPoly s)
        (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift m))) = m ∧
      BGV.decrypt 3 (castPoly s)
        (encryptDet 3 (keyGenDet 3 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly (centerLiftPoly m))) = m :=
  ⟨bfv_decrypt_encryptDet s e_pk u e₀ e₁ a m hs he hu he₀ he₁ (by norm_num [pkNoiseBound]),
    bgv_decrypt_encryptDet s e_pk u e₀ e₁ a m hs he hu he₀ he₁ (by norm_num [pkNoiseBound])⟩

-- Growing power-of-two cyclotomic `Family` witness (`d κ = 2 ^ Nat.size (κ + 1)`,
-- `q κ = 288 * (d κ) ^ 3 + 1`, i.i.d. `{0, 1}` samplers) satisfying the efficiency and coprimality
-- hypotheses of `Family.isPPTOn_keyGen`, `Family.isPPTOn_encrypt`,
-- `Family.computableInPolyTime_validMessages`, and `Family.indCPAOn_of_decisionModuleLWEWith`
-- together with the fresh BFV (`η = 1`) and BGV (`η = 3`) decryption budgets at `t = 3` for every
-- `κ : ℕ`.
private example :
    let d : ℕ → ℕ := fun κ => 2 ^ Nat.size (κ + 1)
    let q : ℕ → ℕ := fun κ => 288 * (d κ) ^ 3 + 1
    let samp : ℕ → ProbComp (List ℕ) :=
      fun κ => OracleComp.replicate (d κ) (ProbComp.sampleModNat 1 2)
    let mkFam : ℕ → Family := fun η0 =>
      { d, q, η := fun _ => η0, neZero_q := fun _ => ⟨by positivity⟩
        sampleS := samp, sampleEPk := samp, sampleU := samp, sampleE0 := samp, sampleE1 := samp }
    let Fbfv := mkFam 1
    let Fbgv := mkFam 3
    ComputableInPolyTime Fbfv.d encUnary encUnary ∧
      ComputableInPolyTime Fbfv.q encUnary encNat ∧
      IsPPTOn encUnary (encProd encBits encBits) Fbfv.keyGen ∧
      IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, msg⟩ => Fbfv.encrypt κ pk msg) ∧
      IsPPTOn encUnary (encProd encBits encBits) Fbgv.keyGen ∧
      IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, msg⟩ => Fbgv.encrypt κ pk msg) ∧
      ComputableInPolyTime (fun ⟨κ, pk, m₀, m₁⟩ => Fbfv.validMessages κ pk m₀ m₁)
        (Encryption.encChallengePairInput encBits) encBool ∧
      (∀ κ, Nat.Coprime (Fbfv.η κ) (Fbfv.q κ) ∧ Nat.Coprime (Fbgv.η κ) (Fbgv.q κ)) ∧
      (∀ κ, 2 * (3 * pkNoiseBound (Fbfv.d κ) 1 1 1 1 + (Fbfv.q κ % 3) * (3 - 1)) < Fbfv.q κ ∧
        2 * (3 / 2 + 3 * pkNoiseBound (Fbgv.d κ) 1 1 1 1) < Fbgv.q κ) := by
  intro d q samp mkFam Fbfv Fbgv
  have hd_le (κ : ℕ) : 2 ≤ d κ ∧ d κ ≤ 2 * (κ + 1) := by
    have hs : 1 ≤ Nat.size (κ + 1) := Nat.size_pos.mpr (Nat.succ_pos κ)
    have hlow : 2 ^ (Nat.size (κ + 1) - 1) ≤ κ + 1 :=
      Nat.lt_size.mp (Nat.sub_lt hs Nat.zero_lt_one)
    refine ⟨le_trans (by decide) (Nat.pow_le_pow_right (by decide) hs), ?_⟩
    calc d κ = 2 * 2 ^ (Nat.size (κ + 1) - 1) := by
          rw [show d κ = 2 ^ Nat.size (κ + 1) from rfl, ← pow_succ', Nat.sub_add_cancel hs]
      _ ≤ 2 * (κ + 1) := Nat.mul_le_mul_left 2 hlow
  have hd_bin : ComputableInPolyTime Fbfv.d encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.binary_size.comp
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)))
  have hd : ComputableInPolyTime Fbfv.d encUnary encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      (by realize_ppt : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary)
      hd_bin).of_enc_eq fun κ => congrArg encUnary (Nat.min_eq_right (hd_le κ).2).symm
  have hq : ComputableInPolyTime Fbfv.q encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 288)
        ((ComputableInPolyTime.binary_mul' hd_bin
          (ComputableInPolyTime.binary_mul' hd_bin hd_bin)).of_enc_eq
            fun κ => congrArg encNat (by ring)))
      (ComputableInPolyTime.const 1)
  have h1 : ComputableInPolyTime Fbfv.η encUnary encNat := ComputableInPolyTime.const 1
  have h3 : ComputableInPolyTime Fbgv.η encUnary encNat := ComputableInPolyTime.const 3
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hd_raw : ComputableInPolyTime d encUnary encUnary := hd
  have hsamp : IsPPTOn encUnary (encList encNat) samp := by realize_ppt [samp]
  have hcop3 (κ : ℕ) : Nat.Coprime 3 (q κ) := by
    rw [show q κ = 1 + 96 * (d κ) ^ 3 * 3 by
      dsimp only [q]
      ring]
    exact (Nat.coprime_add_mul_right_right 3 1 _).mpr (Nat.coprime_one_right 3)
  have hbudget (κ : ℕ) :
      2 * (3 * pkNoiseBound (d κ) 1 1 1 1 + (q κ % 3) * (3 - 1)) < q κ ∧
        2 * (3 / 2 + 3 * pkNoiseBound (d κ) 1 1 1 1) < q κ := by
    have h2 := (hd_le κ).1
    have hmod : q κ % 3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hsq : 4 ≤ d κ * d κ := by nlinarith
    have hcub : 4 * d κ ≤ (d κ) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    simp only [pkNoiseBound, q]
    omega
  exact ⟨hd, hq, Family.isPPTOn_keyGen hd hq h1 hsamp hsamp,
    Family.isPPTOn_encrypt hd hq h1 hsamp hsamp hsamp,
    Family.isPPTOn_keyGen hd hq h3 hsamp hsamp,
    Family.isPPTOn_encrypt hd hq h3 hsamp hsamp hsamp,
    Family.computableInPolyTime_validMessages hd hq,
    fun κ => ⟨Nat.coprime_one_left _, hcop3 κ⟩, hbudget⟩

-- Negative schedule witness: on the non-power-of-two linear schedule `(d κ = κ + 1, q κ = 2κ + 3)`
-- with `{0, 1}` errors, `pkNoiseBound (κ + 1) 1 1 1 1 = q κ`, BFV decryption at `κ = 0` (`d = 1`,
-- `q = 3`, `t = 2`) decodes an encryption of `0` to `1 ≠ 0`, and at odd degree `d = 3` (`X + 1 ∣
-- X^3 + 1`) alternating evaluation is a ring homomorphism into `ZMod 7`.
private example :
    (∀ κ, pkNoiseBound (κ + 1) 1 1 1 1 = 2 * κ + 3) ∧
      BFV.decrypt 2 (castPoly (0 : Negacyclic ℤ 1))
        (encryptDet 1 (keyGenDet 1 (castPoly (0 : Negacyclic ℤ 1)) (0 : Negacyclic (ZMod 3) 1)
            (castPoly (Negacyclic.ofCoeffs ![1])))
          (castPoly (Negacyclic.ofCoeffs ![1])) (castPoly (0 : Negacyclic ℤ 1))
          (castPoly (Negacyclic.ofCoeffs ![1]))
          (castPoly ((BFV.delta 3 2 : ℤ) • BFV.plainLift (0 : Negacyclic (ZMod 2) 1)))) ≠ 0 ∧
      ∀ p r : Negacyclic (ZMod 7) 3,
        let ev : Negacyclic (ZMod 7) 3 → ZMod 7 :=
          fun x => x.coeffs 0 - x.coeffs 1 + x.coeffs 2
        ev (p * r) = ev p * ev r := by
  refine ⟨fun κ => by
      simp only [pkNoiseBound]
      omega,
    ?_, fun p r => ?_⟩
  · intro h
    have h0 := congrArg (fun x : Negacyclic (ZMod 2) 1 => x.coeffs 0) h
    have hph : (encryptDet 1 (keyGenDet 1 (castPoly (0 : Negacyclic ℤ 1))
        (0 : Negacyclic (ZMod 3) 1) (castPoly (Negacyclic.ofCoeffs ![1])))
        (castPoly (Negacyclic.ofCoeffs ![1])) (castPoly (0 : Negacyclic ℤ 1))
        (castPoly (Negacyclic.ofCoeffs ![1]))
        (castPoly ((BFV.delta 3 2 : ℤ) • BFV.plainLift (0 : Negacyclic (ZMod 2) 1)))).phase
        (castPoly (0 : Negacyclic ℤ 1)) = Negacyclic.ofCoeffs ![2] := by
      rw [phase_encryptDet_keyGenDet]
      ext i
      fin_cases i
      decide
    rw [BFV.decrypt, Negacyclic.coeffs_ofCoeffs, hph, Negacyclic.coeffs_ofCoeffs,
      Matrix.cons_val_zero, Negacyclic.coeffs_zero, Pi.zero_apply] at h0
    have hms : ZMod.modulusSwitch 2 (2 : ZMod 3) = (1 : ZMod 2) := by
      rw [ZMod.modulusSwitch, show ((2 : ZMod 3).valMinAbs : ℚ) = -1 by decide, round_eq,
        show ((2 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) * -1 + 1 / 2 = ((-1 : ℤ) : ℚ) + 5 / 6 by norm_num,
        Int.floor_intCast_add, show ⌊(5 / 6 : ℚ)⌋ = 0 by norm_num]
      decide
    rw [hms] at h0
    exact one_ne_zero h0
  · simp only [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix,
      Matrix.of_apply, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring

-- With `η = q = 2` the key error vanishes for every mask `a`, so the key satisfies
-- `keyGenDet 2 s a e = ⟨a, a * s⟩` and, for `d ≥ 1`, is not pseudorandom: the coprimality
-- hypothesis cannot be dropped.
private example {d : ℕ} (s a e : Negacyclic (ZMod 2) d) : keyGenDet 2 s a e = ⟨a, a * s⟩ := by
  simp [keyGenDet, show (2 : ZMod 2) = 0 from rfl]

-- Canonical public-key and auxiliary-key validation in `Family.encrypt` and `encryptWithAuxKey`
-- accepts canonical `encodeCiphertext` keys and `encProd encBits encBits (aux, pk)` inputs,
-- while failing closed to `pure []` on empty `pk`, nonempty malformed-matrix `pk`, overlong `pk`
-- body, unreduced `pk` body residue, and non-canonical or invalid-key `epk`.
private example :
    let F : Family :=
      { d := fun _ => 2, q := fun _ => 7, η := fun _ => 1
        sampleS := fun _ => pure [0, 0], sampleEPk := fun _ => pure [0, 0]
        sampleU := fun _ => pure [0, 0], sampleE0 := fun _ => pure [0, 0]
        sampleE1 := fun _ => pure [0, 0] }
    let goodPk := encodeCiphertext (⟨0, 0⟩ : Ciphertext 2 7)
    let goodMsg := encList encNat [1, 2]
    let goodCt := encodeCiphertext (encryptDet 1 (⟨0, 0⟩ : Ciphertext 2 7) 0 0 0
      (decodePolyResidues 2 7 [1, 2]))
    ProbComp.eval (F.encrypt 0 goodPk goodMsg) = PMF.pure goodCt ∧
      goodCt ≠ [] ∧
      encryptWithAuxKey F 0 (encProd encBits encBits ([true], goodPk)) goodMsg =
        F.encrypt 0 goodPk goodMsg ∧
      ProbComp.eval (F.encrypt 0 [] goodMsg) = PMF.pure [] ∧
      ProbComp.eval (F.encrypt 0 (encProd encBits (encList encNat) ([], [0, 0])) goodMsg) =
        PMF.pure [] ∧
      ProbComp.eval (F.encrypt 0 (ctWord 2 7 [0, 0] [0, 0, 0]) goodMsg) = PMF.pure [] ∧
      ProbComp.eval (F.encrypt 0 (ctWord 2 7 [0, 0] [7, 0]) goodMsg) = PMF.pure [] ∧
      ProbComp.eval (encryptWithAuxKey F 0 [] goodMsg) = PMF.pure [] ∧
      ProbComp.eval (encryptWithAuxKey F 0 [true, false] goodMsg) = PMF.pure [] ∧
      ProbComp.eval (encryptWithAuxKey F 0 (encProd encBits encBits ([true], [])) goodMsg) =
        PMF.pure [] := by
  intro F goodPk goodMsg goodCt
  have hgoodMsg : validMsgWord 2 7 goodMsg = true := validMsgWord_encList rfl (by decide)
  have hgood : ProbComp.eval (F.encrypt 0 goodPk goodMsg) = PMF.pure goodCt := by
    rw [F.eval_encrypt 0 ⟨0, 0⟩ goodMsg hgoodMsg]
    simp only [F, goodCt, goodMsg, pmf_norm, Decoder.decode_enc,
      show ([0, 0] : List ℕ) = List.replicate 2 0 from rfl, decodePolyResidues_replicate_zero]
  have hne : goodCt ≠ [] := fun h => by
    have := validPKWord_encodeCiphertext (encryptDet 1 (⟨0, 0⟩ : Ciphertext 2 7) 0 0 0
      (decodePolyResidues 2 7 [1, 2]))
    rw [show encodeCiphertext _ = goodCt from rfl, h, validPKWord_nil] at this
    exact Bool.false_ne_true this
  have hbadMat : validPKWord 2 7 (encProd encBits (encList encNat) ([], [0, 0])) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [validPKWord, ctWord, encodeRLWEBatchResidues, Bool.and_eq_true, beq_iff_eq,
      (encProd encBits (encList encNat)).injective.eq_iff, Prod.mk.injEq] at h
    have hlen := congrArg (fun w => ((Decoder.list (Decoder.list Decoder.nat)).decode w).length)
      h.1.1.1
    simp [Decoder.decode_enc, Decoder.list, rotMatrixResidues] at hlen
  have hoverPk : validPKWord 2 7 (ctWord 2 7 [0, 0] [0, 0, 0]) = false := by
    simp only [validPKWord, ctWord, encodeRLWEBatchResidues, Decoder.decode_enc, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.length_cons, List.length_nil,
      show (0 + 1 + 1 + 1 == 2) = false from rfl, Bool.and_false, Bool.false_and]
  have hunredPk : validPKWord 2 7 (ctWord 2 7 [0, 0] [7, 0]) = false := by
    simp only [validPKWord, ctWord, encodeRLWEBatchResidues, Decoder.decode_enc, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.all_cons, List.all_nil,
      show decide (7 < 7) = false from rfl, Bool.false_and, Bool.and_false]
  have hnc0 : encProd encBits encBits
      ((Decoder.pair Decoder.bits Decoder.bits).decode []) ≠ [] := by
    simp [encProd_apply, delimit]
  have hnc1 : encProd encBits encBits
      ((Decoder.pair Decoder.bits Decoder.bits).decode [true, false]) ≠ [true, false] := by
    simp [encProd_apply, Decoder.pair, Decoder.bits, undelimit, dropDelimited, delimit]
  refine ⟨hgood, hne, encryptWithAuxKey_encProd F 0 [true] goodPk goodMsg,
    by rw [F.encrypt_of_invalid_pk 0 [] goodMsg (validPKWord_nil 2 7)]; rfl,
    by rw [F.encrypt_of_invalid_pk 0 _ goodMsg hbadMat]; rfl,
    by rw [F.encrypt_of_invalid_pk 0 _ goodMsg hoverPk]; rfl,
    by rw [F.encrypt_of_invalid_pk 0 _ goodMsg hunredPk]; rfl,
    by rw [encryptWithAuxKey_of_not_canonical_epk F 0 [] goodMsg hnc0]; rfl,
    by rw [encryptWithAuxKey_of_not_canonical_epk F 0 [true, false] goodMsg hnc1]; rfl,
    by rw [encryptWithAuxKey_encProd,
      F.encrypt_of_invalid_pk 0 [] goodMsg (validPKWord_nil 2 7)]; rfl⟩

-- Canonical plaintext validation in `Family.encrypt` fails closed to `pure []` on non-canonical
-- list framing (`[false, true]`), overlong or short residue lists, and unreduced residues.
private example (F : Family) (hd : F.d 0 = 2) (hq : F.q 0 = 7) :
    let pk := encodeCiphertext (⟨0, 0⟩ : Ciphertext 2 7)
    F.encrypt 0 pk [false, true] = pure [] ∧
      F.encrypt 0 pk (encList encNat [1, 2, 3]) = pure [] ∧
      F.encrypt 0 pk (encList encNat []) = pure [] ∧
      F.encrypt 0 pk (encList encNat [8, 2]) = pure [] := by
  intro pk
  have hbadFrame : validMsgWord 2 7 [false, true] = false := by
    have hdec : (Decoder.list Decoder.nat).decode [false, true] = [0, 0] := by
      simp only [Decoder.list, frames_of_ne_nil (show [false, true] ≠ [] by decide),
        frames_of_ne_nil (show [true] ≠ [] by decide), frames_nil, undelimit, dropDelimited,
        List.map_cons, List.map_nil, Decoder.nat, ofBits, List.foldr_nil]
    have hneq : encList encNat [0, 0] ≠ [false, true] := by
      simp [encList_cons, encList_nil, show encNat 0 = [] from rfl, delimit]
    simp only [validMsgWord, hdec, beq_eq_false_iff_ne.mpr hneq, Bool.false_and]
  have hoverMsg : validMsgWord 2 7 (encList encNat [1, 2, 3]) = false := by
    simp only [validMsgWord, Decoder.decode_enc, beq_self_eq_true, Bool.true_and,
      List.length_cons, List.length_nil]
    decide
  have hshortMsg : validMsgWord 2 7 (encList encNat []) = false := by
    simp only [validMsgWord, Decoder.decode_enc, beq_self_eq_true, Bool.true_and, List.length_nil]
    decide
  have hunredMsg : validMsgWord 2 7 (encList encNat [8, 2]) = false := by
    simp only [validMsgWord, Decoder.decode_enc, beq_self_eq_true, Bool.true_and,
      List.all_cons, List.all_nil]
    decide
  exact ⟨F.encrypt_of_invalid_msg 0 pk _ (by rw [hd, hq]; exact hbadFrame),
    F.encrypt_of_invalid_msg 0 pk _ (by rw [hd, hq]; exact hoverMsg),
    F.encrypt_of_invalid_msg 0 pk _ (by rw [hd, hq]; exact hshortMsg),
    F.encrypt_of_invalid_msg 0 pk _ (by rw [hd, hq]; exact hunredMsg)⟩

end Cslib.Crypto.RLWE.PublicKey
