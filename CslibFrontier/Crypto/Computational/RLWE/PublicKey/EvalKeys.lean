/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Crypto.Game.StatisticalIndistinguishability
public import CslibFrontier.Init

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level BFV/BGV Public-Key Decryption, Failure Games, and Evaluation-Key IND-CPA

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with full word-level BFV and BGV
decryption, decryption-failure probability bounds, and uniform strict PPT conditional
`Encryption.INDCPAOf` security with public evaluation keys (background:
[LyubashevskyPeikertRegev2010], [FanVercauteren2012], [BrakerskiGentryVaikuntanathan2014]):

1. **Word-level BFV and BGV decryption** (`bfvDecryptWord`, `bgvDecryptWord`, `bfvDecryptWord_eq`,
   `bgvDecryptWord_eq`, `computableInPolyTime_bfvDecryptWord`,
   `computableInPolyTime_bgvDecryptWord`): computes phase residues `b - a * s mod q` and applies
   nearest-integer modulus switching `(2 * t * r + q) / (2 * q) % t` (BFV, matching
   `ZMod.modulusSwitchResidue`) or centered reduction via `valMinAbsResidue` (BGV) in uniform
   polynomial time.
2. **Decryption-failure games** (`exceedsBoundRes`, `pkDecryptErrorGame`,
   `succProbability_bfvDecryptErrorGame_le`, `succProbability_bgvDecryptErrorGame_le`): bounds the
   failure probability of fresh public-key encryption and word-level decryption by the sum of the
   five sampler tail bounds `δ_s + δ_epk + δ_u + δ_e0 + δ_e1` (using `bfv_decrypt_encryptDet` and
   `bgv_decrypt_encryptDet`, which hold for every mask `a`).
3. **Generic evaluation-key IND-CPA** (`encryptWithEvalKey`, `isPPTOn_encryptWithEvalKey`,
   `indCPAOf_withEvalKey_of_keyIndistinguishable`): conditional step deriving unrestricted
   `Encryption.INDCPAOf` assuming key-generator indistinguishability — whenever the extended public
   key `(evk, pk)` is computationally indistinguishable from an independent efficiently-samplable
   ideal evaluation key paired with a uniform public key, delegating the ciphertext hop directly to
   `Family.uniformPK_advantage_negligible`.
4. **BFV and BGV evaluation-key generation and IND-CPA** (`bfvKeyGenWithRelin`,
   `isPPTOn_bfvKeyGenWithRelin`, `bfv_indCPAOf_withRelin_of_circularSecure`,
   `bgvKeyGenWithEvalKeys`, `isPPTOn_bgvKeyGenWithEvalKeys`,
   `bgv_indCPAOf_withEvalKeys_of_circularSecure`): samples relinearization keys (`s^2 → s`) and,
   for BGV, substitution keys (`τ_k(s) → s`, reusing `galoisAutomorphResidues`; Galois when
   `Nat.Coprime k d`) alongside the public key, proving conditional `Encryption.INDCPAOf` directly
   from `RLWE.BFV.CircularSecure` / `RLWE.BGV.CircularSecure` and rank-1 two-sample
   `DecisionModuleLWEWith`.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (single-key PKE
without word-level decryption or evaluation keys),
`CslibFrontier/Crypto/Computational/RLWE/BFV.lean` (fixed-message secret-key one-time
`relinEncodedEnsemble`), and `CslibFrontier/Crypto/Computational/RLWE/BGV.lean` (fixed-message
secret-key `evalKey_fixedMessage_of_circularSecure`). BFV and BGV circular security
(`Cslib.Crypto.RLWE.BFV.CircularSecure`, `Cslib.Crypto.RLWE.BGV.CircularSecure`) are kept strictly
separate from rank-1 two-sample `DecisionModuleLWEWith`; no new hardness assumption is introduced.
Key-generation errors for `rlk` and `autk` share the raw marginal law `F.pkErrorLaw` of the public
key (scaled by `η = F.η κ` in BGV), matching the existing `CircularSecure` definitions. CKKS
approximate decryption, multi-level key chains, and `IND-CPA^D` security are outside scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.bfvDecryptWord` (interface lemma `bfvDecryptWord_eq`),
  `Cslib.Crypto.RLWE.PublicKey.bgvDecryptWord` (interface lemma `bgvDecryptWord_eq`): computable
  word-level BFV and BGV decryption algorithms.
* `Cslib.Crypto.RLWE.PublicKey.exceedsBoundRes`, `Cslib.Crypto.RLWE.PublicKey.pkDecryptErrorGame`:
  centered-magnitude tail-event predicate and public-key decryption-failure game.
* `Cslib.Crypto.RLWE.PublicKey.encryptWithEvalKey` (interface lemma `encryptWithEvalKey_encProd`):
  encryption under a framed `(evk, pk)` word.
* `Cslib.Crypto.RLWE.PublicKey.bfvKeyGenWithRelin` (interface lemmas `eval_bfvKeyGenWithRelin`,
  `bfvKeyGenWithRelin_map_pk_sk`), `Cslib.Crypto.RLWE.PublicKey.bgvKeyGenWithEvalKeys` (interface
  lemmas `eval_bgvKeyGenWithEvalKeys`, `bgvKeyGenWithEvalKeys_map_pk_sk`): word-level BFV key
  generation with `rlk` and BGV key generation with `(rlk, autk)`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_bfvDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.computableInPolyTime_bgvDecryptWord`: uniform polynomial-time
  realizability of `bfvDecryptWord` and `bgvDecryptWord`.
* `Cslib.Crypto.RLWE.PublicKey.succProbability_bfvDecryptErrorGame_le`,
  `Cslib.Crypto.RLWE.PublicKey.succProbability_bgvDecryptErrorGame_le`: five-term union bounds on
  BFV and BGV public-key decryption failure probability.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_encryptWithEvalKey`,
  `Cslib.Crypto.RLWE.PublicKey.indCPAOf_withEvalKey_of_keyIndistinguishable`: efficiency and
  conditional `IND-CPA` step with an auxiliary public evaluation key assuming key-generator
  indistinguishability.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bfvKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.bfv_indCPAOf_withRelin_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BFV with a public relinearization key.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bgvKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.bgv_indCPAOf_withEvalKeys_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BGV with public relinearization and substitution keys.

## References

Background references only.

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
open scoped NNReal ENNReal

/-! ### 1. Word-Level BFV and BGV Decryption -/

private theorem decodePolyResidues_coeffResidues {d q : ℕ} [NeZero q] (p : Negacyclic (ZMod q) d) :
    decodePolyResidues d q (coeffResidues p) = p := by
  rw [coeffResidues_eq_polyResidues, decodePolyResidues_polyResidues]

private theorem phaseResidues_eq {d q : ℕ} [NeZero q] (sk : List ℕ) (ct : Ciphertext d q) :
    let s := padResidues d q ((Decoder.list Decoder.nat).decode (encList encNat sk))
    let c := decodeRLWEBatchResidues 1 d (encodeCiphertext ct)
    subResidues q (padResidues d q (c.2.headD []))
      (negacyclicMulResidues d q (padResidues d q (c.1.headD [])) s) =
      polyResidues (ct.phase (decodePolyResidues d q sk)).coeffs := by
  simp only [Decoder.decode_enc, decode_encodeCiphertext, List.headD_cons,
    padResidues_eq_polyResidues, decodePolyResidues_polyResidues]
  change subResidues q (polyResidues ct.body.coeffs)
    (negacyclicMulResidues d q (List.ofFn fun i => (ct.mask.coeffs i).val)
      (List.ofFn fun i => ((decodePolyResidues d q sk).coeffs i).val)) = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  change subResidues q (polyResidues ct.body.coeffs) (polyResidues _) = _
  rw [subResidues_polyResidues]
  rfl

/-- Word-level BFV decryption: computes phase residues `b - a * s mod q` and applies
integer-only nearest-integer modulus switching `(2 * t * r + q) / (2 * q) % t`. -/
@[expose] def bfvDecryptWord (d t q : ℕ) (sk ct : List Bool) : List Bool :=
  let s := padResidues d q ((Decoder.list Decoder.nat).decode sk)
  let c := decodeRLWEBatchResidues 1 d ct
  let ph := subResidues q (padResidues d q (c.2.headD []))
    (negacyclicMulResidues d q (padResidues d q (c.1.headD [])) s)
  encList encNat (ph.map fun r => (2 * t * r + q) / (2 * q) % t)

/-- Word-level BGV decryption: computes phase residues `b - a * s mod q`, takes centered lifts via
`valMinAbsResidue`, and reduces modulo `t`. -/
@[expose] def bgvDecryptWord (d t q : ℕ) (sk ct : List Bool) : List Bool :=
  let s := padResidues d q ((Decoder.list Decoder.nat).decode sk)
  let c := decodeRLWEBatchResidues 1 d ct
  let ph := subResidues q (padResidues d q (c.2.headD []))
    (negacyclicMulResidues d q (padResidues d q (c.1.headD [])) s)
  encList encNat (ph.map fun r => (valMinAbsResidue q r % (t : ℤ)).toNat)

/-- `bfvDecryptWord` agrees with `BFV.decrypt` on encoded secret residues and ciphertexts. -/
theorem bfvDecryptWord_eq {d t q : ℕ} [NeZero q] [NeZero t] (sk : List ℕ) (ct : Ciphertext d q) :
    bfvDecryptWord d t q (encList encNat sk) (encodeCiphertext ct) =
      encList encNat (coeffResidues (BFV.decrypt t (decodePolyResidues d q sk) ct)) := by
  unfold bfvDecryptWord
  dsimp only
  rw [phaseResidues_eq sk ct, coeffResidues_eq_polyResidues]
  congr 1
  simp only [polyResidues, List.map_ofFn, Function.comp_def, BFV.decrypt, coeffs_ofCoeffs]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hnat (r : ℕ) : (2 * t * r + q) / (2 * q) % t = ZMod.modulusSwitchResidue q t (r : ℤ) := by
    unfold ZMod.modulusSwitchResidue
    have hnum : (2 * (t : ℤ) * (r : ℤ) + (q : ℤ)) / (2 * (q : ℤ)) % (t : ℤ) =
        (((2 * t * r + q) / (2 * q) % t : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hnum, Int.toNat_natCast]
  rw [hnat, ZMod.modulusSwitchResidue_eq_val (NeZero.pos q) (NeZero.pos t), Int.cast_natCast,
    ZMod.natCast_zmod_val]

/-- `bgvDecryptWord` agrees with `BGV.decrypt` on encoded secret residues and ciphertexts. -/
theorem bgvDecryptWord_eq {d t q : ℕ} [NeZero q] [NeZero t] (sk : List ℕ) (ct : Ciphertext d q) :
    bgvDecryptWord d t q (encList encNat sk) (encodeCiphertext ct) =
      encList encNat (coeffResidues (BGV.decrypt t (decodePolyResidues d q sk) ct)) := by
  unfold bgvDecryptWord
  dsimp only
  rw [phaseResidues_eq sk ct, coeffResidues_eq_polyResidues]
  congr 1
  simp only [polyResidues, List.map_ofFn, Function.comp_def, BGV.decrypt, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [valMinAbsResidue_val]
  exact (congrArg Int.toNat (ZMod.val_intCast _)).symm

/-- `bfvDecryptWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for unary `d` and
binary `t, q`. -/
theorem computableInPolyTime_bfvDecryptWord {d t q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bfvDecryptWord (d p.1) (t p.1) (q p.1) p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
  realize_ppt [bfvDecryptWord]

/-- `bgvDecryptWord` is computable in uniform polynomial time in `(1^κ, sk, ct)` for unary `d` and
binary `t, q`. -/
theorem computableInPolyTime_bgvDecryptWord {d t q : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bgvDecryptWord (d p.1) (t p.1) (q p.1) p.2.1 p.2.2) (encKeyedInput encBits) encBits := by
  realize_ppt [bgvDecryptWord]

/-! ### 2. Decryption-Failure Games -/

/-- Returns `true` when any of the first `d` entries of `l` (defaulting to `0`) has centered
magnitude modulo `q` strictly greater than `B`. -/
@[expose] def exceedsBoundRes (d q B : ℕ) (l : List ℕ) : Bool :=
  (List.range d).any fun i => decide ((B : ℤ) < |valMinAbsResidue q (l.getD i 0)|)

private theorem abs_centerLift_le_of_exceedsBoundRes_false {d q B : ℕ} {l : List ℕ}
    (h : exceedsBoundRes d q B l = false) (i : Fin d) :
    |(centerLiftPoly (decodePolyResidues d q l)).coeffs i| ≤ (B : ℤ) := by
  simp only [exceedsBoundRes, List.any_eq_false, List.mem_range, decide_eq_true_eq, not_lt] at h
  have hi := h i.val i.isLt
  rw [valMinAbsResidue_eq, Int.cast_natCast] at hi
  rwa [coeffs_centerLiftPoly, decodePolyResidues, coeffs_ofCoeffs]

/-- Decryption-failure game: samples `(pk, sk) ← F.keyGen κ` and `ct ← F.encrypt κ pk (msg κ)`,
returning `true` when `dec κ sk ct ≠ expected κ`. -/
@[expose] noncomputable def pkDecryptErrorGame (F : Family)
    (dec : ℕ → List Bool → List Bool → List Bool) (msg expected : ℕ → List Bool) (κ : ℕ) :
    Game :=
  ProbComp.eval do
    let (pk, sk) ← F.keyGen κ
    let ct ← F.encrypt κ pk (msg κ)
    return decide (dec κ sk ct ≠ expected κ)

private theorem succProbability_pkDecryptErrorGame_le_of_det (F : Family)
    (dec : ℕ → List Bool → List Bool → List Bool) (msg expected : ℕ → List Bool)
    (κ B_s B_epk B_u B_e0 B_e1 : ℕ) (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e0)) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e1)) ≤ δ_e1)
    (hdet : ∀ aL s e u e₀ e₁ : List ℕ,
      exceedsBoundRes (F.d κ) (F.q κ) B_s s = false →
      exceedsBoundRes (F.d κ) (F.q κ) B_epk e = false →
      exceedsBoundRes (F.d κ) (F.q κ) B_u u = false →
      exceedsBoundRes (F.d κ) (F.q κ) B_e0 e₀ = false →
      exceedsBoundRes (F.d κ) (F.q κ) B_e1 e₁ = false →
      dec κ (encList encNat s) (encodeCiphertext (encryptDet (F.η κ)
        (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
          (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e))
        (decodePolyResidues (F.d κ) (F.q κ) u) (decodePolyResidues (F.d κ) (F.q κ) e₀)
        (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode (msg κ))))) =
        expected κ) :
    Game.succProbability (pkDecryptErrorGame F dec msg expected κ) ≤
      δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    ← PMF.toOuterMeasure_apply_singleton]
  simp only [pkDecryptErrorGame, pmf_norm, F.eval_keyGen, F.eval_encrypt]
  have hs := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδs
  have he := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδepk
  have hu := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδu
  have he0 := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδe0
  have he1 := Game.succProbability_map_le_iff_toOuterMeasure_le.mp hδe1
  refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ {true}
    ((δ_s : ℝ≥0∞) + ((δ_epk : ℝ≥0∞) + ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞)))))
    fun aL _ _ => ?_).trans (by simp [add_assoc])
  refine (PMF.toOuterMeasure_bind_le_add _ _ {s | exceedsBoundRes (F.d κ) (F.q κ) B_s s = true}
    {true} ((δ_epk : ℝ≥0∞) + ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞))))
    fun s _ hsn => ?_).trans (add_le_add hs le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e | exceedsBoundRes (F.d κ) (F.q κ) B_epk e = true}
    {true} ((δ_u : ℝ≥0∞) + ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞)))
    fun e _ hen => ?_).trans (add_le_add he le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {u | exceedsBoundRes (F.d κ) (F.q κ) B_u u = true}
    {true} ((δ_e0 : ℝ≥0∞) + (δ_e1 : ℝ≥0∞))
    fun u _ hun => ?_).trans (add_le_add hu le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e₀ | exceedsBoundRes (F.d κ) (F.q κ) B_e0 e₀ = true}
    {true} (δ_e1 : ℝ≥0∞) fun e₀ _ he0n => ?_).trans (add_le_add he0 le_rfl)
  refine (PMF.toOuterMeasure_bind_le_add _ _ {e₁ | exceedsBoundRes (F.d κ) (F.q κ) B_e1 e₁ = true}
    {true} 0 fun e₁ _ he1n => ?_).trans (by simpa using he1)
  have hok := hdet aL s e u e₀ e₁ (Bool.eq_false_iff.mpr hsn) (Bool.eq_false_iff.mpr hen)
    (Bool.eq_false_iff.mpr hun) (Bool.eq_false_iff.mpr he0n) (Bool.eq_false_iff.mpr he1n)
  simp [hok]

private theorem succProbability_decryptWord_le (F : Family) (t : ℕ → ℕ)
    (dec : ℕ → List Bool → List Bool → List Bool)
    (decPoly : ∀ κ, Negacyclic (ZMod (F.q κ)) (F.d κ) → Ciphertext (F.d κ) (F.q κ) →
      Negacyclic (ZMod (t κ)) (F.d κ))
    (msgPoly : ∀ κ, Negacyclic (ZMod (F.q κ)) (F.d κ))
    (m : ∀ κ, Negacyclic (ZMod (t κ)) (F.d κ)) (κ B_s B_epk B_u B_e' ηVal : ℕ)
    (hη : F.η κ = ηVal)
    (hdec : ∀ sk ct, dec κ (encList encNat sk) (encodeCiphertext ct) =
      encList encNat (coeffResidues (decPoly κ (decodePolyResidues (F.d κ) (F.q κ) sk) ct)))
    (hcor : ∀ s e u e₀ e₁ : Negacyclic ℤ (F.d κ), ∀ a : Negacyclic (ZMod (F.q κ)) (F.d κ),
      (∀ i, |s.coeffs i| ≤ (B_s : ℤ)) → (∀ i, |e.coeffs i| ≤ (B_epk : ℤ)) →
      (∀ i, |u.coeffs i| ≤ (B_u : ℤ)) → (∀ i, |e₀.coeffs i| ≤ (B_e' : ℤ)) →
      (∀ i, |e₁.coeffs i| ≤ (B_e' : ℤ)) →
      decPoly κ (castPoly s) (encryptDet ηVal (keyGenDet ηVal (castPoly s) a (castPoly e))
        (castPoly u) (castPoly e₀) (castPoly e₁) (msgPoly κ)) = m κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F dec
      (fun j => encList encNat (coeffResidues (msgPoly j)))
      (fun j => encList encNat (coeffResidues (m j))) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  refine succProbability_pkDecryptErrorGame_le_of_det F _ _ _ κ B_s B_epk B_u B_e' B_e'
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1 fun aL s e u e₀ e₁ hs he hu he0 he1 => ?_
  rw [hdec, hη, Decoder.decode_enc, decodePolyResidues_coeffResidues]
  congr 2
  simpa only [castPoly_centerLiftPoly] using hcor
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) s))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) u))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e₀))
    (centerLiftPoly (decodePolyResidues (F.d κ) (F.q κ) e₁))
    (decodePolyResidues (F.d κ) (F.q κ) aL)
    (abs_centerLift_le_of_exceedsBoundRes_false hs)
    (abs_centerLift_le_of_exceedsBoundRes_false he)
    (abs_centerLift_le_of_exceedsBoundRes_false hu)
    (abs_centerLift_le_of_exceedsBoundRes_false he0)
    (abs_centerLift_le_of_exceedsBoundRes_false he1)

/-- **BFV public-key decryption-failure bound** (`F.η κ = 1`): under the BFV noise budget
`2 * (t * pkNoiseBound + (q % t) * (t - 1)) < q`, the failure probability of `bfvDecryptWord` is
at most the sum of the five sampler tail probabilities. -/
theorem succProbability_bfvDecryptErrorGame_le (F : Family) (t : ℕ → ℕ) [∀ κ, NeZero (t κ)]
    (m : ∀ κ, Negacyclic (ZMod (t κ)) (F.d κ)) (κ B_s B_epk B_u B_e' : ℕ)
    (hη : F.η κ = 1)
    (hq : 2 * (t κ * pkNoiseBound (F.d κ) B_s B_epk B_u B_e' + (F.q κ % t κ) * (t κ - 1)) < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F (fun j => bfvDecryptWord (F.d j) (t j) (F.q j))
      (fun j => encList encNat (coeffResidues (castPoly (q := F.q j)
        ((BFV.delta (F.q j) (t j) : ℤ) • BFV.plainLift (m j)))))
      (fun j => encList encNat (coeffResidues (m j))) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  exact succProbability_decryptWord_le F t (fun j => bfvDecryptWord (F.d j) (t j) (F.q j))
    (fun j => BFV.decrypt (t j))
    (fun j => castPoly (q := F.q j) ((BFV.delta (F.q j) (t j) : ℤ) • BFV.plainLift (m j)))
    m κ B_s B_epk B_u B_e' 1 hη bfvDecryptWord_eq
    (fun s e u e₀ e₁ a hs he hu he0 he1 =>
      bfv_decrypt_encryptDet s e u e₀ e₁ a (m κ) hs he hu he0 he1 hq)
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1

/-- **BGV public-key decryption-failure bound** (`F.η κ = t κ`): under the BGV noise budget
`2 * (t / 2 + t * pkNoiseBound) < q`, the failure probability of `bgvDecryptWord` is at most the
sum of the five sampler tail probabilities. -/
theorem succProbability_bgvDecryptErrorGame_le (F : Family) (t : ℕ → ℕ) [∀ κ, NeZero (t κ)]
    (m : ∀ κ, Negacyclic (ZMod (t κ)) (F.d κ)) (κ B_s B_epk B_u B_e' : ℕ)
    (hη : F.η κ = t κ)
    (hq : 2 * (t κ / 2 + t κ * pkNoiseBound (F.d κ) B_s B_epk B_u B_e') < F.q κ)
    (δ_s δ_epk δ_u δ_e0 δ_e1 : ℝ≥0)
    (hδs : Game.succProbability
      ((ProbComp.eval (F.sampleS κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_s)) ≤ δ_s)
    (hδepk : Game.succProbability
      ((ProbComp.eval (F.sampleEPk κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_epk)) ≤ δ_epk)
    (hδu : Game.succProbability
      ((ProbComp.eval (F.sampleU κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_u)) ≤ δ_u)
    (hδe0 : Game.succProbability
      ((ProbComp.eval (F.sampleE0 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e0)
    (hδe1 : Game.succProbability
      ((ProbComp.eval (F.sampleE1 κ)).map (exceedsBoundRes (F.d κ) (F.q κ) B_e')) ≤ δ_e1) :
    Game.succProbability (pkDecryptErrorGame F (fun j => bgvDecryptWord (F.d j) (t j) (F.q j))
      (fun j => encList encNat (coeffResidues (castPoly (q := F.q j) (centerLiftPoly (m j)))))
      (fun j => encList encNat (coeffResidues (m j))) κ) ≤ δ_s + δ_epk + δ_u + δ_e0 + δ_e1 := by
  exact succProbability_decryptWord_le F t (fun j => bgvDecryptWord (F.d j) (t j) (F.q j))
    (fun j => BGV.decrypt (t j))
    (fun j => castPoly (q := F.q j) (centerLiftPoly (m j)))
    m κ B_s B_epk B_u B_e' (t κ) hη bgvDecryptWord_eq
    (fun s e u e₀ e₁ a hs he hu he0 he1 =>
      bgv_decrypt_encryptDet s e u e₀ e₁ a (m κ) hs he hu he0 he1 hq)
    δ_s δ_epk δ_u δ_e0 δ_e1 hδs hδepk hδu hδe0 hδe1

/-! ### 3. Generic `IND-CPA` with Auxiliary Public Evaluation Key -/

/-- Encrypt `msg` under a framed extended public key `epk = encProd encBits encBits (evk, pk)` by
extracting `pk` and running `F.encrypt`. -/
noncomputable def encryptWithEvalKey (F : Family) (κ : ℕ) (epk msg : List Bool) :
    ProbComp (List Bool) :=
  F.encrypt κ ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2 msg

/-- Encrypting under a framed extended public key `encProd encBits encBits (evk, pk)` runs
`F.encrypt κ pk msg` directly. -/
theorem encryptWithEvalKey_encProd (F : Family) (κ : ℕ) (evk pk msg : List Bool) :
    encryptWithEvalKey F κ (encProd encBits encBits (evk, pk)) msg = F.encrypt κ pk msg := by
  simp only [encryptWithEvalKey, Decoder.decode_enc]

/-- `encryptWithEvalKey` is uniform strict PPT whenever `F.encrypt` is. -/
theorem isPPTOn_encryptWithEvalKey {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, epk, msg⟩ => encryptWithEvalKey F κ epk msg) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).2, p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
    realize_ppt
  exact (Family.isPPTOn_encrypt hd hq hη hU hE0 hE1).preprocess hprep

/-- Step deriving `Encryption.INDCPAOf` with public evaluation keys assuming key-generator
indistinguishability: if the extended public key `(evk, pk)` of `extKeyGen` is computationally
indistinguishable from an independent ideal evaluation key paired with a uniform one-sample public
key, and the ideal evaluation key is statistically indistinguishable from a uniform strict PPT
sampler `sampleIdealEvk`, then `(extKeyGen, encryptWithEvalKey F)` satisfies `Encryption.INDCPAOf`
under rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem indCPAOf_withEvalKey_of_keyIndistinguishable {F : Family}
    (extKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (idealEvk : ℕ → PMF (List Bool)) (sampleIdealEvk : ℕ → ProbComp (List Bool))
    (hsample_ppt : IsPPTOn encUnary encBits sampleIdealEvk)
    (hsample_stat : StatisticallyIndistinguishable (fun κ => ProbComp.eval (sampleIdealEvk κ))
      idealEvk)
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (extKeyGen κ)).map Prod.fst)
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits extKeyGen (encryptWithEvalKey F) := by
  let samplePair (κ : ℕ) : PMF (List Bool) :=
    (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
        encProd encBits encBits (evk, pk)
  have hstat_pair : StatisticallyIndistinguishable samplePair (fun κ => (idealEvk κ).bind fun evk =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
        encProd encBits encBits (evk, pk)) := by
    obtain ⟨ε, hε, hclose⟩ := hsample_stat
    exact ⟨ε, hε, fun κ => (hclose κ).bind_left _⟩
  have hcomb := hkey_ind.trans hstat_pair.computationallyIndistinguishable.symm
  intro adversary hadversary
  let folded : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => do
        let evk ← sampleIdealEvk κ
        adversary.choose κ (encProd encBits encBits (evk, pk))
      guess := adversary.guess }
  have hfolded : folded.IsPPT encBits := by
    refine ⟨?_, hadversary.guess⟩
    have hc : IsPPTOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
        (fun p => folded.choose p.1 p.2) := by
      have hsub := hadversary.choose.on
      realize_ppt [folded]
    exact hc
  have hgame (bit : Bool) (κ : ℕ) :
      Encryption.publicKeyGame (samplePair κ) (encryptWithEvalKey F) adversary bit κ =
        Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded bit κ := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, samplePair, folded,
      encryptWithEvalKey, pmf_norm, Decoder.decode_enc, ↓reduceIte]
    pmf_swap
  have h₁ := hcomb _ (Encryption.isPPT_keyDistinguisher
    (isPPTOn_encryptWithEvalKey hd hq hη hU hE0 hE1) hadversary)
  have h₂ := F.uniformPK_advantage_negligible hd hq hη hcop henc folded hfolded
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.game extKeyGen (encryptWithEvalKey F) adversary false κ))
        (ProbComp.eval (Encryption.game extKeyGen (encryptWithEvalKey F) adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (extKeyGen κ)).map Prod.fst)
          (Encryption.keyDistinguisher (encryptWithEvalKey F) adversary κ))
        (distinguishingGame (samplePair κ)
          (Encryption.keyDistinguisher (encryptWithEvalKey F) adversary κ)) +
      Game.advantage
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded false κ)
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded true κ) := fun κ => by
    rw [Encryption.eval_game_eq_publicKeyGame, Encryption.eval_game_eq_publicKeyGame,
      ← hgame false κ, ← hgame true κ]
    exact Encryption.advantage_publicKeyGame_le _ _ _ _ κ
  negligible using hle

/-! ### 4. Shared Key-Switching Key Samplers and BFV/BGV `IND-CPA` -/

private def formatUniformKSK (d q ℓ : ℕ) (raw : List ℕ) : List Bool :=
  encList encBits ((List.range ℓ).map fun j =>
    ctWord d q ((raw.drop (2 * j * d)).take d) ((raw.drop ((2 * j + 1) * d)).take d))

private def formatKSK (d q η b ℓ : ℕ) (sRes payloadRes rawA : List ℕ)
    (eList : List (List ℕ)) : List Bool :=
  encList encBits ((List.range ℓ).map fun j =>
    let a := padResidues d q ((rawA.drop (j * d)).take d)
    let body := addResidues q (mulAddRes d q η a sRes (eList.getD j []))
      (scaleResidues q (powMod q 2 (j * b)) (padResidues d q payloadRes))
    ctWord d q a body)

private noncomputable def sampleUniformKSK (κ d q ℓ : ℕ) : ProbComp (List Bool) := do
  let raw ← OracleComp.replicate (2 * ℓ * d) (ProbComp.sampleModNat (κ + 2 * ℓ * d + q.size) q)
  return formatUniformKSK d q ℓ raw

private noncomputable def sampleKSK (κ d q η b ℓ : ℕ) (sampleE : ProbComp (List ℕ))
    (sRes payloadRes : List ℕ) : ProbComp (List Bool) := do
  let rawA ← OracleComp.replicate (ℓ * d) (ProbComp.sampleModNat (κ + ℓ * d + q.size) q)
  let eList ← OracleComp.replicate ℓ sampleE
  return formatKSK d q η b ℓ sRes payloadRes rawA eList

private theorem slice_ofFn_eq {n d : ℕ} {α : Type*} (f : Fin n → α) (offset : ℕ)
    (hoff : offset + d ≤ n) :
    ((List.ofFn f).drop offset).take d =
      List.ofFn fun i : Fin d => f ⟨offset + i.val, by omega⟩ := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp

private def flatToPolysEquiv (ℓ d q : ℕ) :
    (Fin (ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) Negacyclic.coeffsEquiv.symm))

private def flatToPairsEquiv (ℓ d q : ℕ) :
    (Fin (2 * ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr (Fin.castOrderIso (by ring)).toEquiv (Equiv.refl _)).trans
    ((flatToPolysEquiv (ℓ * 2) d q).trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans
          (Equiv.arrowCongr (Equiv.refl _) (piFinTwoEquiv fun _ => Negacyclic (ZMod q) d)))))

private theorem closeTo_sampleUniformKSK (κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (sampleUniformKSK κ d q ℓ))
      ((uniformKSK d q ℓ).map encodeKSK) (1 / 2 ^ κ) := by
  have h1 := ((ProbComp.closeTo_replicate_sampleModNat_add_size (2 * ℓ * d) κ q).symm).map
    (formatUniformKSK d q ℓ)
  convert h1 using 1
  · simp [sampleUniformKSK, pmf_norm]
  · unfold uniformKSK
    simp only [PMF.map_comp, Function.comp_def]
    symm
    relabel_uniform (flatToPairsEquiv ℓ d q)
    unfold formatUniformKSK encodeKSK
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjℓ : j < ℓ := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [slice_ofFn_eq _ (2 * j * d) (by nlinarith [Nat.succ_le_of_lt hjℓ]),
      slice_ofFn_eq _ ((2 * j + 1) * d) (by nlinarith [Nat.succ_le_of_lt hjℓ]), ← ctWord_eq]
    congr 1
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp [Nat.add_comm, Nat.mul_comm]
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp only [show (2 * j + 1) * d + i.val = i.val + d * (1 + 2 * j) by ring]
      simp

private theorem formatKSK_eq_encodeKSK_list {d q : ℕ} [NeZero q] (η b ℓ : ℕ)
    (s payload rawA : List ℕ) (eList : List (List ℕ)) :
    formatKSK d q η b ℓ s payload rawA eList =
      encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j =>
        let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        ⟨a, a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (η : ZMod q) • decodePolyResidues d q (eList.getD j.val [])⟩⟩ := by
  unfold formatKSK encodeKSK
  congr 1
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, padResidues_eq_polyResidues,
    mulAddRes_eq, scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod,
    addResidues_polyResidues, ← ctWord_eq]
  refine congrArg (ctWord d q _) (congrArg polyResidues (funext fun i => ?_))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_add, coeffs_smul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

private theorem formatKSK_eq_encodeKSK {d q : ℕ} [NeZero q] (η b ℓ : ℕ) (s payload : List ℕ)
    (v : Fin (ℓ * d) → ZMod q) (eList : List (List ℕ)) :
    formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val) eList =
      encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j =>
        let a := flatToPolysEquiv ℓ d q v j
        ⟨a, a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (eList.map fun x => (η : ZMod q) • decodePolyResidues d q x).getD j.val 0⟩⟩ := by
  unfold formatKSK encodeKSK
  congr 1
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjℓ : j < ℓ := by simpa using hj
  have hsl : padResidues d q (((List.ofFn fun i => (v i).val).drop (j * d)).take d) =
      polyResidues (flatToPolysEquiv ℓ d q v ⟨j, hjℓ⟩).coeffs := by
    rw [slice_ofFn_eq _ (j * d) (by nlinarith), padResidues_eq_polyResidues]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [decodePolyResidues, coeffs_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      i.isLt, ↓reduceDIte, Option.getD_some, ZMod.natCast_zmod_val, flatToPolysEquiv,
      Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.curry_apply]
    exact congrArg ZMod.val (congrArg v (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm,
      Nat.mul_comm])))
  have he : (η : ZMod q) • decodePolyResidues d q (eList.getD j []) =
      (eList.map fun x => (η : ZMod q) • decodePolyResidues d q x).getD j 0 := by
    cases h : eList[j]? <;> simp [List.getD_eq_getElem?_getD, h,
      show decodePolyResidues d q [] = 0 by ext; simp [decodePolyResidues]]
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [hsl]
  simp only [mulAddRes_eq, padResidues_eq_polyResidues, scaleResidues_polyResidues,
    powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod, addResidues_polyResidues, ← ctWord_eq, he]
  refine congrArg (ctWord d q _) (congrArg polyResidues (funext fun i => ?_))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_add, coeffs_smul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

private theorem closeTo_sampleKSK (κ d q η b ℓ : ℕ) [NeZero q] (sampleE : ProbComp (List ℕ))
    (s payload : List ℕ) :
    CloseTo (ProbComp.eval (sampleKSK κ d q η b ℓ sampleE s payload))
      ((kskLaw ℓ b (((ProbComp.eval sampleE).map (decodePolyResidues d q)).map
          ((η : ZMod q) • ·))
        (decodePolyResidues d q s) (decodePolyResidues d q payload)).map encodeKSK)
      (1 / 2 ^ κ) := by
  let sc : List ℕ → Negacyclic (ZMod q) d := fun x => (η : ZMod q) • decodePolyResidues d q x
  let eLaw := ((ProbComp.eval sampleE).map (decodePolyResidues d q)).map ((η : ZMod q) • ·)
  let sP := decodePolyResidues d q s
  let pP := decodePolyResidues d q payload
  let body (j : Fin ℓ) (a e : Negacyclic (ZMod q) d) := a * sP + (2 ^ (j.val * b) : ZMod q) • pP + e
  let mk (aP eP : Fin ℓ → Negacyclic (ZMod q) d) :=
    encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j => ⟨aP j, body j (aP j) (eP j)⟩⟩
  have hrep : (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map (List.map sc) =
      (PMF.pi fun _ : Fin ℓ => eLaw).map List.ofFn := by
    rw [← ProbComp.eval_map, ← OracleComp.replicate_map, ProbComp.eval_replicate, ProbComp.eval_map]
    simp only [eLaw, sc, PMF.map_comp, Function.comp_def]
  convert ((ProbComp.closeTo_replicate_sampleModNat_add_size (ℓ * d) κ q).symm).bind_left
    (fun rawA => (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map
      (formatKSK d q η b ℓ s payload rawA)) using 1
  · simp [sampleKSK, pmf_norm]
  · simp only [PMF.bind_map, Function.comp_def]
    have hinner (v : Fin (ℓ * d) → ZMod q) :
        (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map
          (formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val)) =
          (PMF.pi fun _ : Fin ℓ => eLaw).map (mk (flatToPolysEquiv ℓ d q v)) := by
      rw [show formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val) =
          (fun l : List (Negacyclic (ZMod q) d) =>
            mk (flatToPolysEquiv ℓ d q v) fun j => l.getD j.val 0) ∘ List.map sc from
          funext (formatKSK_eq_encodeKSK η b ℓ s payload v), ← PMF.map_comp, hrep, PMF.map_comp]
      simp [Function.comp_def, List.getD_eq_getElem?_getD]
    simp_rw [hinner]
    trans (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun aP =>
      (PMF.pi fun _ : Fin ℓ => eLaw).map (mk aP)
    · rw [kskLaw, PMF.map_comp, ← Cslib.Probability.PMF.pi_uniformOfFintype]
      have hpi := Cslib.Probability.PMF.pi_bind (fun _ : Fin ℓ =>
        PMF.uniformOfFintype (Negacyclic (ZMod q) d)) (fun j a => eLaw.map fun e => (a, body j a e))
      exact (congrArg (PMF.map _) hpi).trans (by
        simp only [Cslib.Probability.PMF.pi_map, PMF.map_bind, PMF.map_comp, Function.comp_def, mk])
    · rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (flatToPolysEquiv ℓ d q), PMF.bind_map]
      rfl

private theorem negacyclicMulResidues_sq {d q : ℕ} [NeZero q] (s : List ℕ) :
    decodePolyResidues d q (negacyclicMulResidues d q (padResidues d q s) (padResidues d q s)) =
      (decodePolyResidues d q s) ^ 2 := by
  rw [padResidues_eq_polyResidues]
  change decodePolyResidues d q (negacyclicMulResidues d q
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)) = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  exact Negacyclic.ext (funext fun i => by simp [decodePolyResidues, sq, coeffs_mul])

private theorem isPPTOn_sampleUniformKSK {d q ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ => sampleUniformKSK κ (d κ) (q κ) (ℓ κ)) := by
  have hs : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + 2 * ℓ κ * d κ + (q κ).size) (q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [sampleUniformKSK, formatUniformKSK, ctWord]

/-- BFV key generation returning `(encProd encBits encBits (rlk, pk), sk)` with unscaled
relinearization key `rlk` (`s^2 → s`) and public key `pk` (`η = 1`). -/
noncomputable def bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let aL ← OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ))
  let e ← F.sampleEPk κ
  let a := padResidues (F.d κ) (F.q κ) aL
  return (encProd encBits encBits (rlk, ctWord (F.d κ) (F.q κ) a
    (mulAddRes (F.d κ) (F.q κ) 1 a s e)), encList encNat s)

private theorem computableInPolyTime_formatKSK {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {s payload rawA : α → List ℕ} {eList : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hp : ComputableInPolyTime payload enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatKSK (d x) (q x) (η x) (b x) (ℓ x) (s x) (payload x) (rawA x) (eList x))
      enc encBits := by
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he
  realize_ppt [formatKSK, ctWord, mulAddRes]

private theorem isPPTOn_sampleKSK {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    {s payload : ℕ × List ℕ → List ℕ}
    (hs : ComputableInPolyTime s (encProd encUnary (encList encNat)) (encList encNat))
    (hp : ComputableInPolyTime payload (encProd encUnary (encList encNat)) (encList encNat)) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits (fun p =>
      sampleKSK p.1 (F.d p.1) (F.q p.1) (F.η p.1) (b p.1) (ℓ p.1) (F.sampleEPk p.1)
        (s p) (payload p)) := by
  have hs1 : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + ℓ κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have hfk := @computableInPolyTime_formatKSK
  realize_ppt [sampleKSK]

private theorem closeTo_samplePKWord (κ d q η : ℕ) [NeZero q] (sampleE : ProbComp (List ℕ))
    (s : List ℕ) :
    CloseTo
      (ProbComp.eval do
        let aL ← OracleComp.replicate d (ProbComp.sampleModNat (κ + d + q.size) q)
        let e ← sampleE
        let a := padResidues d q aL
        return ctWord d q a (mulAddRes d q η a s e))
      ((PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind fun a =>
        (ProbComp.eval sampleE).map fun e =>
          encodeCiphertext
            ⟨a, a * decodePolyResidues d q s + (η : ZMod q) • decodePolyResidues d q e⟩)
      (1 / 2 ^ κ) := by
  convert (ProbComp.closeTo_replicate_sampleModNat_add_size d κ q).symm.bind_left
    (fun aL => (ProbComp.eval sampleE).map fun e =>
      ctWord d q (padResidues d q aL) (mulAddRes d q η (padResidues d q aL) s e)) using 1
  · simp [pmf_norm, PMF.map]
  · simp only [PMF.bind_map, Function.comp_def, padResidues_eq_polyResidues, mulAddRes_eq]
    symm
    relabel_uniform Negacyclic.coeffsEquiv.symm
    refine congrArg _ (funext fun e => congrArg PMF.pure ?_)
    rw [ctWord_eq (ct := ⟨_, _⟩), show ∀ v : Fin d → ZMod q, decodePolyResidues d q
      (List.ofFn fun j => (v j).val) = Negacyclic.coeffsEquiv.symm v from fun v => by
        ext i
        simp [decodePolyResidues]]

/-- Joint `(epk, sk)` semantics of `bfvKeyGenWithRelin`: samples `s`, an unscaled relinearization
key `rlk` for `s * s` under `s` (encoded via `encodeKSK`), and a fresh `η = 1` public key
`encodeCiphertext (keyGenDet 1 sP aP eP)`, returning the framed pair `(rlk, pk)` together with
`encList encNat s`. -/
theorem eval_bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (rlk, pk), encList encNat s) := by
  unfold bfvKeyGenWithRelin sampleKSK
  simp only [pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun aL => congrArg _ (funext fun e => ?_)))))
  rw [formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [Nat.cast_one, one_smul, padResidues_eq_polyResidues, mulAddRes_eq, ← ctWord_eq,
    keyGenDet, sq]

/-- Extracting `(pk, sk)` from `bfvKeyGenWithRelin` yields the exact joint law of `F.keyGen κ`
whenever `F.η κ = 1`. -/
theorem bfvKeyGenWithRelin_map_pk_sk (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) (hη1 : F.η κ = 1) :
    (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  unfold bfvKeyGenWithRelin
  rw [F.eval_keyGen κ, hη1]
  simp only [pmf_norm, PMF.map, Decoder.decode_enc, PMF.bind_const, padResidues_eq_polyResidues,
    mulAddRes_eq, ← ctWord_eq, keyGenDet]
  pmf_swap

/-- `bfvKeyGenWithRelin` is uniform strict PPT for unary `d, ℓ`, binary `q, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bfvKeyGenWithRelin {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin F b ℓ) := by
  have hrlk := isPPTOn_sampleKSK (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hs2 : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [bfvKeyGenWithRelin, ctWord, mulAddRes]

/-- Conditional step deriving BFV `IND-CPA` with a public relinearization key (`F.η κ = 1`):
follows from `RLWE.BFV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfv_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (bfvKeyGenWithRelin F b ℓ) (encryptWithEvalKey F) := by
  have hη : ComputableInPolyTime F.η encUnary encNat :=
    (ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ)
  have hstat_evk : StatisticallyIndistinguishable
      (fun κ => ProbComp.eval (sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)))
      (fun κ => (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK) :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      simpa using closeTo_sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)⟩
  have hstat_real : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map Prod.fst)
      (BFV.circularRealEnsemble F.d F.q b ℓ F.secretLaw F.pkErrorLaw) := by
    refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
      have := negligible_one_div_two_pow
      negligible, fun κ => ?_⟩
    unfold bfvKeyGenWithRelin BFV.circularRealEnsemble Family.secretLaw Family.pkErrorLaw
      Family.rankOneLaw
    simp only [pmf_norm, Function.comp_def]
    refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + 1 / 2 ^ κ) _ fun s _ => ?_).mono
      (by push_cast; simp)
    have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s
      (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
        (padResidues (F.d κ) (F.q κ) s))
    rw [negacyclicMulResidues_sq, Nat.cast_one, show ((1 : ZMod (F.q κ)) • ·) = id from
      funext (one_smul _), PMF.map_id] at hrlk
    have hmid := hrlk.bind fun rlk _ =>
      (closeTo_samplePKWord κ (F.d κ) (F.q κ) 1 (F.sampleEPk κ) s).map
        fun pk => encProd encBits encBits (rlk, pk)
    convert hmid using 1
    · simp [pmf_norm, PMF.map]
    · simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine congrArg _ (funext fun rlk => ?_)
      relabel_uniform (matPolyEquiv (F.d κ) (F.q κ)).symm
      refine congrArg _ (funext fun e => congrArg PMF.pure ?_)
      rw [BFV.encodeRelinAndSample]
      refine congrArg (encProd encBits encBits) (Prod.ext rfl ?_)
      rw [encodeCiphertext]
      refine congrArg ModuleLWE.encodeSample (Prod.ext rfl (funext fun i => ?_))
      rw [Fin.eq_zero i]
      dsimp only
      rw [show ∀ A, ModuleLWE.sample A
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs) 0 =
        (ofCoeffs (ModuleLWE.sample A _ _ 0)).coeffs from fun _ => rfl, ofCoeffs_sample_one]
      simp only [Nat.cast_one, one_smul]
      rfl
  have hideal : BFV.circularIdealEnsemble F.d F.q ℓ =
      (fun κ => ((uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)) := funext fun κ => by
    simp [BFV.circularIdealEnsemble, BFV.encodeRelinAndSample, ModuleLWE.uniformEnsemble,
      PMF.map, pmf_norm]
  exact indCPAOf_withEvalKey_of_keyIndistinguishable (bfvKeyGenWithRelin F b ℓ) _ _
    (isPPTOn_sampleUniformKSK hd hq hℓ) hstat_evk
    (hstat_real.computationallyIndistinguishable.trans (hideal ▸ hcirc))
    hd hq hη hU hE0 hE1 (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) henc

/-- BGV key generation returning `(encProd (encProd encBits encBits) encBits ((rlk, autk), pk), sk)`
with `η`-scaled relinearization key `rlk` (`s^2 → s`), substitution key `autk` (`τ_k(s) → s`), and
public key `pk`. -/
noncomputable def bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let sAut := galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let autk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sAut
  let aL ← OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ))
  let e ← F.sampleEPk κ
  let a := padResidues (F.d κ) (F.q κ) aL
  return (encProd (encProd encBits encBits) encBits ((rlk, autk),
    ctWord (F.d κ) (F.q κ) a (mulAddRes (F.d κ) (F.q κ) (F.η κ) a s e)), encList encNat s)

/-- Joint `(epk, sk)` semantics of `bgvKeyGenWithEvalKeys`: samples `s`, an `η`-scaled
relinearization key `rlk` for `s * s`, an `η`-scaled substitution key `autk` for
`galoisAutomorph (k κ) hk_odd s`, and a fresh public key `encodeCiphertext (keyGenDet η sP aP eP)`,
returning the framed pair `((rlk, autk), pk)` together with `encList encNat s`. -/
theorem eval_bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) (hk_odd : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA1 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA1.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + (η : ZMod q) • ej⟩⟩
      let rawA2 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAut ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let autk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA2.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eAut.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • galoisAutomorph (k κ) hk_odd sP +
          (η : ZMod q) • ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet η sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd (encProd encBits encBits) encBits ((rlk, autk), pk), encList encNat s) := by
  unfold bgvKeyGenWithEvalKeys sampleKSK
  simp only [pmf_norm]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA1 =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun rawA2 =>
      congrArg _ (funext fun eAut => congrArg _ (funext fun aL =>
        congrArg _ (funext fun e => ?_)))))))
  rw [formatKSK_eq_encodeKSK_list, formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) hk_odd,
    decodePolyResidues_polyResidues, mulAddRes_eq, ← ctWord_eq, keyGenDet, sq]

/-- Extracting `(pk, sk)` from `bgvKeyGenWithEvalKeys` yields the exact joint law of
`F.keyGen κ`. -/
theorem bgvKeyGenWithEvalKeys_map_pk_sk (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  have hdec (u v w : List Bool) :
      ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encProd (encProd encBits encBits) encBits ((u, v), w))).2 = w := by
    change ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encProd encBits encBits (encProd encBits encBits (u, v), w))).2 = w
    simp only [Decoder.decode_enc]
  unfold bgvKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, PMF.map, hdec, PMF.bind_const, padResidues_eq_polyResidues, mulAddRes_eq,
    ← ctWord_eq, keyGenDet]
  pmf_swap

/-- `bgvKeyGenWithEvalKeys` is uniform strict PPT for unary `d, ℓ, k`, binary `q, η, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bgvKeyGenWithEvalKeys {F : Family} {b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys F b ℓ k) := by
  have hrlk := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have haut := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => galoisAutomorphResidues (F.d p.1) (F.q p.1) (k p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hs2 : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [bgvKeyGenWithEvalKeys, ctWord, mulAddRes]

private def bgvEvalKeyPairEquiv (d q ℓ : ℕ) :
    (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) ×
      (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) ≃ BGV.EvalKeyPair d q ℓ where
  toFun p := ⟨⟨fun j => ⟨(p.1 j).1, (p.1 j).2⟩⟩, ⟨fun j => ⟨(p.2 j).1, (p.2 j).2⟩⟩⟩
  invFun e := (fun j => ((e.rlk.entries j).mask, (e.rlk.entries j).body),
    fun j => ((e.autk.entries j).mask, (e.autk.entries j).body))
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨⟨_⟩, ⟨_⟩⟩ => rfl

private theorem statInd_bgvIdealPair (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    StatisticallyIndistinguishable
      (fun κ => ProbComp.eval do
        let rlk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        let autk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        return encProd encBits encBits (rlk, autk))
      (fun κ => (PMF.uniformOfFintype (BGV.EvalKeyPair (d κ) (q κ) (ℓ κ))).map fun evk =>
        encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  have hc := (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).bind fun rlk _ =>
    (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).map (fun a => encProd encBits encBits (rlk, a))
  convert hc.mono (δ := ↑((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0))) (by push_cast; simp) using 1
  · simp [pmf_norm]
  · symm
    let e := bgvEvalKeyPairEquiv (d κ) (q κ) (ℓ κ)
    trans (PMF.uniformOfFintype _).map fun p =>
      encProd encBits encBits (encodeKSK (e p).rlk, encodeKSK (e p).autk)
    · rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
      simp [uniformKSK, e, bgvEvalKeyPairEquiv, pmf_norm]
    · relabel_uniform e

private theorem statInd_bgvReal (F : Family) (b ℓ k : ℕ → ℕ) (hk_odd : ∀ κ, Odd (k κ)) :
    StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map Prod.fst)
      (BGV.evalKeyEncodedEnsemble F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw
        (fun _ => 0)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ), by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  unfold bgvKeyGenWithEvalKeys BGV.evalKeyEncodedEnsemble BGV.withEvalKeysLaw BGV.encryptLaw
    Family.secretLaw Family.pkErrorLaw Family.rankOneLaw
  simp only [pmf_norm, Function.comp_def]
  refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ)) _ fun s _ => ?_).mono
    (by push_cast; simp)
  have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
      (padResidues (F.d κ) (F.q κ) s))
  rw [negacyclicMulResidues_sq] at hrlk
  have haut := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) (padResidues (F.d κ) (F.q κ) s))
  rw [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ),
    decodePolyResidues_polyResidues] at haut
  convert hrlk.bind (fun rlk _ => haut.bind fun autk _ =>
    (closeTo_samplePKWord κ (F.d κ) (F.q κ) (F.η κ) (F.sampleEPk κ) s).map fun pk =>
      encProd (encProd encBits encBits) encBits ((rlk, autk), pk)) using 1
  · simp only [pmf_norm, padResidues_eq_polyResidues,
      galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ)]
  · simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, BGV.encodeEvalAndSample,
      BGV.encryptMod, show centerLiftPoly (0 : Negacyclic (ZMod (F.η κ)) (F.d κ)) = 0 by
        ext; simp [centerLiftPoly], map_zero, add_zero]
    rfl

/-- Conditional step deriving BGV `IND-CPA` with public relinearization and substitution keys:
follows from `RLWE.BGV.CircularSecure` (post-processed via `BGV.evalKeyScaleShiftWord` at `m = 0`),
`Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgv_indCPAOf_withEvalKeys_of_circularSecure {F : Family} {b ℓ k : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (bgvKeyGenWithEvalKeys F b ℓ k) (encryptWithEvalKey F) := by
  let samplePair (κ : ℕ) : ProbComp (List Bool) := do
    let rlk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    let autk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    return encProd encBits encBits (rlk, autk)
  let idealPair (κ : ℕ) : PMF (List Bool) :=
    (PMF.uniformOfFintype (BGV.EvalKeyPair (F.d κ) (F.q κ) (ℓ κ))).map fun evk =>
      encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)
  have hsample_ppt : IsPPTOn encUnary encBits samplePair := by
    have hu := isPPTOn_sampleUniformKSK hd hq hℓ
    realize_ppt [samplePair]
  let mc0 (κ : ℕ) := coeffResidues (castPoly (q := F.q κ)
    (centerLiftPoly (0 : Negacyclic (ZMod (F.η κ)) (F.d κ))))
  have hmc0_ppt : ComputableInPolyTime mc0 encUnary (encList encNat) :=
    (by realize_ppt : ComputableInPolyTime (fun κ => List.replicate (F.d κ) 0) encUnary
      (encList encNat)).of_enc_eq fun κ => congrArg (encList encNat) (List.ext_getElem
        (by simp [mc0, coeffResidues]) fun _ _ _ => by
          simp [mc0, coeffResidues, centerLiftPoly, flattenPolyVec, Fin.modNat])
  refine indCPAOf_withEvalKey_of_keyIndistinguishable (bgvKeyGenWithEvalKeys F b ℓ k)
    idealPair samplePair
    hsample_ppt (statInd_bgvIdealPair F.d F.q ℓ)
    ((statInd_bgvReal F b ℓ k hk_odd).computationallyIndistinguishable.trans ?_)
    hd hq hη hU hE0 hE1 hcop henc
  convert hcirc.map (f := fun κ w => BGV.evalKeyScaleShiftWord (F.q κ) (F.η κ) (mc0 κ) w)
    (BGV.computableInPolyTime_evalKeyScaleShiftWord hq hη hmc0_ppt) using 1
  · exact funext fun κ => (BGV.circularRealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η b ℓ k
      hk_odd F.secretLaw F.pkErrorLaw (fun _ => 0) κ (hcop κ)).symm
  · exact funext fun κ => by
      rw [BGV.circularIdealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η ℓ (fun _ => 0) κ
        (hcop κ)]
      simp [BGV.circularIdealEnsemble, BGV.encodeEvalAndSample, idealPair,
        ModuleLWE.uniformEnsemble, PMF.map, pmf_norm, Cslib.Encoding.encProd]

/-! ### 5. Inline Witnesses -/

-- Witness 1 (joint-satisfiability instantiation, via `*_eq` and `*_decrypt_encryptDet`, not an
-- independent numeric evaluation): word-level round-trip of `bfvDecryptWord` and `bgvDecryptWord`
-- at `d = 2, t = 3, q = 97` with nonzero secret `s = ![1, 2]` and message `m = ![2, 1]`.
private example :
    let s : Negacyclic (ZMod 97) 2 := ofCoeffs ![1, 2]
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let a : Negacyclic (ZMod 97) 2 := ofCoeffs ![5, 7]
    let ctBfv := encryptDet 1 (keyGenDet 1 s a 1) 1 1 1
      (castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift m))
    let ctBgv := encryptDet 3 (keyGenDet 3 s a 1) 1 1 1 (castPoly (centerLiftPoly m))
    bfvDecryptWord 2 3 97 (encList encNat [1, 2]) (encodeCiphertext ctBfv) =
      encList encNat (coeffResidues m) ∧
    bgvDecryptWord 2 3 97 (encList encNat [1, 2]) (encodeCiphertext ctBgv) =
      encList encNat (coeffResidues m) := by
  intro s m a ctBfv ctBgv
  have hs : decodePolyResidues 2 97 [1, 2] = castPoly (ofCoeffs ![1, 2]) := by
    ext i
    fin_cases i <;> decide
  have hs' : s = castPoly (ofCoeffs ![1, 2]) := by
    ext i
    fin_cases i <;> decide
  have hone : (1 : Negacyclic (ZMod 97) 2) = castPoly 1 := by simp
  have h1 : ∀ i : Fin 2, |(1 : Negacyclic ℤ 2).coeffs i| ≤ (1 : ℕ) := fun i => by
    fin_cases i <;> decide
  have hs_bd : ∀ i : Fin 2, |(ofCoeffs ![1, 2] : Negacyclic ℤ 2).coeffs i| ≤ (2 : ℕ) := fun i => by
    fin_cases i <;> decide
  rw [bfvDecryptWord_eq, bgvDecryptWord_eq, hs]
  dsimp only [ctBfv, ctBgv]
  rw [hs', hone]
  exact ⟨congrArg (encList encNat) (congrArg coeffResidues
      (bfv_decrypt_encryptDet _ 1 1 1 1 a m hs_bd h1 h1 h1 h1 (by decide))),
    congrArg (encList encNat) (congrArg coeffResidues
      (bgv_decrypt_encryptDet _ 1 1 1 1 a m hs_bd h1 h1 h1 h1 (by decide)))⟩

private noncomputable def witConstFamily (ηVal : ℕ) (e1Val : List ℕ) : Family where
  d _ := 2
  q _ := 97
  η _ := ηVal
  sampleS _ := pure [1, 0]
  sampleEPk _ := pure [1, 0]
  sampleU _ := pure [1, 0]
  sampleE0 _ := pure [1, 0]
  sampleE1 _ := pure e1Val

-- Witness 2a: Non-vacuity of `succProbability_bfvDecryptErrorGame_le` and
-- `succProbability_bgvDecryptErrorGame_le` giving failure probability `0 < 1` at `d = 2, t = 3,
-- q = 97` with bounded nonzero constant samplers (`B = 1`).
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![2, 1]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 97)
      ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))
    let msgBgv := encList encNat (coeffResidues (castPoly (q := 97) (centerLiftPoly m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (pkDecryptErrorGame (witConstFamily 1 [1, 0])
      (fun _ => bfvDecryptWord 2 3 97) (fun _ => msgBfv) (fun _ => exp) 0) < 1 ∧
    Game.succProbability (pkDecryptErrorGame (witConstFamily 3 [1, 0])
      (fun _ => bgvDecryptWord 2 3 97) (fun _ => msgBgv) (fun _ => exp) 0) < 1 := by
  intro m msgBfv msgBgv exp
  have h0_eq : exceedsBoundRes 2 97 1 [1, 0] = false := by decide
  have h0 : Game.succProbability ((ProbComp.eval (pure [1, 0])).map (exceedsBoundRes 2 97 1)) ≤ 0 :=
    by simp [h0_eq, pmf_norm, Game.succProbability]
  refine ⟨?_, ?_⟩
  · exact (succProbability_bfvDecryptErrorGame_le (witConstFamily 1 [1, 0]) (fun _ => 3)
      (fun _ => m) 0 1 1 1 1 rfl (by decide) 0 0 0 0 0 h0 h0 h0 h0 h0).trans_lt (by norm_num)
  · exact (succProbability_bgvDecryptErrorGame_le (witConstFamily 3 [1, 0]) (fun _ => 3)
      (fun _ => m) 0 1 1 1 1 rfl (by decide) 0 0 0 0 0 h0 h0 h0 h0 h0).trans_lt (by norm_num)

-- Witness 2b (checked negative witness for `pkDecryptErrorGame`): large constant error
-- `e₁ = [30, 0]` corrupts BFV decryption at `d = 2, t = 3, q = 97`, making `pkDecryptErrorGame`
-- succeed with probability `1`.
private example :
    let m : Negacyclic (ZMod 3) 2 := ofCoeffs ![0, 0]
    let msgBfv := encList encNat (coeffResidues (castPoly (q := 97)
      ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))
    let exp := encList encNat (coeffResidues m)
    Game.succProbability (pkDecryptErrorGame (witConstFamily 1 [30, 0])
      (fun _ => bfvDecryptWord 2 3 97) (fun _ => msgBfv) (fun _ => exp) 0) = 1 := by
  intro m msgBfv exp
  have hneq (aL : List ℕ) :
      bfvDecryptWord 2 3 97 (encList encNat [1, 0])
        (encodeCiphertext (encryptDet 1
          (keyGenDet 1 (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 aL)
            (decodePolyResidues 2 97 [1, 0]))
          (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 [1, 0])
          (decodePolyResidues 2 97 [30, 0])
          (decodePolyResidues 2 97 (coeffResidues (castPoly (q := 97)
            ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))))) ≠ exp := by
    rw [bfvDecryptWord_eq, decodePolyResidues_coeffResidues]
    intro heq
    have hlist := (encList encNat).injective heq
    have h0 := congrArg (fun l => l.getD 0 0) hlist
    simp only [coeffResidues_eq_polyResidues, polyResidues, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, Nat.zero_lt_two, ↓reduceDIte, Option.getD_some, BFV.decrypt,
      phase_encryptDet_keyGenDet, Nat.cast_one, one_smul] at h0
    have hph : (decodePolyResidues 2 97 [1, 0] * decodePolyResidues 2 97 [1, 0] +
        decodePolyResidues 2 97 [30, 0] -
        decodePolyResidues 2 97 [1, 0] * decodePolyResidues 2 97 [1, 0] +
        castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)).coeffs ⟨0, by omega⟩ =
        (30 : ZMod 97) := by
      have hpl : BFV.plainLift m = 0 := by
        ext i
        fin_cases i <;> rfl
      simp [hpl, decodePolyResidues]
    rw [hph] at h0
    have hsw : ZMod.modulusSwitch 3 (30 : ZMod 97) = 1 := by
      rw [show (30 : ZMod 97) = ((30 : ℤ) : ZMod 97) by rfl, ZMod.modulusSwitch_intCast (by decide),
        show round (((3 : ℕ) : ℚ) / (97 : ℕ) * (30 : ℤ)) = 1 by
          rw [round_eq]
          norm_num]
      rfl
    rw [hsw] at h0
    revert h0
    decide
  rw [show pkDecryptErrorGame (witConstFamily 1 [30, 0]) (fun _ => bfvDecryptWord 2 3 97)
      (fun _ => msgBfv) (fun _ => exp) 0 = PMF.pure true by
    simp only [pkDecryptErrorGame, pmf_norm, Family.eval_keyGen, Family.eval_encrypt,
      witConstFamily]
    have hdec : (Decoder.list Decoder.nat).decode msgBfv =
        coeffResidues (castPoly (q := 97) ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)) :=
      Decoder.decode_enc _ _
    simp only [hdec, show ∀ aL, decide (bfvDecryptWord 2 3 97 (encList encNat [1, 0])
      (encodeCiphertext (encryptDet 1
        (keyGenDet 1 (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 aL)
          (decodePolyResidues 2 97 [1, 0]))
        (decodePolyResidues 2 97 [1, 0]) (decodePolyResidues 2 97 [1, 0])
        (decodePolyResidues 2 97 [30, 0])
        (decodePolyResidues 2 97 (coeffResidues (castPoly (q := 97)
          ((BFV.delta 97 3 : ℤ) • BFV.plainLift m)))))) ≠ exp) = true from
      fun aL => decide_eq_true (hneq aL), PMF.bind_const]]
  simp [Game.succProbability]

private noncomputable def witParamFamily (ηVal : ℕ) : Family where
  d κ := κ + 1
  q κ := 6 * κ + 5
  η _ := ηVal
  sampleS κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleEPk κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleU κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleE0 κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleE1 κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)

-- Witness 3 (closed instantiation of all PPT entrypoints): concrete `PublicKey.Family` instances at
-- `d κ = κ + 1`, `q κ = 6 * κ + 5`, `b κ = 1`, `ℓ κ = κ + 2`, `k κ = 3` (an odd substitution,
-- invertible/Galois when `3 ∤ d κ`) for both BFV (`η = 1`) and BGV (`η = t = 3`), directly
-- discharging `computableInPolyTime_{bfv,bgv}DecryptWord`, `isPPTOn_encryptWithEvalKey`,
-- `isPPTOn_bfvKeyGenWithRelin`, and `isPPTOn_bgvKeyGenWithEvalKeys`.
private example :
    let Fbfv := witParamFamily 1
    let Fbgv := witParamFamily 3
    let t : ℕ → ℕ := fun _ => 3
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun κ => κ + 2
    let k : ℕ → ℕ := fun _ => 3
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bfvDecryptWord (Fbfv.d p.1) (t p.1) (Fbfv.q p.1) p.2.1 p.2.2) (encKeyedInput encBits)
      encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool =>
      bgvDecryptWord (Fbgv.d p.1) (t p.1) (Fbgv.q p.1) p.2.1 p.2.2) (encKeyedInput encBits)
      encBits ∧
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, epk, msg⟩ =>
      encryptWithEvalKey Fbgv κ epk msg) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin Fbfv b ℓ) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys Fbgv b ℓ k) ∧
    (∀ κ, Odd (k κ)) ∧ (∀ κ, Nat.Coprime (Fbgv.η κ) (Fbgv.q κ)) := by
  intro Fbfv Fbgv t b ℓ k
  have hd : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by realize_ppt
  have hq : ComputableInPolyTime (fun κ => 6 * κ + 5) encUnary encNat := by realize_ppt
  have h1 : ComputableInPolyTime b encUnary encNat := ComputableInPolyTime.const 1
  have h3 : ComputableInPolyTime t encUnary encNat := ComputableInPolyTime.const 3
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := by realize_ppt
  have hk : ComputableInPolyTime k encUnary encUnary := by realize_ppt
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hs : IsPPTOn encUnary (encList encNat)
      (fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)) := by realize_ppt
  refine ⟨computableInPolyTime_bfvDecryptWord hd h3 hq,
    computableInPolyTime_bgvDecryptWord hd h3 hq,
    isPPTOn_encryptWithEvalKey hd hq h3 hs hs hs,
    isPPTOn_bfvKeyGenWithRelin hd hq h1 hℓ hs hs,
    isPPTOn_bgvKeyGenWithEvalKeys hd hq h3 h1 hℓ hk hs hs,
    fun _ => ⟨1, rfl⟩, fun κ => ?_⟩
  dsimp only [Fbgv, witParamFamily]
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one,
    show 6 * κ + 5 = 3 * (2 * κ + 1) + 2 by omega, Nat.gcd_mul_left_add_left]
  decide

end Cslib.Crypto.RLWE.PublicKey
