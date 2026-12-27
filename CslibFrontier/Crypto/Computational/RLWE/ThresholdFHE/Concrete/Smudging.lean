/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Game

import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Smudging, Uniform Multi-Ciphertext Bounds, and Tightness for Threshold RLWE FHE

Provides concrete `ℝ≥0` polynomial noise-smudging bounds (`smudgingError`), exact `< 1` regime
criteria (`mul_smudgingError_lt_one_iff`), uniform `Q`-ciphertext `smudgingError` simulation
corollaries over the shared-key transcript laws in
`CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`, 1D exact smudging tightness, and
`B_sm = 0` exact `Game.advantage = 1` sharpness witnesses.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.smudgingError`: concrete `ℝ≥0` polynomial smudging error
  `(d * B_e) / (2 * B_sm + 1)` (with real cast `coe_smudgingError`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.mul_smudgingError_lt_one_iff`: exact `< 1` composition criterion
  `Q * (d * B_e) < 2 * B_sm + 1`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_closeTo`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_closeTo`: uniform `Q * smudgingError d B_e B_sm`
  corollaries of `partialDecrypt_multi_closeTo` and `replicated_partialDecrypt_multi_closeTo` from
  `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_closeTo_smudgingError`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiShamir_closeTo_smudgingError`: heterogeneous `ℝ≥0`
  `smudgingError`-sum corollaries of `partialDecrypt_multi_closeTo` and
  `Cslib.Crypto.RLWE.ThresholdFHE.multiShamir_closeTo`.
* `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_of_le`,
  `Cslib.Crypto.RLWE.ThresholdFHE.polySmudging_advantage_eq_one_of_ge`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiAdditive_zeroSmudging_advantage_eq_one`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiReplicated_zeroSmudging_advantage_eq_one`: 1D exact
  tightness and `advantage = 1` breaks.
* `Cslib.Crypto.RLWE.ThresholdFHE.bgvPhase_partialDecrypt_multi_closeTo`: circuit-agnostic
  `Q`-query additive `n`-of-`n` smudging simulation for arbitrary BGV lifted-phase invariants.

## Scope

Covers static, non-adaptive, passive (honest-but-curious) transcripts for fixed ciphertexts `cts`,
authorized coalition `S`, and unauthorized coalition `C`. The underlying `Q`-ciphertext transcript
laws (`multiAdditiveReal`, `multiAdditiveSim`, `multiReplicatedReal`, `multiReplicatedSim`) and
heterogeneous sum bounds (`partialDecrypt_multi_closeTo`, `replicated_partialDecrypt_multi_closeTo`)
live in `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Simulation` (and the Shamir laws and
`multiShamir_closeTo` in `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Shamir`), where the
ideal simulators are `noncomputable` `PMF`s with no PPT efficiency witness, `cts` and coalitions are
fixed non-adaptively, and real transcripts sample fresh uniform shares of `s`. `smudgingError`, the
`smudgingError` corollaries, and the tightness / `B_sm = 0` witnesses are original formalization
infrastructure building on the cited papers; primary PDFs were not locally inspected for internal
theorem or section locators, and no `CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [M. Ito, A. Saito, and T. Nishizeki, *Multiple Assignment Scheme for Sharing
  Secret*][ItoSaitoNishizeki1993], Journal of Cryptology 1993.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Concrete `ℝ≥0` Smudging Bounds, Multi-Ciphertext Composition, and Tightness -/

/-- Concrete `ℝ≥0` polynomial noise-smudging error `(d * B_e) / (2 * B_sm + 1)`. -/
@[expose] noncomputable def smudgingError (d B_e B_sm : ℕ) : ℝ≥0 :=
  ((d * B_e : ℕ) : ℝ≥0) / ((2 * B_sm + 1 : ℕ) : ℝ≥0)

/-- Real-valued form of `smudgingError d B_e B_sm`. -/
theorem coe_smudgingError (d B_e B_sm : ℕ) :
    (smudgingError d B_e B_sm : ℝ) = ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  simp [smudgingError]

/-- Exact `< 1` regime criterion for `Q`-ciphertext smudging composition `Q * smudgingError`. -/
theorem mul_smudgingError_lt_one_iff (Q d B_e B_sm : ℕ) :
    (Q : ℝ≥0) * smudgingError d B_e B_sm < 1 ↔ Q * (d * B_e) < 2 * B_sm + 1 := by
  have hden : (0 : ℝ≥0) < ((2 * B_sm + 1 : ℕ) : ℝ≥0) := by positivity
  rw [smudgingError, ← mul_div_assoc, div_lt_one hden, ← Nat.cast_mul, Nat.cast_lt]

/-! #### Uniform Multi-Ciphertext (`Q`-Query) `smudgingError` Corollaries -/

private theorem sum_const_smudgingError (Q d B_e B_sm : ℕ) :
    (∑ _ : Fin Q, ENNReal.ofReal ((d : ℝ) * (B_e : ℝ) / (2 * (B_sm : ℝ) + 1))) =
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) := by
  simp only [← coe_smudgingError, ENNReal.ofReal_coe_nnreal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- Uniform `Q`-ciphertext shared-key additive simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiAdditive_closeTo {d q n Q B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  (partialDecrypt_multi_closeTo (B_sm := B_sm) scale s cts targets errs (fun _ => B_e)
    hphase he C hC).mono (sum_const_smudgingError Q d B_e B_sm).le

/-- Heterogeneous `Q`-ciphertext shared-key additive simulation in `ℝ≥0` `smudgingError` form:
`CloseTo` distance is at most `∑ k : Fin Q, smudgingError d (B_e k) B_sm`. -/
theorem multiAdditive_closeTo_smudgingError {d q n Q B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (∑ k : Fin Q, smudgingError d (B_e k) B_sm : ℝ≥0) := by
  refine (partialDecrypt_multi_closeTo (B_sm := B_sm) scale s cts targets errs B_e
    hphase he C hC).mono ?_
  simp only [← coe_smudgingError, ENNReal.ofReal_coe_nnreal]
  have hsum : (∑ x : Fin Q, (smudgingError d (B_e x) B_sm : ℝ≥0∞)) =
      ((∑ k : Fin Q, smudgingError d (B_e k) B_sm : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  exact hsum.le

/-- Heterogeneous `Q`-ciphertext shared-key Shamir simulation in `ℝ≥0` `smudgingError` form:
`CloseTo` distance is at most
`∑ k : Fin Q, smudgingError ((S \ C).card * d * n.factorial ^ 2) (B_e k) B_sm`. -/
theorem multiShamir_closeTo_smudgingError {d q k n Q B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (targets : Fin Q → Negacyclic (ZMod q) d) (errs : Fin Q → Negacyclic ℤ d)
    (B_e : Fin Q → ℕ) (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ∀ cIdx : Fin Q, (cts cIdx).phase s = targets cIdx + castPoly (scale • errs cIdx))
    (herr : ∀ cIdx : Fin Q, ∀ j : Fin d, |(errs cIdx).coeffs j| ≤ (B_e cIdx : ℤ)) :
    CloseTo (multiShamirReal hkn hnq scale B_sm s cts S C)
      (multiShamirSim hkn hnq scale B_sm cts targets S C L hCL)
      (∑ cIdx : Fin Q, smudgingError ((S \ C).card * d * Nat.factorial n ^ 2) (B_e cIdx) B_sm :
        ℝ≥0) := by
  refine (multiShamir_closeTo hkn hnq scale B_sm s cts targets errs B_e S C L hCL hL
    hphase herr).mono ?_
  have hsum : (∑ cIdx : Fin Q,
      (((((S \ C).card * d * Nat.factorial n ^ 2 * B_e cIdx : ℕ) : ℝ≥0) /
        (2 * (B_sm : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞)) =
      ((∑ cIdx : Fin Q, smudgingError ((S \ C).card * d * Nat.factorial n ^ 2) (B_e cIdx) B_sm :
        ℝ≥0) : ℝ≥0∞) := by
    simp only [smudgingError]
    push_cast
    rfl
  exact hsum.le

/-- Uniform `Q`-ciphertext shared-key replicated-SS simulation: `CloseTo` distance is at most
`Q * smudgingError d B_e B_sm`. -/
theorem multiReplicated_closeTo {Party : Type*} [Fintype Party] [DecidableEq Party]
    {d q Q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS scale B_sm s cts C)
      (multiReplicatedSim A S hS scale B_sm cts targets C hC)
      (((Q : ℝ≥0) * smudgingError d B_e B_sm : ℝ≥0) : ℝ≥0∞) :=
  (replicated_partialDecrypt_multi_closeTo (B_sm := B_sm) A hempty S hS scale s cts targets
    errs (fun _ => B_e) hphase he C hC).mono (sum_const_smudgingError Q d B_e B_sm).le

/-- Unconditional `Q`-query additive `n`-of-`n` smudging simulation for arbitrary BGV ciphertexts
satisfying the lifted-phase invariant (valid for all `t : ℕ`, including `t = 0`). The ideal
simulator `multiAdditiveSim` is `noncomputable`, `cts` is fixed, and `multiAdditiveReal` samples
fresh uniform `ZMod q` shares of `s`. -/
theorem bgvPhase_partialDecrypt_multi_closeTo {d t q n Q B_v B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (m : Fin Q → Negacyclic (ZMod t) d)
    (hph_in : Q ≠ 0 → d ≠ 0 → ∀ cIdx : Fin Q, ∃ v : Negacyclic ℤ d,
      (cts cIdx).phase s = castPoly v ∧ castPoly (q := t) v = m cIdx ∧
      ∀ k : Fin d, |v.coeffs k| ≤ (B_v : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal (t : ℤ) B_sm s cts C)
      (multiAdditiveSim (t : ℤ) B_sm cts
        (fun cIdx => castPoly (q := q) (centerLiftPoly (m cIdx))) C hC)
      ((Q : ℝ≥0) * smudgingError d ((B_v + t / 2) / t) B_sm) := by
  obtain ⟨errs, hphase, herr⟩ := bgvPhase_exists_scaled_errs s cts m hph_in
  exact multiAdditive_closeTo (t : ℤ) s cts _ errs hphase herr C hC

/-! #### Exact 1D Smudging Tightness and `≥ 1` Regime Break -/

private theorem polySmudging_1d_advantage (B_e B_sm : ℕ) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    let N := 2 * B_sm + 1
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) =
      (((Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card : ℕ) : ℝ≥0) / (N : ℝ≥0) := by
  intro e test N
  have : NeZero N := ⟨by positivity⟩
  have hunsh : (polyUniformPMF 1 B_sm).map test = PMF.pure false :=
    (PMF.bind_pure_comp test _).symm.trans (Probability.PMF.bind_eq_pure_of_forall_mem_support
      fun p hp => by
        simp [test, not_lt.mpr (abs_le.mp ((mem_support_polyUniformPMF 1 B_sm p).mp hp 0)).2])
  have hlaw : ((polyUniformPMF 1 B_sm).map (· + e)).map test =
      (PMF.uniformOfFintype (ZMod N)).map fun x => decide (N ≤ x.val + B_e) := by
    simp only [polyUniformPMF, sampleBox, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    relabel_uniform (Equiv.funUnique (Fin 1) (ZMod N)) with x
    simp only [Function.comp_apply, Equiv.funUnique_apply, Fin.default_eq_zero,
      Negacyclic.coeffs_add, Pi.add_apply, e, test]
    congr 1
    exact propext (by omega)
  classical
  rw [hunsh, Game.advantage_pure_false_left, hlaw, Game.succProbability,
    PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, ZMod.card]
  simp [Set.mem_ofPred_eq, ENNReal.toNNReal_mul, div_eq_mul_inv, mul_comm]

/-- Exact 1D tightness of polynomial noise smudging: for `d = 1` and `B_e ≤ 2 * B_sm + 1`, the
threshold test `p.coeffs 0 > B_sm` achieves exact `Game.advantage = smudgingError 1 B_e B_sm`. -/
theorem polySmudging_advantage_eq_of_le {B_e B_sm : ℕ} (hle : B_e ≤ 2 * B_sm + 1) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) =
      smudgingError 1 B_e B_sm := by
  intro e test
  set N := 2 * B_sm + 1
  have : NeZero N := ⟨by positivity⟩
  have hcard : (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).card = B_e := by
    rw [← Finset.card_image_of_injOn (f := ZMod.val) fun _ _ _ _ h => ZMod.val_injective N h,
      show (Finset.univ.filter fun x : ZMod N => N ≤ x.val + B_e).image ZMod.val =
        Finset.Ico (N - B_e) N from Finset.ext fun k => by
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          exact ⟨fun ⟨x, hx, hxk⟩ => ⟨by omega, hxk ▸ ZMod.val_lt x⟩,
            fun ⟨hk1, hk2⟩ => ⟨k, (ZMod.val_natCast_of_lt hk2).symm ▸ Nat.le_add_of_sub_le hk1,
              ZMod.val_natCast_of_lt hk2⟩⟩, Nat.card_Ico]
    omega
  rw [polySmudging_1d_advantage, hcard]
  simp [smudgingError]

/-- Exact `= 1` break of 1D smudging outside the `< 1` regime (`2 * B_sm + 1 ≤ B_e`): the threshold
test separates `polyUniformPMF 1 B_sm` from its `+ B_e` shift with `Game.advantage = 1`. -/
theorem polySmudging_advantage_eq_one_of_ge {B_e B_sm : ℕ} (hge : 2 * B_sm + 1 ≤ B_e) :
    let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs fun _ => (B_e : ℤ)
    let test : Negacyclic ℤ 1 → Bool := fun p => decide ((B_sm : ℤ) < p.coeffs 0)
    Game.advantage ((polyUniformPMF 1 B_sm).map test)
        (((polyUniformPMF 1 B_sm).map (· + e)).map test) = 1 := by
  intro e test
  have : NeZero (2 * B_sm + 1) := ⟨by positivity⟩
  rw [polySmudging_1d_advantage, Finset.filter_true_of_mem fun _ _ => by omega,
    Finset.card_univ, ZMod.card, div_self (Nat.cast_ne_zero.mpr (by positivity))]

/-! #### Zero-Smudging (`B_sm = 0`) Exact `Game.advantage = 1` Breaks -/

private theorem apply_eq_of_mem_support_piFin_zero {ι α : Type*} [Fintype ι] {d Q : ℕ}
    {f : Fin Q → (ι → Negacyclic ℤ d) → α} {rows : Fin Q → α}
    (h : rows ∈ (PMF.piFin fun k =>
      (piFintype fun _ : ι => polyUniformPMF d 0).map (f k)).support) (k : Fin Q) :
    rows k = f k (fun _ => 0) := by
  obtain ⟨e, he, hrow⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_piFin_iff _ _).mp h k)
  exact hrow.symm.trans <| congrArg (f k) (funext fun i => Negacyclic.ext (funext fun j =>
    abs_nonpos_iff.mp ((mem_support_polyUniformPMF d 0 _).mp
      ((mem_support_piFintype_iff _ _).mp he i) j)))

private theorem sum_pivot_cancel {ι G : Type*} [DecidableEq ι] [AddCommGroup G]
    (D : Finset ι) {p : ι} (hp : p ∈ D) (base : G) (f : ↥(D.erase p) → G) :
    (∑ i : ↥D, if hi : i.val = p then base - ∑ j : ↥(D.erase p), f j
      else f ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) = base := by
  let g : ι → G := fun x => if hx : x ∈ D then
    if h : x = p then base - ∑ j : ↥(D.erase p), f j
    else f ⟨x, Finset.mem_erase.mpr ⟨h, hx⟩⟩ else 0
  rw [show _ = ∑ i : ↥D, g i.val from Finset.sum_congr rfl fun i _ => by simp [g, i.property],
    Finset.sum_coe_sort D g, ← Finset.add_sum_erase D g hp, ← Finset.sum_coe_sort (D.erase p) g,
    show ∑ j : ↥(D.erase p), g j.val = ∑ j : ↥(D.erase p), f j from
      Finset.sum_congr rfl fun j _ => by
        simp [g, (Finset.mem_erase.mp j.property).1, (Finset.mem_erase.mp j.property).2]]
  simp [g, hp]

/-- Typed zero-smudging break for `Q`-ciphertext shared-key additive `n`-of-`n` partial decryption:
when `B_sm = 0` and `(cts k₀).phase s ≠ targets k₀` at some index `k₀ : Fin Q`, combining corrupt
shares and honest partial decryptions distinguishes real from simulated transcripts with exact
`Game.advantage = 1` for every proper coalition `C ≠ Finset.univ`. -/
theorem multiAdditive_zeroSmudging_advantage_eq_one {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (hk₀ : (cts k₀).phase s ≠ targets k₀)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    let test : MultiAdditiveView d q Q C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i : C, (cts k₀).mask * v.1 i) -
        (∑ i : ↥(Finset.univ \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiAdditiveReal scale 0 s cts C).map test)
        ((multiAdditiveSim scale 0 cts targets C hC).map test) = 1 := by
  intro test
  have : NeZero n := ⟨fun hn => hC (Finset.eq_univ_of_forall fun x => (hn ▸ x).elim0)⟩
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [multiAdditiveReal] with ⟨_, ⟨shares, hsh, rows, hrows, rfl⟩, rfl⟩
    simp only [test, apply_eq_of_mem_support_piFin_zero hrows k₀, partialScaled, smul_zero,
      map_zero, add_zero, sub_sub]
    rw [Finset.sum_coe_sort C (fun i => (cts k₀).mask * shares i),
      Finset.sum_coe_sort (Finset.univ \ C) (fun i => (cts k₀).mask * shares i),
      add_comm, Finset.sum_sdiff (Finset.subset_univ C), ← Finset.mul_sum,
      ProbComp.sum_sampleAdditiveShares s hsh]
    exact decide_eq_true hk₀
  · supp_cases hb [multiAdditiveSim] with ⟨_, ⟨s_C, s_rem, rows, hrows, rfl⟩, rfl⟩
    simp only [test, apply_eq_of_mem_support_piFin_zero hrows k₀, partialScaled, smul_zero,
      map_zero, add_zero]
    rw [sum_pivot_cancel (Finset.univ \ C) (canonicalHonest_mem_sdiff C hC)
      ((cts k₀).body - targets k₀ - ∑ j : C, (cts k₀).mask * s_C j)
      (fun j => (cts k₀).mask * s_rem j),
      sub_right_comm (cts k₀).body (targets k₀), sub_sub_cancel]
    simp

private theorem sum_erase_eq_inter_add_sdiff {Party G : Type*} [DecidableEq Party]
    [AddCommMonoid G] (S C : Finset Party) {p : Party} (hp : p ∈ S \ C) (f : Party → G) :
    ∑ j ∈ S.erase p, f j = (∑ i ∈ S ∩ C, f i) + ∑ i ∈ (S \ C).erase p, f i := by
  rw [← Finset.sum_inter_add_sum_sdiff (S.erase p) C f, Finset.erase_inter,
    Finset.erase_eq_of_notMem fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp h).2,
    Finset.erase_sdiff_comm]

/-- Typed zero-smudging break for `Q`-ciphertext shared-key replicated-SS partial decryption:
when `B_sm = 0` and `(cts k₀).phase s ≠ targets k₀` at some index `k₀ : Fin Q`, combining corrupt
effective shares and honest partial decryptions over `S` achieves exact `Game.advantage = 1`. -/
theorem multiReplicated_zeroSmudging_advantage_eq_one {Party : Type*} [Fintype Party]
    [DecidableEq Party] {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (k₀ : Fin Q) (hk₀ : (cts k₀).phase s ≠ targets k₀)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    let test : MultiReplicatedView A d q Q S C → Bool := fun v =>
      decide ((cts k₀).body - (∑ i ∈ S ∩ C, (cts k₀).mask *
        if h : i ∈ C then replicatedEffectiveShare A S hS i (v.1 ⟨i, h⟩) else 0) -
        (∑ i : ↥(S \ C), v.2 k₀ i) ≠ targets k₀)
    Game.advantage ((multiReplicatedReal A hempty S hS scale 0 s cts C).map test)
        ((multiReplicatedSim A S hS scale 0 cts targets C hC).map test) = 1 := by
  intro test
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [multiReplicatedReal] with ⟨_, ⟨r, rows, hrows, rfl⟩, rfl⟩
    let eff := fun i => replicatedEffectiveShare A S hS i
      ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i)
    simp only [test, apply_eq_of_mem_support_piFin_zero hrows k₀, partialScaled, smul_zero,
      map_zero, add_zero]
    rw [show (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then eff i else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i from
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2],
      sub_sub, Finset.sum_coe_sort (S \ C) (fun i => (cts k₀).mask * eff i),
      Finset.sum_inter_add_sum_sdiff S C (fun i => (cts k₀).mask * eff i), ← Finset.mul_sum,
      sum_replicatedEffectiveShare A hempty S hS r s]
    exact decide_eq_true hk₀
  · supp_cases hb [multiReplicatedSim] with ⟨_, ⟨vis, hid_rem, rows, hrows, rfl⟩, rfl⟩
    set hstar := replicatedCanonicalHonest A S hS C hC
    have hhstar : hstar ∈ S \ C := replicatedCanonicalHonest_mem_sdiff A S hS C hC
    set eff := replicatedEff (G := Negacyclic (ZMod q) d) A S hS C hC vis hid_rem
    simp only [test, apply_eq_of_mem_support_piFin_zero hrows k₀, partialScaled, smul_zero,
      map_zero, add_zero]
    rw [show (∑ i ∈ S ∩ C, (cts k₀).mask * if h : i ∈ C then
          replicatedEffectiveShare A S hS i (replicateView A C vis ⟨i, h⟩) else 0) =
        ∑ i ∈ S ∩ C, (cts k₀).mask * eff i from Finset.sum_congr rfl fun i hi => by
          simp [eff, (Finset.mem_inter.mp hi).2,
            replicatedEff_replicateView_corrupt_eq A S hS C hC vis hid_rem
              (Finset.mem_inter.mp hi).2]]
    simp_rw [sum_erase_eq_inter_add_sdiff S C hhstar (fun j => (cts k₀).mask * eff j),
      ← sub_sub, ← Finset.sum_coe_sort ((S \ C).erase hstar) (fun i => (cts k₀).mask * eff i),
      ← dite_eq_ite]
    rw [sum_pivot_cancel (S \ C) hhstar _ (fun j => (cts k₀).mask * eff j.val),
      sub_right_comm (cts k₀).body (targets k₀), sub_sub_cancel]
    simp

end Cslib.Crypto.RLWE.ThresholdFHE
