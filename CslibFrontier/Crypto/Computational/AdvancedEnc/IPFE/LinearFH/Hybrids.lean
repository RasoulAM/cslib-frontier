/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AdvancedEnc.IPFE.LinearFH.Ideal
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Affine Relabelings and Hybrid Switch-Reduction Bridges for Linear-`msk` FH-IPFE

Provides the invertible affine relabelings (`linFHKeyShiftEquiv`, `linFHCtShiftEquiv`), the
single-row `G₀`/`G₁` random-DDH hybrid views (`linFHKeyHybridView`, `linFHCtHybridView`), their
`1 / q` statistical shift lemmas (`linFHKeyRandView_closeTo_shift`,
`linFHCtRandView_closeTo_shift`), and the statistical closeness bridges connecting
`linFHKeySwitchRed` / `linFHCtSwitchRed` under real and random DDH tuples to ideal and hybrid
views.

## Main definitions

* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyShiftEquiv`, `linFHCtShiftEquiv`: invertible affine
  relabelings on `LinFHIdealMsk q L` realizing orthogonal key and ciphertext shifts under random
  DDH.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyHybridView`, `linFHCtHybridView`: exact `ZMod q` hybrid
  views with a single-row additive DDH offset `δ`.

## Main results

* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyShiftEquiv_key_other`, `linFHKeyShiftEquiv_key_target`,
  `linFHKeyShiftEquiv_ct`, `linFHCtShiftEquiv_key`, `linFHCtShiftEquiv_ct_other`,
  `linFHCtShiftEquiv_ct_target`: exact algebraic invariance and shift identities.
* `Cslib.Crypto.AdvancedEnc.IPFE.linFHKeyRandView_closeTo_shift`,
  `linFHCtRandView_closeTo_shift`: `1 / order d` statistical shift under random DDH.
* `Cslib.Crypto.AdvancedEnc.IPFE.closeTo_linFHKeySwitch_real_rand`,
  `closeTo_linFHCtSwitch_real_rand`: statistical closeness of `linFHKeySwitchRed` and
  `linFHCtSwitchRed` to ideal and random-DDH hybrid views.

## References

* [A. Jain, H. Lin, A. Sahai, *Indistinguishability Obfuscation from Well-Founded
  Assumptions*][JainLinSahai2021] (STOC 2021; Appendix B).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.4 (p. 625).
* Reuses existing `cslib-frontier` modules (`https://github.com/cslib-community/cslib-frontier`,
  Apache-2.0, commit `428361c2f6a65f4b3eb9917c542a9a2bba5d3a1e`), including
  `CslibFrontier/Probability/StatisticalDistance/BindBad.lean` (Samuel Schlesinger,
  Phillipp Schoppmann), and `Ideal.lean`, `Norm.lean`, `GameHop.lean`, `SuppCases.lean`, and
  `UniformRelabel.lean` (Samuel Schlesinger).
-/

public section

namespace Cslib.Crypto.AdvancedEnc.IPFE

open Cslib Cslib.Crypto Cslib.Complexity.ZModLinAlg Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Invertible affine relabelings on `LinFHIdealMsk` -/

/-- Invertible affine relabeling on `LinFHIdealMsk` for random `G₀`-DDH key switching. -/
@[expose] def linFHKeyShiftEquiv {q L : ℕ} (c : ZMod q) (Δ : Fin L → ZMod q) :
    Equiv.Perm (LinFHIdealMsk q L) where
  toFun m :=
    let dw := ∑ t : Fin L, m.w t * Δ t
    let dv := ∑ t : Fin L, m.v t * Δ t
    { m with
      w'0 := m.w'0 + m.b * c * dw
      w'1 := m.w'1 + m.b * c * dv
      v'0 := m.v'0 - c * dw
      v'1 := m.v'1 - c * dv
      w' := fun t => m.w' t - m.b * c * Δ t
      v' := fun t => m.v' t + c * Δ t }
  invFun m :=
    let dw := ∑ t : Fin L, m.w t * Δ t
    let dv := ∑ t : Fin L, m.v t * Δ t
    { m with
      w'0 := m.w'0 - m.b * c * dw
      w'1 := m.w'1 - m.b * c * dv
      v'0 := m.v'0 + c * dw
      v'1 := m.v'1 + c * dv
      w' := fun t => m.w' t + m.b * c * Δ t
      v' := fun t => m.v' t - c * Δ t }
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp

/-- Invertible affine relabeling on `LinFHIdealMsk` for random `G₁`-DDH ciphertext switching. -/
@[expose] def linFHCtShiftEquiv {q L : ℕ} (c : ZMod q) (Δ : Fin L → ZMod q) :
    Equiv.Perm (LinFHIdealMsk q L) where
  toFun m := { m with w := fun t => m.w t - m.a * c * Δ t, v := fun t => m.v t + c * Δ t }
  invFun m := { m with w := fun t => m.w t + m.a * c * Δ t, v := fun t => m.v t - c * Δ t }
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp

/-- Non-target keys are invariant under `linFHKeyShiftEquiv`. -/
theorem linFHKeyShiftEquiv_key_other (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (c : ZMod (F.order d)) (Δ x : Fin L → ZMod (F.order d))
    (m : LinFHIdealMsk (F.order d) L) (r : ZMod (F.order d)) :
    linFHKeyWordOfExps F d (linFHKeyShiftEquiv c Δ m) x r (r * m.b) =
      linFHKeyWordOfExps F d m x r (r * m.b) := by
  unfold linFHKeyWordOfExps linFHKeyShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  refine ⟨congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)),
    List.ofFn_inj.mpr (funext fun t =>
      congrArg (F.encode d) (congrArg (· • F.generator d) (by ring)))⟩

/-- Target key shifts from `x` to `x + Δ` under `linFHKeyShiftEquiv` when `δ * c = 1`. -/
theorem linFHKeyShiftEquiv_key_target (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    {δ c : ZMod (F.order d)} (hδc : δ * c = 1) (Δ x : Fin L → ZMod (F.order d))
    (m : LinFHIdealMsk (F.order d) L) (r : ZMod (F.order d)) :
    linFHKeyWordOfExps F d (linFHKeyShiftEquiv c Δ m) x r (r * m.b + δ) =
      linFHKeyWordOfExps F d m (x + Δ) r (r * m.b + δ) := by
  unfold linFHKeyWordOfExps linFHKeyShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
  have hsum (u : Fin L → ZMod (F.order d)) :
      ∑ t : Fin L, u t * (x + Δ) t = (∑ t : Fin L, u t * x t) + ∑ t : Fin L, u t * Δ t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [Pi.add_apply]
      ring
  refine ⟨congrArg (F.encode d) (congrArg (· • F.generator d) (by
      rw [hsum m.w]
      linear_combination -hδc * (∑ t : Fin L, m.w t * Δ t))),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by
      rw [hsum m.v]
      linear_combination -hδc * (∑ t : Fin L, m.v t * Δ t))),
    List.ofFn_inj.mpr (funext fun t => congrArg (F.encode d) (congrArg (· • F.generator d) (by
      simp only [Pi.add_apply]
      linear_combination hδc * Δ t)))⟩

/-- Ciphertexts orthogonal to `Δ` are invariant under `linFHKeyShiftEquiv`. -/
theorem linFHKeyShiftEquiv_ct (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (c : ZMod (F.order d)) {Δ y : Fin L → ZMod (F.order d)} (horth : dotProduct Δ y = 0)
    (m : LinFHIdealMsk (F.order d) L) (s : ZMod (F.order d)) :
    linFHCtWordOfExps F d (linFHKeyShiftEquiv c Δ m) y s (s * m.a) =
      linFHCtWordOfExps F d m y s (s * m.a) := by
  unfold linFHCtWordOfExps linFHKeyShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  have hsumY : ∑ t : Fin L, Δ t * (y t + s * m.w t + s * m.a * m.v t) =
      s * (∑ t : Fin L, m.w t * Δ t) + s * m.a * (∑ t : Fin L, m.v t * Δ t) := by
    have hsplit : ∑ t : Fin L, Δ t * (y t + s * m.w t + s * m.a * m.v t) =
        dotProduct Δ y + s * (∑ t : Fin L, m.w t * Δ t) +
        s * m.a * (∑ t : Fin L, m.v t * Δ t) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, horth, zero_add]
  have hW : ∑ t : Fin L, (m.w' t - m.b * c * Δ t) * (y t + s * m.w t + s * m.a * m.v t) =
      (∑ t : Fin L, m.w' t * (y t + s * m.w t + s * m.a * m.v t)) -
      m.b * c * (∑ t : Fin L, Δ t * (y t + s * m.w t + s * m.a * m.v t)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hV : ∑ t : Fin L, (m.v' t + c * Δ t) * (y t + s * m.w t + s * m.a * m.v t) =
      (∑ t : Fin L, m.v' t * (y t + s * m.w t + s * m.a * m.v t)) +
      c * (∑ t : Fin L, Δ t * (y t + s * m.w t + s * m.a * m.v t)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  exact ⟨congrArg (F.encode d) (congrArg (· • F.generator d) (by
      rw [hW, hsumY]
      ring)),
    congrArg (F.encode d) (congrArg (· • F.generator d) (by
      rw [hV, hsumY]
      ring))⟩

/-- Keys orthogonal to `Δ` are invariant under `linFHCtShiftEquiv`. -/
theorem linFHCtShiftEquiv_key (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (c : ZMod (F.order d)) {x Δ : Fin L → ZMod (F.order d)} (horth : dotProduct x Δ = 0)
    (m : LinFHIdealMsk (F.order d) L) (r : ZMod (F.order d)) :
    linFHKeyWordOfExps F d (linFHCtShiftEquiv c Δ m) x r (r * m.b) =
      linFHKeyWordOfExps F d m x r (r * m.b) := by
  unfold linFHKeyWordOfExps linFHCtShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
  have hW : ∑ t : Fin L, (m.w t - m.a * c * Δ t) * x t = ∑ t : Fin L, m.w t * x t := by
    have hsplit : ∑ t : Fin L, (m.w t - m.a * c * Δ t) * x t =
        (∑ t : Fin L, m.w t * x t) - m.a * c * dotProduct x Δ := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, horth, mul_zero, sub_zero]
  have hV : ∑ t : Fin L, (m.v t + c * Δ t) * x t = ∑ t : Fin L, m.v t * x t := by
    have hsplit : ∑ t : Fin L, (m.v t + c * Δ t) * x t =
        (∑ t : Fin L, m.v t * x t) + c * dotProduct x Δ := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, horth, mul_zero, add_zero]
  rw [hW, hV]
  exact ⟨rfl, rfl⟩

/-- Non-target ciphertexts are invariant under `linFHCtShiftEquiv`. -/
theorem linFHCtShiftEquiv_ct_other (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    (c : ZMod (F.order d)) (Δ y : Fin L → ZMod (F.order d))
    (m : LinFHIdealMsk (F.order d) L) (s : ZMod (F.order d)) :
    linFHCtWordOfExps F d (linFHCtShiftEquiv c Δ m) y s (s * m.a) =
      linFHCtWordOfExps F d m y s (s * m.a) := by
  unfold linFHCtWordOfExps linFHCtShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  have hyt (t : Fin L) : y t + s * (m.w t - m.a * c * Δ t) + s * m.a * (m.v t + c * Δ t) =
      y t + s * m.w t + s * m.a * m.v t := by ring
  simp only [hyt]

/-- Target ciphertext shifts from `y` to `y + Δ` under `linFHCtShiftEquiv` when `δ * c = 1`. -/
theorem linFHCtShiftEquiv_ct_target (F : PrimeOrderGroupFamily) (d : F.Desc) {L : ℕ}
    {δ c : ZMod (F.order d)} (hδc : δ * c = 1) (Δ y : Fin L → ZMod (F.order d))
    (m : LinFHIdealMsk (F.order d) L) (s : ZMod (F.order d)) :
    linFHCtWordOfExps F d (linFHCtShiftEquiv c Δ m) y s (s * m.a + δ) =
      linFHCtWordOfExps F d m (y + Δ) s (s * m.a + δ) := by
  unfold linFHCtWordOfExps linFHCtShiftEquiv
  dsimp only [Equiv.coe_fn_mk]
  have hyt (t : Fin L) :
      y t + s * (m.w t - m.a * c * Δ t) + (s * m.a + δ) * (m.v t + c * Δ t) =
      (y + Δ) t + s * m.w t + (s * m.a + δ) * m.v t := by
    simp only [Pi.add_apply]
    linear_combination hδc * Δ t
  simp only [hyt]

/-! ### 2. Single-row hybrid views, `1 / q` shifts, and switch-reduction closeness -/

private theorem closeTo_uniform_of_eq_ne_zero {q : ℕ} [NeZero q] {α : Type}
    (f g : ZMod q → PMF α) (h : ∀ δ : ZMod q, δ ≠ 0 → f δ = g δ) :
    CloseTo ((PMF.uniformOfFintype (ZMod q)).bind f) ((PMF.uniformOfFintype (ZMod q)).bind g)
      (((1 : ℝ≥0) / q : ℝ≥0) : ℝ≥0∞) := by
  refine (CloseTo.bind_of_bad (PMF.uniformOfFintype (ZMod q)) {0} (δ := 0) fun δ _ hδ => by
    rw [h δ hδ]
    exact CloseTo.refl _).mono (le_of_eq ?_)
  simp [PMF.uniformOfFintype_apply, ZMod.card]

private abbrev SwitchAuxZMod (q L qK qC : ℕ) :=
  ZMod q × ZMod q × ZMod q × ZMod q × ZMod q ×
    (Fin L → ZMod q × ZMod q × ZMod q × ZMod q) × (Fin qK → ZMod q) × (Fin qC → ZMod q)

private def switchAuxOfZMod {q L qK qC : ℕ} (z : SwitchAuxZMod q L qK qC) : LinFHSwitchAux :=
  let (sec, w0, w1, v0, v1, sl, r, s) := z
  ⟨sec.val, w0.val, w1.val, v0.val, v1.val,
    List.ofFn fun t => ⟨(sl t).1.val, (sl t).2.1.val, (sl t).2.2.1.val, (sl t).2.2.2.val⟩,
    List.ofFn fun i => (r i).val, List.ofFn fun j => (s j).val⟩

private theorem closeTo_linFHSampleSwitchAux (F : PrimeOrderGroupFamily) (κ L qK qC : ℕ)
    (d : F.Desc) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (SwitchAuxZMod (F.order d) L qK qC)).map switchAuxOfZMod)
      (ProbComp.eval (linFHSampleSwitchAux F κ L qK qC d))
      ((((4 * L + qK + qC + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h1 := F.closeTo_uniform_sampleExp κ d
  have hsl := closeTo_replicate_linFHSampleSlot F κ L d
  have hRS := (closeTo_replicate_sampleExp_ofFn F κ qK d).symm.bind fun rL _ =>
    (closeTo_replicate_sampleExp_ofFn F κ qC d).symm.map fun sL => (rL, sL)
  have hall := h1.bind fun sec _ => h1.bind fun w0 _ => h1.bind fun w1 _ =>
    h1.bind fun v0 _ => h1.bind fun v1 _ => hsl.bind fun sl _ => hRS.map fun q =>
      (⟨sec.val, w0.val, w1.val, v0.val, v1.val,
        List.ofFn fun t => ⟨(sl t).1.val, (sl t).2.1.val, (sl t).2.2.1.val, (sl t).2.2.2.val⟩,
        q.1, q.2⟩ : LinFHSwitchAux)
  convert hall.mono (le_of_eq ?_) using 1
  · simp only [SwitchAuxZMod, ← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def,
      PMF.bind_bind, PMF.pure_bind, switchAuxOfZMod]
  · simp only [linFHSampleSwitchAux, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun sec hsec =>
      PMF.bind_congr_on_support _ _ _ fun w0 hw0 =>
      PMF.bind_congr_on_support _ _ _ fun w1 hw1 =>
      PMF.bind_congr_on_support _ _ _ fun v0 hv0 =>
      PMF.bind_congr_on_support _ _ _ fun v1 hv1 =>
      PMF.bind_congr_on_support _ _ _ fun slots hslots => ?_
    simp only [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hsec),
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw0),
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hw1),
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv0),
      ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hv1),
      list_ofFn_linFHSampleSlot_cast hslots]
  · simp only [← ENNReal.coe_add]
    refine congrArg ENNReal.ofNNReal ?_
    push_cast
    ring

/-- Exact `ZMod q` hybrid view with a single-key `G₀`-DDH offset `δ` at row `k`. -/
@[expose] noncomputable def linFHKeyHybridView (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (k : ℕ) (X2 Y2 : List (Fin L → ZMod (P.G₀.order d)))
    (δ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
  letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  (PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) L)).bind fun m =>
  (PMF.uniformOfFintype (Fin X2.length → ZMod (P.G₀.order d))).bind fun r =>
  (PMF.uniformOfFintype (Fin Y2.length → ZMod (P.G₀.order d))).map fun s =>
    encDPVSView P.G₀ ⟨d,
      List.ofFn fun i : Fin X2.length =>
        linFHKeyWordOfExps P.G₀ d m X2[i] (r i) (if i.val = k then r i * m.b + δ else r i * m.b),
      List.ofFn fun j : Fin Y2.length =>
        linFHCtWordOfExps P.G₁.toFamily d m Y2[j] (s j) (s j * m.a)⟩

/-- Exact `ZMod q` hybrid view with a single-ciphertext `G₁`-DDH offset `δ` at row `k`. -/
@[expose] noncomputable def linFHCtHybridView (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (k : ℕ) (X2 Y2 : List (Fin L → ZMod (P.G₀.order d)))
    (δ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
  letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  (PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) L)).bind fun m =>
  (PMF.uniformOfFintype (Fin X2.length → ZMod (P.G₀.order d))).bind fun r =>
  (PMF.uniformOfFintype (Fin Y2.length → ZMod (P.G₀.order d))).map fun s =>
    encDPVSView P.G₀ ⟨d,
      List.ofFn fun i : Fin X2.length =>
        linFHKeyWordOfExps P.G₀ d m X2[i] (r i) (r i * m.b),
      List.ofFn fun j : Fin Y2.length =>
        linFHCtWordOfExps P.G₁.toFamily d m Y2[j] (s j)
          (if j.val = k then s j * m.a + δ else s j * m.a)⟩

/-- Zero offset reduces `linFHKeyHybridView` to `linFHIdealView`. -/
@[simp] theorem linFHKeyHybridView_zero (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (k : ℕ) (X2 Y2 : List (Fin L → ZMod (P.G₀.order d))) :
    linFHKeyHybridView P d k X2 Y2 0 = linFHIdealView P d X2 Y2 := by
  simp [linFHKeyHybridView, linFHIdealView]

/-- Zero offset reduces `linFHCtHybridView` to `linFHIdealView`. -/
@[simp] theorem linFHCtHybridView_zero (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (k : ℕ) (X2 Y2 : List (Fin L → ZMod (P.G₀.order d))) :
    linFHCtHybridView P d k X2 Y2 0 = linFHIdealView P d X2 Y2 := by
  simp [linFHCtHybridView, linFHIdealView]

private theorem linFHDpvsView_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ L : ℕ} {d : P.G₀.Desc}
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ) (hN : L + 4 ≤ N κ)
    {nK nC : ℕ} (hnK : nK ≤ qK κ) (hnC : nC ≤ qC κ)
    (m : LinFHIdealMsk (P.G₀.order d) L)
    (xRow : Fin nK → Fin L → ZMod (P.G₀.order d))
    (yRow : Fin nC → Fin L → ZMod (P.G₀.order d))
    (r0 r1 : Fin nK → ZMod (P.G₀.order d)) (s0 s1 : Fin nC → ZMod (P.G₀.order d)) :
    (encDPVSView P.G₀ ⟨d,
      List.ofFn fun i : Fin nK => linFHKeyWordOfExps P.G₀ d m (xRow i) (r0 i) (r1 i),
      List.ofFn fun j : Fin nC => linFHCtWordOfExps P.G₁.toFamily d m (yRow j) (s0 j) (s1 j)⟩
    ).length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  refine length_encDPVSView_le P.G₀ P.G₁ _ hdesc (by simpa) (by simpa) ?_ ?_
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by
        simp only [linFHKeyWordOfExps, List.length_append, List.length_cons, List.length_nil,
          List.length_ofFn]
        omega, fun w hw => ?_⟩
    simp only [linFHKeyWordOfExps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩
  · intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by
        simp only [linFHCtWordOfExps, List.length_append, List.length_cons, List.length_nil,
          List.length_ofFn]
        omega, fun w hw => ?_⟩
    simp only [linFHCtWordOfExps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩

/-- Support word-length bound for `linFHKeyHybridView`. -/
theorem linFHKeyHybridView_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ L k : ℕ} {d : P.G₀.Desc}
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ) (hN : L + 4 ≤ N κ)
    {X2 Y2 : List (Fin L → ZMod (P.G₀.order d))}
    (hX : X2.length ≤ qK κ) (hY : Y2.length ≤ qC κ) (δ : ZMod (P.G₀.order d)) :
    ∀ bs ∈ (linFHKeyHybridView P d k X2 Y2 δ).support,
      bs.length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  intro bs hbs
  supp_cases hbs [linFHKeyHybridView] with ⟨m, r, s, rfl⟩
  exact linFHDpvsView_support_le P hdesc hN hX hY m _ _ _ _ _ _

/-- Support word-length bound for `linFHCtHybridView`. -/
theorem linFHCtHybridView_support_le (P : BiDecodablePairingGroupFamily)
    {descLen N qK qC : ℕ → ℕ} {κ L k : ℕ} {d : P.G₀.Desc}
    (hdesc : (P.G₀.encDesc d).length ≤ descLen κ) (hN : L + 4 ≤ N κ)
    {X2 Y2 : List (Fin L → ZMod (P.G₀.order d))}
    (hX : X2.length ≤ qK κ) (hY : Y2.length ≤ qC κ) (δ : ZMod (P.G₀.order d)) :
    ∀ bs ∈ (linFHCtHybridView P d k X2 Y2 δ).support,
      bs.length ≤ dpvsWordWidth P.G₀ P.G₁ descLen N qK qC κ := by
  intro bs hbs
  supp_cases hbs [linFHCtHybridView] with ⟨m, r, s, rfl⟩
  exact linFHDpvsView_support_le P hdesc hN hX hY m _ _ _ _ _ _

private theorem linFH_list_set_shift_ofFn {q L k : ℕ} {Z : List (Fin L → ZMod q)}
    (z' : Fin L → ZMod q) (hk : k < Z.length) {β : Type}
    (eZ : (Fin Z.length → ZMod q) ≃ (Fin (Z.set k z').length → ZMod q))
    (heZ : eZ = Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _))
    (m' m : LinFHIdealMsk q L) (s : LinFHIdealMsk q L → ZMod q) (hs : s m' = s m) (δ : ZMod q)
    (word : LinFHIdealMsk q L → (Fin L → ZMod q) → ZMod q → ZMod q → β)
    (r : Fin Z.length → ZMod q)
    (htarg : word m' Z[k] (r ⟨k, hk⟩) (r ⟨k, hk⟩ * s m + δ) =
      word m (Z[k] + (z' - Z[k])) (r ⟨k, hk⟩) (r ⟨k, hk⟩ * s m + δ))
    (hother : ∀ (i : ℕ) (hi : i < Z.length), i ≠ k →
      word m' Z[i] (r ⟨i, hi⟩) (r ⟨i, hi⟩ * s m) = word m Z[i] (r ⟨i, hi⟩) (r ⟨i, hi⟩ * s m)) :
    (List.ofFn fun i : Fin Z.length =>
      word m' Z[i] (r i) (if i.val = k then r i * s m' + δ else r i * s m')) =
    List.ofFn fun i : Fin (Z.set k z').length =>
      word m (Z.set k z')[i] (eZ r i) (if i.val = k then eZ r i * s m + δ else eZ r i * s m) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hiZ : i < Z.length := by simpa using hi
  simp only [List.getElem_ofFn, Fin.getElem_fin, heZ, Equiv.arrowCongr_apply,
    Function.comp_apply, finCongr_symm, finCongr_apply, Equiv.refl_apply, Fin.cast_mk, hs]
  by_cases hik : i = k
  · subst hik
    have hadd : Z[i] + (z' - Z[i]) = z' := by simp
    simpa only [List.getElem_set_self, ↓reduceIte, hadd] using htarg
  · simpa only [List.getElem_set_ne (Ne.symm hik), hik, ↓reduceIte] using hother i hiZ hik

private theorem closeTo_linFH_randView_shift (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} (shift : ZMod (P.G₀.order d) → Equiv.Perm (LinFHIdealMsk (P.G₀.order d) L))
    (body₁ body₂ : ZMod (P.G₀.order d) → LinFHIdealMsk (P.G₀.order d) L → PMF (List Bool))
    (heq : ∀ (δ : ZMod (P.G₀.order d)), δ * δ⁻¹ = 1 → ∀ m,
      body₁ δ (shift δ⁻¹ m) = body₂ δ m) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) L)).bind (body₁ δ))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        (PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) L)).bind (body₂ δ))
      ((1 : ℝ≥0) / P.G₀.order d : ℝ≥0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  refine closeTo_uniform_of_eq_ne_zero _ _ fun δ hδ => ?_
  relabel_uniform ← shift δ⁻¹ with m
  exact heq δ (mul_inv_cancel₀ hδ) m

/-- Statistical `1 / order d` key shift under random `G₀`-DDH when `x' - X2[k]` is orthogonal to
every ciphertext row in `Y2`. -/
theorem linFHKeyRandView_closeTo_shift (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} {k : ℕ} {X2 Y2 : List (Fin L → ZMod (P.G₀.order d))}
    (hk : k < X2.length) (x' : Fin L → ZMod (P.G₀.order d))
    (horth : ∀ y ∈ Y2, dotProduct (x' - X2[k]) y = 0) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (linFHKeyHybridView P d k X2 Y2))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
        (linFHKeyHybridView P d k (X2.set k x') Y2))
      ((1 : ℝ≥0) / P.G₀.order d : ℝ≥0) := by
  let Δ := x' - X2[k]
  let eX : (Fin X2.length → ZMod (P.G₀.order d)) ≃
      (Fin (X2.set k x').length → ZMod (P.G₀.order d)) :=
    Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  refine closeTo_linFH_randView_shift P d (fun c => linFHKeyShiftEquiv c Δ) _ _ fun δ hδc m => ?_
  relabel_uniform eX with r
  refine congrArg (fun f => PMF.map f (PMF.uniformOfFintype _)) (funext fun s =>
    congrArg (encDPVSView P.G₀) (congrArg₂ (DPVSView.mk d) ?_ ?_))
  · exact linFH_list_set_shift_ofFn x' hk eX rfl ((linFHKeyShiftEquiv δ⁻¹ Δ) m) m
      LinFHIdealMsk.b rfl δ (linFHKeyWordOfExps P.G₀ d) r
      (linFHKeyShiftEquiv_key_target P.G₀ d hδc Δ X2[k] m (r ⟨k, hk⟩))
      (fun i hi _ => linFHKeyShiftEquiv_key_other P.G₀ d δ⁻¹ Δ X2[i] m (r ⟨i, hi⟩))
  · refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjY : j < Y2.length := by simpa using hj
    simp only [List.getElem_ofFn]
    exact linFHKeyShiftEquiv_ct P.G₁.toFamily d δ⁻¹ (horth _ (List.getElem_mem hjY)) m _

/-- Statistical `1 / order d` ciphertext shift under random `G₁`-DDH when `y' - Y2[k]` is
orthogonal to every key row in `X2`. -/
theorem linFHCtRandView_closeTo_shift (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    {L : ℕ} {k : ℕ} {X2 Y2 : List (Fin L → ZMod (P.G₀.order d))}
    (hk : k < Y2.length) (y' : Fin L → ZMod (P.G₀.order d))
    (horth : ∀ x ∈ X2, dotProduct x (y' - Y2[k]) = 0) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (linFHCtHybridView P d k X2 Y2))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
        (linFHCtHybridView P d k X2 (Y2.set k y')))
      ((1 : ℝ≥0) / P.G₀.order d : ℝ≥0) := by
  let Δ := y' - Y2[k]
  let eY : (Fin Y2.length → ZMod (P.G₀.order d)) ≃
      (Fin (Y2.set k y').length → ZMod (P.G₀.order d)) :=
    Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  refine closeTo_linFH_randView_shift P d (fun c => linFHCtShiftEquiv c Δ) _ _ fun δ hδc m => ?_
  refine congrArg _ (funext fun r => ?_)
  relabel_uniform eY with s
  refine congrArg (encDPVSView P.G₀) (congrArg₂ (DPVSView.mk d) ?_ ?_)
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hiX : i < X2.length := by simpa using hi
    simp only [List.getElem_ofFn]
    exact linFHCtShiftEquiv_key P.G₀ d δ⁻¹ (horth _ (List.getElem_mem hiX)) m _
  · exact linFH_list_set_shift_ofFn y' hk eY rfl ((linFHCtShiftEquiv δ⁻¹ Δ) m) m
      LinFHIdealMsk.a rfl δ (linFHCtWordOfExps P.G₁.toFamily d) s
      (linFHCtShiftEquiv_ct_target P.G₁.toFamily d hδc Δ Y2[k] m (s ⟨k, hk⟩))
      (fun j hj _ => linFHCtShiftEquiv_ct_other P.G₁.toFamily d δ⁻¹ Δ Y2[j] m (s ⟨j, hj⟩))

private def swapCoordEquiv (q n k : ℕ) :
    (ZMod q × (Fin n → ZMod q)) ≃ ((Fin n → ZMod q) × ZMod q) where
  toFun p :=
    if hk : k < n then (Function.update p.2 ⟨k, hk⟩ p.1, p.2 ⟨k, hk⟩) else (p.2, p.1)
  invFun p :=
    if hk : k < n then (p.1 ⟨k, hk⟩, Function.update p.1 ⟨k, hk⟩ p.2) else (p.2, p.1)
  left_inv p := by
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Function.update_self]
      refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp
      · simp [hi]
    · simp [hk]
  right_inv p := by
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Function.update_self]
      refine Prod.ext (funext fun i => ?_) rfl
      by_cases hi : i = ⟨k, hk⟩
      · subst hi
        simp
      · simp [hi]
    · simp [hk]

private def keySwitchIdealEquiv (q L qK qC k : ℕ) :
    (ZMod q × ZMod q × SwitchAuxZMod q L qK qC) ≃
      (LinFHIdealMsk q L × (Fin qK → ZMod q) × (Fin qC → ZMod q) × ZMod q) :=
  { toFun := fun (b, rK, a, w0, w1, v0, v1, sl, r, s) =>
      let sw := swapCoordEquiv q qK k (rK, r)
      (⟨a, b, w0, w1, v0, v1, fun t => (sl t).1, fun t => (sl t).2.1, fun t => (sl t).2.2.1,
        fun t => (sl t).2.2.2⟩, sw.1, s, sw.2)
    invFun := fun (m, r, s, rOld) =>
      let sw := (swapCoordEquiv q qK k).symm (r, rOld)
      (m.b, sw.1, m.a, m.w'0, m.w'1, m.v'0, m.v'1,
        fun t => (m.w t, m.v t, m.w' t, m.v' t), sw.2, s)
    left_inv := fun (b, rK, a, w0, w1, v0, v1, sl, r, s) => by
      simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    right_inv := fun (m, r, s, rOld) => by
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] }

private def ctSwitchIdealEquiv (q L qK qC k : ℕ) :
    (ZMod q × ZMod q × SwitchAuxZMod q L qK qC) ≃
      (LinFHIdealMsk q L × (Fin qK → ZMod q) × (Fin qC → ZMod q) × ZMod q) :=
  { toFun := fun (a, sK, b, w0, w1, v0, v1, sl, r, s) =>
      let sw := swapCoordEquiv q qC k (sK, s)
      (⟨a, b, w0, w1, v0, v1, fun t => (sl t).1, fun t => (sl t).2.1, fun t => (sl t).2.2.1,
        fun t => (sl t).2.2.2⟩, r, sw.1, sw.2)
    invFun := fun (m, r, s, sOld) =>
      let sw := (swapCoordEquiv q qC k).symm (s, sOld)
      (m.a, sw.1, m.b, m.w'0, m.w'1, m.v'0, m.v'1,
        fun t => (m.w t, m.v t, m.w' t, m.v' t), r, sw.2)
    left_inv := fun (a, sK, b, w0, w1, v0, v1, sl, r, s) => by
      simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    right_inv := fun (m, r, s, sOld) => by
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] }

private theorem list_ext_switch_target {α β : Type} (l : List α) (idx : ℕ)
    (f : ℕ → β) (g : Fin l.length → β)
    (htarg : ∀ h : idx < l.length, f idx = g ⟨idx, h⟩)
    (hother : ∀ (i : ℕ) (hi : i < l.length), i ≠ idx → f i = g ⟨i, hi⟩) :
    (List.range l.length).map f = List.ofFn g := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hiL : i < l.length := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hik : i = idx
  · subst hik
    exact htarg hiL
  · exact hother i hiL hik

private theorem list_ext_switch_fromPair (F : PrimeOrderGroupFamily) (d : F.Desc)
    {dim : ℕ} (vecs : List (List ℕ)) (idx : ℕ)
    (hV : ∀ v ∈ vecs, dim ≤ v.length) (s tK δ : ZMod (F.order d))
    (t0 : Fin vecs.length → ZMod (F.order d))
    (fromPair : List ℕ → List Bool → List Bool → List (List Bool))
    (wordOfExps : (Fin dim → ZMod (F.order d)) → ZMod (F.order d) → ZMod (F.order d) →
      List (List Bool))
    (hEq : ∀ {v : List ℕ}, dim ≤ v.length → ∀ u v',
      fromPair v (F.encode d (u • F.generator d)) (F.encode d (v' • F.generator d)) =
        wordOfExps (toZModVec (F.order d) dim v) u v') :
    (List.range vecs.length).map (fun i =>
      let vi := vecs.getD i []
      let ti := (List.ofFn fun j : Fin vecs.length => (t0 j).val).getD i 0
      let g1 := if i == idx then F.encode d (tK • F.generator d)
        else F.smul (d, ti, F.encode d (F.generator d))
      let g2 := if i == idx then F.encode d ((s * tK + δ) • F.generator d)
        else F.smul (d, ti, F.encode d (s • F.generator d))
      fromPair vi g1 g2) =
    List.ofFn fun i : Fin vecs.length =>
      let u := (swapCoordEquiv (F.order d) vecs.length idx (tK, t0)).1 i
      wordOfExps (toZModVec (F.order d) dim vecs[i]) u
        (if i.val = idx then u * s + δ else u * s) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine list_ext_switch_target vecs idx _ _ ?_ ?_
  · intro hiK
    have hvi : dim ≤ vecs[idx].length := hV _ (List.getElem_mem hiK)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK, Option.getD_some,
      beq_self_eq_true, ↓reduceIte, swapCoordEquiv, Equiv.coe_fn_mk, hiK, ↓reduceDIte,
      Function.update_self]
    rw [show s * tK + δ = tK * s + δ by ring]
    exact hEq hvi tK (tK * s + δ)
  · intro i hiK hik
    have hvi : dim ≤ vecs[i].length := hV _ (List.getElem_mem hiK)
    have hsw : (swapCoordEquiv (F.order d) vecs.length idx (tK, t0)).1 ⟨i, hiK⟩ = t0 ⟨i, hiK⟩ := by
      simp only [swapCoordEquiv, Equiv.coe_fn_mk]
      split_ifs with hk
      · exact Function.update_of_ne (fun h => hik (congrArg Fin.val h)) _ _
      · rfl
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK, Option.getD_some,
      List.getElem?_ofFn, hiK, ↓reduceDIte, beq_iff_eq, hik, ↓reduceIte, hsw,
      F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
    exact hEq hvi (t0 ⟨i, hiK⟩) (t0 ⟨i, hiK⟩ * s)

private theorem linFHKeySwitchPost_eq_hybrid (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (d : P.G₀.Desc) (meta_ : LinFHSwitchMeta)
    (hX : ∀ x ∈ meta_.keyVecs, meta_.dim ≤ x.length)
    (hY : ∀ y ∈ meta_.msgVecs, meta_.dim ≤ y.length)
    (b rK δ : ZMod (P.G₀.order d))
    (z : SwitchAuxZMod (P.G₀.order d) meta_.dim meta_.keyVecs.length meta_.msgVecs.length) :
    let p := keySwitchIdealEquiv (P.G₀.order d) meta_.dim meta_.keyVecs.length
      meta_.msgVecs.length meta_.idx (b, rK, z)
    let ddh : P.G₀.DDHInput := ⟨⟨κ, d, b • P.G₀.generator d, rK • P.G₀.generator d⟩,
      (b * rK + δ) • P.G₀.generator d⟩
    linFHKeySwitchPost P meta_ ddh (switchAuxOfZMod z) =
      ⟨d,
        List.ofFn fun i : Fin meta_.keyVecs.length =>
          linFHKeyWordOfExps P.G₀ d p.1 (toZModVec (P.G₀.order d) meta_.dim meta_.keyVecs[i])
            (p.2.1 i) (if i.val = meta_.idx then p.2.1 i * p.1.b + δ else p.2.1 i * p.1.b),
        List.ofFn fun j : Fin meta_.msgVecs.length =>
          linFHCtWordOfExps P.G₁.toFamily d p.1
            (toZModVec (P.G₀.order d) meta_.dim meta_.msgVecs[j])
            (p.2.2.1 j) (p.2.2.1 j * p.1.a)⟩ := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rcases z with ⟨a, w0, w1, v0, v1, sl, r0, s0⟩
  intro p ddh
  dsimp only [linFHKeySwitchPost, ddh, switchAuxOfZMod]
  refine congrArg₂ (DPVSView.mk d)
    (list_ext_switch_fromPair P.G₀ d meta_.keyVecs meta_.idx hX b rK δ r0
      (linFHKeyFromPair P.G₀ d w0.val w1.val v0.val v1.val p.1.toData.slots)
      (linFHKeyWordOfExps P.G₀ d p.1) (fun hxi => linFHKeyFromPair_eq_wordOfExps P.G₀ d p.1 hxi))
    (List.ext_getElem (by simp) fun j hj _ => ?_)
  have hjC : j < meta_.msgVecs.length := by simpa using hj
  have hyj : meta_.dim ≤ meta_.msgVecs[j].length := hY _ (List.getElem_mem hjC)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjC, Option.getD_some,
    List.getElem?_ofFn, hjC, ↓reduceDIte, P.G₁.smul_encode,
    ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  exact linFHCtFromPair_eq_wordOfExps P.G₁.toFamily d p.1 hyj (s0 ⟨j, hjC⟩) (s0 ⟨j, hjC⟩ * p.1.a)

private theorem linFHCtSwitchPost_eq_hybrid (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (d : P.G₀.Desc) (meta_ : LinFHSwitchMeta)
    (hX : ∀ x ∈ meta_.keyVecs, meta_.dim ≤ x.length)
    (hY : ∀ y ∈ meta_.msgVecs, meta_.dim ≤ y.length)
    (a sK δ : ZMod (P.G₀.order d))
    (z : SwitchAuxZMod (P.G₀.order d) meta_.dim meta_.keyVecs.length meta_.msgVecs.length) :
    let p := ctSwitchIdealEquiv (P.G₀.order d) meta_.dim meta_.keyVecs.length
      meta_.msgVecs.length meta_.idx (a, sK, z)
    let ddh : P.G₁.toFamily.DDHInput := ⟨⟨κ, d, a • P.G₁.toFamily.generator d,
      sK • P.G₁.toFamily.generator d⟩, (a * sK + δ) • P.G₁.toFamily.generator d⟩
    linFHCtSwitchPost P meta_ ddh (switchAuxOfZMod z) =
      ⟨d,
        List.ofFn fun i : Fin meta_.keyVecs.length =>
          linFHKeyWordOfExps P.G₀ d p.1 (toZModVec (P.G₀.order d) meta_.dim meta_.keyVecs[i])
            (p.2.1 i) (p.2.1 i * p.1.b),
        List.ofFn fun j : Fin meta_.msgVecs.length =>
          linFHCtWordOfExps P.G₁.toFamily d p.1
            (toZModVec (P.G₀.order d) meta_.dim meta_.msgVecs[j])
            (p.2.2.1 j) (if j.val = meta_.idx then p.2.2.1 j * p.1.a + δ else p.2.2.1 j * p.1.a)⟩
    := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rcases z with ⟨b, w0, w1, v0, v1, sl, r0, s0⟩
  intro p ddh
  dsimp only [linFHCtSwitchPost, ddh, switchAuxOfZMod]
  refine congrArg₂ (DPVSView.mk d) (List.ext_getElem (by simp) fun i hi _ => ?_)
    (list_ext_switch_fromPair P.G₁.toFamily d meta_.msgVecs meta_.idx hY a sK δ s0
      (linFHCtFromPair P.G₁.toFamily d w0.val w1.val v0.val v1.val p.1.toData.slots)
      (linFHCtWordOfExps P.G₁.toFamily d p.1)
      (fun hyj => linFHCtFromPair_eq_wordOfExps P.G₁.toFamily d p.1 hyj))
  have hiK : i < meta_.keyVecs.length := by simpa using hi
  have hxi : meta_.dim ≤ meta_.keyVecs[i].length := hX _ (List.getElem_mem hiK)
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK, Option.getD_some,
    List.getElem?_ofFn, hiK, ↓reduceDIte, P.G₀.smul_encode,
    ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  exact linFHKeyFromPair_eq_wordOfExps P.G₀ d p.1 hxi (r0 ⟨i, hiK⟩) (r0 ⟨i, hiK⟩ * p.1.b)

private theorem uniform_bind_ddhShift {q L qK qC : ℕ} [NeZero q] {α : Type*}
    (e : (ZMod q × ZMod q × SwitchAuxZMod q L qK qC) ≃
      (LinFHIdealMsk q L × (Fin qK → ZMod q) × (Fin qC → ZMod q) × ZMod q))
    (f : LinFHIdealMsk q L → (Fin qK → ZMod q) → (Fin qC → ZMod q) → α) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b =>
      (PMF.uniformOfFintype (SwitchAuxZMod q L qK qC)).map fun z =>
        let p := e (a, b, z)
        f p.1 p.2.1 p.2.2.1) =
    ((PMF.uniformOfFintype (LinFHIdealMsk q L)).bind fun m =>
      (PMF.uniformOfFintype (Fin qK → ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (Fin qC → ZMod q)).map fun s => f m r s) := by
  trans ((PMF.uniformOfFintype (ZMod q × ZMod q × SwitchAuxZMod q L qK qC)).map fun t =>
      let p := e t
      f p.1 p.2.1 p.2.2.1)
  · simp only [← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def, PMF.bind_bind,
      PMF.pure_bind]
  · trans ((PMF.uniformOfFintype (LinFHIdealMsk q L × (Fin qK → ZMod q) × (Fin qC → ZMod q) ×
        ZMod q)).map fun p => f p.1 p.2.1 p.2.2.1)
    · relabel_uniform e with t
    · simp only [← PMF.uniformOfFintype_prod, PMF.map, Function.comp_def, PMF.bind_bind,
        PMF.pure_bind, PMF.bind_const]

private theorem reidx_hybrid_view_eq {q L : ℕ} [NeZero q] {α β : Type*} (X Y : List α)
    (g : α → Fin L → ZMod q)
    (body : LinFHIdealMsk q L → (Fin (X.map g).length → ZMod q) →
      (Fin (Y.map g).length → ZMod q) → β)
    (body' : LinFHIdealMsk q L → (Fin X.length → ZMod q) → (Fin Y.length → ZMod q) → β)
    (hbody : ∀ m (r : Fin X.length → ZMod q) (s : Fin Y.length → ZMod q),
      body m (fun i => r ⟨i.val, by simpa using i.isLt⟩)
        (fun j => s ⟨j.val, by simpa using j.isLt⟩) = body' m r s) :
    ((PMF.uniformOfFintype (LinFHIdealMsk q L)).bind fun m =>
      (PMF.uniformOfFintype (Fin (X.map g).length → ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (Fin (Y.map g).length → ZMod q)).map fun s => body m r s) =
    ((PMF.uniformOfFintype (LinFHIdealMsk q L)).bind fun m =>
      (PMF.uniformOfFintype (Fin X.length → ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (Fin Y.length → ZMod q)).map fun s => body' m r s) := by
  let eX : (Fin (X.map g).length → ZMod q) ≃ (Fin X.length → ZMod q) :=
    Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  let eY : (Fin (Y.map g).length → ZMod q) ≃ (Fin Y.length → ZMod q) :=
    Equiv.arrowCongr (finCongr (by simp)) (Equiv.refl _)
  refine congrArg _ (funext fun m => ?_)
  relabel_uniform eX with r
  relabel_uniform eY with s
  simpa [eX, eY, Equiv.arrowCongr_apply, Function.comp_apply] using hbody m (eX r) (eY s)

private theorem closeTo_linFHSwitch_of_post (F : PrimeOrderGroupFamily) (κ L qK qC : ℕ)
    (d : F.Desc) {β : Type*}
    (e : (ZMod (F.order d) × ZMod (F.order d) × SwitchAuxZMod (F.order d) L qK qC) ≃
      (LinFHIdealMsk (F.order d) L × (Fin qK → ZMod (F.order d)) ×
        (Fin qC → ZMod (F.order d)) × ZMod (F.order d)))
    (body : LinFHIdealMsk (F.order d) L → (Fin qK → ZMod (F.order d)) →
      (Fin qC → ZMod (F.order d)) → β)
    (post : ZMod (F.order d) → ZMod (F.order d) → LinFHSwitchAux → β)
    (hpost : ∀ a b z,
      let p := e (a, b, z)
      post a b (switchAuxOfZMod z) = body p.1 p.2.1 p.2.2.1) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (LinFHIdealMsk (F.order d) L)).bind fun m =>
        (PMF.uniformOfFintype (Fin qK → ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin qC → ZMod (F.order d))).map fun s => body m r s)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (ProbComp.eval (linFHSampleSwitchAux F κ L qK qC d)).map (post a b))
      ((((4 * L + qK + qC + 5 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [← uniform_bind_ddhShift e body]
  peel_binds
  have haux := (closeTo_linFHSampleSwitchAux F κ L qK qC d).map (post a b)
  rw [PMF.map_comp] at haux
  have heq : (post a b ∘ switchAuxOfZMod) = fun z =>
      let p := e (a, b, z)
      body p.1 p.2.1 p.2.2.1 :=
    funext fun z => hpost a b z
  rwa [heq] at haux

private theorem ddhRandomTupleLaw_eq_add_delta (F : PrimeOrderGroupFamily) (d : F.Desc) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    F.ddhRandomTupleLaw d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun β =>
        (α • F.generator d, β • F.generator d, (α * β + δ) • F.generator d) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  unfold PrimeOrderGroupFamily.ddhRandomTupleLaw
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  have h1 : ∀ α β : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        PMF.pure (α • F.generator d, β • F.generator d, γ • F.generator d)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ =>
        PMF.pure (α • F.generator d, β • F.generator d, (α * β + δ) • F.generator d) := by
    intro α β
    relabel_uniform ← Equiv.addLeft (α * β) with δ
  simp_rw [h1]
  conv_lhs =>
    arg 2
    ext α
    rw [PMF.bind_comm]
  exact PMF.bind_comm _ _ _

private theorem closeTo_ddh_real_rand_of_given_delta (F : PrimeOrderGroupFamily) (d : F.Desc)
    {β : Type*} {ε : ℝ≥0∞}
    (hyb : ZMod (F.order d) → PMF β)
    (red : F.Carrier d × F.Carrier d × F.Carrier d → PMF β)
    (hdelta : ∀ δ : ZMod (F.order d),
      letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
      CloseTo (hyb δ)
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β' =>
            red (α • F.generator d, β' • F.generator d, (α * β' + δ) • F.generator d)) ε) :
    letI : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    CloseTo (hyb 0) ((F.ddhRealTupleLaw d).bind red) ε ∧
    CloseTo ((PMF.uniformOfFintype (ZMod (F.order d))).bind hyb)
      ((F.ddhRandomTupleLaw d).bind red) ε := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  refine ⟨?_, ?_⟩
  · simpa only [add_zero, PrimeOrderGroupFamily.ddhRealTupleLaw, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind] using hdelta 0
  · rw [ddhRandomTupleLaw_eq_add_delta]
    simp only [pmf_norm, Function.comp_def]
    exact CloseTo.bind_right _ fun δ _ => hdelta δ

private theorem closeTo_linFHSwitch_real_rand_core (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (d : P.G₀.Desc) (meta_ : LinFHSwitchMeta)
    (e : (ZMod (P.G₀.order d) × ZMod (P.G₀.order d) ×
        SwitchAuxZMod (P.G₀.order d) meta_.dim meta_.keyVecs.length meta_.msgVecs.length) ≃
      (LinFHIdealMsk (P.G₀.order d) meta_.dim ×
        (Fin meta_.keyVecs.length → ZMod (P.G₀.order d)) ×
        (Fin meta_.msgVecs.length → ZMod (P.G₀.order d)) × ZMod (P.G₀.order d)))
    (keyWord ctWord : ZMod (P.G₀.order d) → LinFHIdealMsk (P.G₀.order d) meta_.dim →
      (Fin meta_.dim → ZMod (P.G₀.order d)) → ZMod (P.G₀.order d) → ℕ → List (List Bool))
    (post : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) →
      LinFHSwitchAux → DPVSView P.G₀)
    (hpost : ∀ δ a b z,
      let p := e (a, b, z)
      post δ a b (switchAuxOfZMod z) =
        ⟨d,
          List.ofFn fun i : Fin meta_.keyVecs.length =>
            keyWord δ p.1 (toZModVec (P.G₀.order d) meta_.dim meta_.keyVecs[i]) (p.2.1 i) i.val,
          List.ofFn fun j : Fin meta_.msgVecs.length =>
            ctWord δ p.1 (toZModVec (P.G₀.order d) meta_.dim meta_.msgVecs[j])
              (p.2.2.1 j) j.val⟩)
    (δ : ZMod (P.G₀.order d)) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    CloseTo
      ((PMF.uniformOfFintype (LinFHIdealMsk (P.G₀.order d) meta_.dim)).bind fun m =>
        (PMF.uniformOfFintype (Fin (meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim)).length →
          ZMod (P.G₀.order d))).bind fun r =>
        (PMF.uniformOfFintype (Fin (meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim)).length →
          ZMod (P.G₀.order d))).map fun s =>
          encDPVSView P.G₀ ⟨d,
            List.ofFn fun i =>
              keyWord δ m ((meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim))[i])
                (r i) i.val,
            List.ofFn fun j =>
              ctWord δ m ((meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim))[j])
                (s j) j.val⟩)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun b =>
          (ProbComp.eval do
            let aux ← linFHSampleSwitchAux P.G₀ κ meta_.dim meta_.keyVecs.length
              meta_.msgVecs.length d
            pure (post δ a b aux)).map (encDPVSView P.G₀))
      ((((4 * meta_.dim + meta_.keyVecs.length + meta_.msgVecs.length + 5 : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ : ℝ≥0) : ℝ≥0∞) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let body (m : LinFHIdealMsk (P.G₀.order d) meta_.dim)
      (r : Fin meta_.keyVecs.length → ZMod (P.G₀.order d))
      (s : Fin meta_.msgVecs.length → ZMod (P.G₀.order d)) : List Bool :=
    encDPVSView P.G₀ ⟨d,
      List.ofFn fun i : Fin meta_.keyVecs.length =>
        keyWord δ m (toZModVec (P.G₀.order d) meta_.dim meta_.keyVecs[i]) (r i) i.val,
      List.ofFn fun j : Fin meta_.msgVecs.length =>
        ctWord δ m (toZModVec (P.G₀.order d) meta_.dim meta_.msgVecs[j]) (s j) j.val⟩
  rw [reidx_hybrid_view_eq meta_.keyVecs meta_.msgVecs (toZModVec (P.G₀.order d) meta_.dim) _ body
    (fun _ _ _ => congrArg (encDPVSView P.G₀) (congrArg₂ (DPVSView.mk d)
      (List.ext_getElem (by simp) fun _ hi _ => by simp [List.length_map] at hi ⊢)
      (List.ext_getElem (by simp) fun _ hj _ => by simp [List.length_map] at hj ⊢)))]
  have hc := closeTo_linFHSwitch_of_post P.G₀ κ meta_.dim meta_.keyVecs.length
    meta_.msgVecs.length d e body (fun a b aux => encDPVSView P.G₀ (post δ a b aux))
    (fun a b z => congrArg (encDPVSView P.G₀) (hpost δ a b z))
  simpa only [ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, PMF.map, Function.comp_def] using hc

/-- Statistical closeness of `linFHKeySwitchRed` under real and random `G₀`-DDH triples to
`linFHIdealView` and random-offset `linFHKeyHybridView`. -/
theorem closeTo_linFHKeySwitch_real_rand (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (d : P.G₀.Desc) (meta_ : LinFHSwitchMeta)
    (hX : ∀ x ∈ meta_.keyVecs, meta_.dim ≤ x.length)
    (hY : ∀ y ∈ meta_.msgVecs, meta_.dim ≤ y.length) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let ε : ℝ≥0 :=
      ((4 * meta_.dim + meta_.keyVecs.length + meta_.msgVecs.length + 5 : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ
    CloseTo
      (linFHIdealView P d
        (meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim))
        (meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim)))
      ((P.G₀.ddhRealTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (linFHKeySwitchRed P meta_ ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P.G₀)) ε ∧
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
        (linFHKeyHybridView P d meta_.idx
          (meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim))
          (meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim))))
      ((P.G₀.ddhRandomTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (linFHKeySwitchRed P meta_ ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P.G₀))
      ε := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [← linFHKeyHybridView_zero P d meta_.idx _ _]
  exact closeTo_ddh_real_rand_of_given_delta P.G₀ d _ _
    (closeTo_linFHSwitch_real_rand_core P κ d meta_
      (keySwitchIdealEquiv _ _ _ _ meta_.idx)
      (fun δ m x ri i => linFHKeyWordOfExps P.G₀ d m x ri
        (if i = meta_.idx then ri * m.b + δ else ri * m.b))
      (fun _ m y sj _ => linFHCtWordOfExps P.G₁.toFamily d m y sj (sj * m.a))
      (fun δ b rK aux => linFHKeySwitchPost P meta_
        ⟨⟨κ, d, b • P.G₀.generator d, rK • P.G₀.generator d⟩,
          (b * rK + δ) • P.G₀.generator d⟩ aux)
      (fun δ b rK z => linFHKeySwitchPost_eq_hybrid P κ d meta_ hX hY b rK δ z))

/-- Statistical closeness of `linFHCtSwitchRed` under real and random `G₁`-DDH triples to
`linFHIdealView` and random-offset `linFHCtHybridView`. -/
theorem closeTo_linFHCtSwitch_real_rand (P : BiDecodablePairingGroupFamily) (κ : ℕ)
    (d : P.G₀.Desc) (meta_ : LinFHSwitchMeta)
    (hX : ∀ x ∈ meta_.keyVecs, meta_.dim ≤ x.length)
    (hY : ∀ y ∈ meta_.msgVecs, meta_.dim ≤ y.length) :
    letI : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
    let ε : ℝ≥0 :=
      ((4 * meta_.dim + meta_.keyVecs.length + meta_.msgVecs.length + 5 : ℕ) : ℝ≥0) /
        (2 : ℝ≥0) ^ κ
    CloseTo
      (linFHIdealView P d
        (meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim))
        (meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim)))
      ((P.G₁.toFamily.ddhRealTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (linFHCtSwitchRed P meta_ ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P.G₀)) ε ∧
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind
        (linFHCtHybridView P d meta_.idx
          (meta_.keyVecs.map (toZModVec (P.G₀.order d) meta_.dim))
          (meta_.msgVecs.map (toZModVec (P.G₀.order d) meta_.dim))))
      ((P.G₁.toFamily.ddhRandomTupleLaw d).bind fun (u, v, w) =>
        (ProbComp.eval (linFHCtSwitchRed P meta_ ⟨⟨κ, d, u, v⟩, w⟩)).map (encDPVSView P.G₀))
      ε := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [← linFHCtHybridView_zero P d meta_.idx _ _]
  exact closeTo_ddh_real_rand_of_given_delta P.G₁.toFamily d _ _
    (closeTo_linFHSwitch_real_rand_core P κ d meta_
      (ctSwitchIdealEquiv _ _ _ _ meta_.idx)
      (fun _ m x ri _ => linFHKeyWordOfExps P.G₀ d m x ri (ri * m.b))
      (fun δ m y sj j => linFHCtWordOfExps P.G₁.toFamily d m y sj
        (if j = meta_.idx then sj * m.a + δ else sj * m.a))
      (fun δ a sK aux => linFHCtSwitchPost P meta_
        ⟨⟨κ, d, a • P.G₁.toFamily.generator d, sK • P.G₁.toFamily.generator d⟩,
          (a * sK + δ) • P.G₁.toFamily.generator d⟩ aux)
      (fun δ a sK z => linFHCtSwitchPost_eq_hybrid P κ d meta_ hX hY a sK δ z))

end Cslib.Crypto.AdvancedEnc.IPFE
