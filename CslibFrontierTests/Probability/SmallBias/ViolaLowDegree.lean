/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.SmallBias.ViolaLowDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for Viola (2009): Sum of `d` Small-Bias Generators Fools Degree-`d` Polynomials

Non-vacuous concrete witnesses for `CslibFrontier.Probability.SmallBias.ViolaLowDegree` and
`CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition`:
* directional discrete derivative and translation invariance in characteristic two;
* genuinely non-uniform `p`-biased mixture `p · δ₀ + (1 - p) · Uₙ` exercising
  `viola_xor_fools_signVal` and `viola_xor_fools_lowDegree` at `d = 2` (exact `1 / 2` exponent);
* degenerate boundary checks at `d = 0` and `d = 1`;
* strictly compressing (`64 < 100` bits) instantiation of `violaGen` at `n = 100, d = 2, m = 16`
  with fooling error `< 2 / 3 < 1`;
* concrete instantiation of `exists_violaPRG_fools_lowDegree`.
-/

namespace CslibFrontierTests.Probability.SmallBias.ViolaLowDegree

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-- Directional discrete derivative and shift invariance on a quadratic `ZMod 2` monomial. -/
example :
    let quad : (Fin 3 → Bool) → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 3))
    (fun x => quad x + quad (x + fun _ => true)) ∈ lowDegree (ZMod 2) (Fin 3) 1 ∧
    (fun x => quad (x + fun _ => true)) ∈ lowDegree (ZMod 2) (Fin 3) 2 := by
  intro quad
  have hmem : quad ∈ lowDegree (ZMod 2) (Fin 3) 2 :=
    monomial_mem_lowDegree (by decide : #({0, 1} : Finset (Fin 3)) ≤ 2)
  refine ⟨?_, comp_add_mem_lowDegree (fun _ => true) hmem⟩
  rw [show (1 : ℕ) = 2 - 1 from rfl]
  exact add_comp_add_mem_lowDegree (fun _ => true) hmem

/-- Boundary check at `d = 0` and `d = 1` for `viola_xor_fools_signVal`. -/
example :
    let U := PMF.uniformOfFintype (BitString 2)
    Fools (xorDist (fun i : Fin 0 => i.elim0)) (9 * (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) ^ (0 - 1)))
      (fun _ : BitString 2 => signVal (bitEquiv (1 : ZMod 2))) ∧
    Fools (xorDist (fun _ : Fin 1 => U)) 0
      (fun x : BitString 2 => signVal (bitEquiv (bitVal (ZMod 2) (x 0)))) := by
  intro U
  refine ⟨viola_xor_fools_signVal (fun i : Fin 0 => i.elim0) (by norm_num) (fun i => i.elim0)
      (const_mem_lowDegree 0 1), ?_⟩
  have h1 := viola_xor_fools_signVal (fun _ : Fin 1 => U) le_rfl
    (fun _ => isSmallBias_uniformOfFintype) (bitVal_mem_lowDegree (R := ZMod 2) (0 : Fin 2))
  exact h1.mono (by norm_num)

/-- Non-uniform distribution-level witness of `viola_xor_fools_signVal` and
`viola_xor_fools_lowDegree` at `d = 2` (exact `2 ^ -(d - 1) = 1 / 2` exponent): XORing two copies
of the strictly non-uniform mixture `p · δ₀ + (1 - p) · U₃` (`p = 1 / 4096`) fools `x₀ · x₁`
within `9 * (1 / 4096) ^ (1 / 2) = 9 / 64 ≤ 1 / 4` (`signVal`) and `9 / 128 ≤ 1 / 8` (`bitVal`,
around exact uniform mean `1 / 4`). -/
example :
    let p : unitInterval := ⟨1 / 4096, by norm_num, by norm_num⟩
    let D : PMF (BitString 3) := (Probability.PMF.coin p).bind fun b =>
      if b then PMF.pure 0 else PMF.uniformOfFintype (BitString 3)
    let X : Fin 2 → PMF (BitString 3) := fun _ => D
    let quad : BitString 3 → ZMod 2 := monomial (ZMod 2) ({0, 1} : Finset (Fin 3))
    D ≠ PMF.uniformOfFintype (BitString 3) ∧
    Fools (xorDist X) (1 / 4) (fun x => signVal (bitEquiv (quad x))) ∧
    |∑ x : BitString 3, (xorDist X x).toReal * bitVal ℝ (bitEquiv (quad x)) - 1 / 4| ≤ 1 / 8 := by
  intro p D X quad
  have hbias {S : Finset (Fin 3)} (hS : S.Nonempty) : bias D S = (p : ℝ) := by
    rw [bias, Probability.PMF.sum_bind_mul, Fintype.sum_bool]
    simp only [Probability.PMF.coin_apply_toReal, ite_true, Bool.false_eq_true, ite_false]
    have h0 : ∑ x : BitString 3, (PMF.pure (0 : BitString 3) x).toReal * chi ℝ S x = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [PMF.pure_apply, chi, Bool.zero_eq_false]
      · intro x _ hx; simp [PMF.pure_apply, hx]
      · intro h; exact absurd (mem_univ 0) h
    have hu : ∑ x : BitString 3,
        ((PMF.uniformOfFintype (BitString 3)) x).toReal * chi ℝ S x = 0 := by
      rw [sum_uniformOfFintype_mul, expect_chi, ite_eq_right hS.ne_empty]
    rw [h0, hu]; ring
  have hsb : IsSmallBias (p : ℝ) D := fun S hS => by
    rw [hbias hS, abs_of_nonneg p.property.1]
  have hne : D ≠ PMF.uniformOfFintype (BitString 3) := by
    intro heq
    have h1 := hbias (S := {0}) (singleton_nonempty _)
    rw [heq, bias_uniformOfFintype, ite_eq_right (singleton_nonempty _).ne_empty] at h1
    dsimp only [p] at h1; norm_num at h1
  have hmem : quad ∈ lowDegree (ZMod 2) (Fin 3) 2 :=
    monomial_mem_lowDegree (by decide : #({0, 1} : Finset (Fin 3)) ≤ 2)
  have hpow : (1 / 4096 : ℝ) ^ ((1 / 2 : ℝ) ^ (2 - 1)) = 1 / 64 := by
    have h64 : (1 / 4096 : ℝ) = (1 / 64 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, h64, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hexp : (𝔼 x : BitString 3, bitVal ℝ (bitEquiv (quad x))) = 1 / 4 := by
    have hcard : #(univ.filter fun x : BitString 3 => bitEquiv (quad x) = true) = 2 := by
      have heq : (univ.filter fun x : BitString 3 => bitEquiv (quad x) = true) =
          ({fun i => i == 0 || i == 1, fun _ => true} : Finset (BitString 3)) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, quad, bitEquiv,
          RingEquiv.coe_mk, Equiv.coe_fn_mk, decide_eq_true_eq, monomial_apply]
        constructor
        · intro h
          split_ifs at h with hall
          · by_cases hx2 : x 2 = true
            · right; ext i; fin_cases i <;> simp [hall 0 (by decide), hall 1 (by decide), hx2]
            · left; ext i; fin_cases i <;>
                simp [hall 0 (by decide), hall 1 (by decide), Bool.eq_false_iff.2 hx2]
          · simp at h
        · rintro (rfl | rfl) <;> simp
      rw [heq, card_pair (by decide)]
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ x : BitString 3, bitVal ℝ (bitEquiv (quad x)) =
        (#(univ.filter fun x : BitString 3 => bitEquiv (quad x) = true) : ℝ) := by
      simp [bitVal, Finset.sum_boole]
    rw [hsum, hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hsgn := viola_xor_fools_signVal X p.property.1 (fun _ => hsb) hmem
  have hbit := viola_xor_fools_lowDegree X p.property.1 (fun _ => hsb) hmem
  refine ⟨hne, hsgn.mono (by dsimp only [p]; rw [hpow]; norm_num), ?_⟩
  rw [Fools, hexp] at hbit
  exact hbit.trans (by dsimp only [p]; rw [hpow]; norm_num)

/-- Strictly compressing (`64 < 100`) witness of the concrete algebraic generator `violaGen` at
`n = 100`, `d = 2`, `m = 16`: for any finite field `F` with additive encoding
`bits : F ≃+ BitString 16`, `violaGen bits 100 2` stretches `64` bits to `100` bits and fools every
degree-`≤ 2` `ZMod 2`-polynomial within error `< 2 / 3 < 1`. -/
example {F : Type*} [Field F] (bits : F ≃+ BitString 16)
    {p : BitString 100 → ZMod 2} (hp : p ∈ lowDegree (ZMod 2) (Fin 100) 2) :
    2 * 2 * 16 < 100 ∧
    Fools ((PMF.uniformOfFintype (BitString (2 * 2 * 16))).map (violaGen bits 100 2))
      (2 / 3) (fun x => signVal (bitEquiv (p x))) := by
  refine ⟨by decide, (violaGen_fools_signVal bits 100 2 hp).mono ?_⟩
  have h1 : (((100 - 1 : ℕ) : ℝ) / 2 ^ 16) ≤ (1 / 24 : ℝ) ^ (2 : ℕ) := by norm_num
  have h2 : (((100 - 1 : ℕ) : ℝ) / 2 ^ 16) ^ ((1 / 2 : ℝ) ^ (2 - 1)) ≤ 1 / 24 := by
    calc (((100 - 1 : ℕ) : ℝ) / 2 ^ 16) ^ ((1 / 2 : ℝ) ^ (2 - 1))
        ≤ ((1 / 24 : ℝ) ^ (2 : ℕ)) ^ ((1 / 2 : ℝ) ^ (2 - 1)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 1 / 24 := by
          rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
  linarith

/-- Concrete instantiation of the existential powering-backed corollary
`exists_violaPRG_fools_lowDegree` at `n = 3, d = 2, δ = 1 / 4`. -/
example :
    ∃ (s : ℕ) (G : BitString s → BitString 3),
      0 < s ∧
      Fools ((PMF.uniformOfFintype (BitString s)).map G) (1 / 4)
        (fun x => signVal (bitEquiv (monomial (ZMod 2) ({0, 1} : Finset (Fin 3)) x))) ∧
      Fools ((PMF.uniformOfFintype (BitString s)).map G) (1 / 8)
        (fun x => bitVal ℝ (bitEquiv (monomial (ZMod 2) ({0, 1} : Finset (Fin 3)) x))) := by
  obtain ⟨G, hsgn, hbit⟩ := exists_violaPRG_fools_lowDegree 3 2 (by norm_num : (0 : ℝ) < 1 / 4)
  have hmem : monomial (ZMod 2) ({0, 1} : Finset (Fin 3)) ∈ lowDegree (ZMod 2) (Fin 3) 2 :=
    monomial_mem_lowDegree (by decide : #({0, 1} : Finset (Fin 3)) ≤ 2)
  exact ⟨_, G, Nat.mul_pos (by decide) (Nat.succ_pos _), hsgn _ hmem,
    (hbit _ hmem).mono (by norm_num)⟩

end CslibFrontierTests.Probability.SmallBias.ViolaLowDegree
