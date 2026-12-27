/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Large 3-AP-free sets modulo `p`

The hashing step of the laser method needs a large subset `B` of `ZMod p` with no nontrivial
three-term arithmetic progression ([Coppersmith and Winograd][CoppersmithWinograd1990], §4,
p. 257, equation (4); [Le Gall][LeGall2014], arXiv:1401.7714v1, Appendix A.2, Lemma A.2, which
states such a bound without proof). For every `p = n + 1`, a 3-AP-free set of natural numbers
below `n / 2` stays 3-AP-free in `ZMod p`, since `2 ⌊n / 2⌋ ≤ n` and so no wrap-around can
occur; Mathlib has this as `Fin.addRothNumber_eq_rothNumberNat`. Behrend's construction
([Behrend][Behrend1946], in Mathlib as `Behrend.roth_lower_bound`) then gives such a set of size
at least
`(n / 2) exp(−4 √(log (n / 2)))`.

The same two steps are `OmegaBound.CW90.apFree_zmod_image` and `OmegaBound.CW90.exists_apFree_zmod`
(for the modulus written `2 M₀ + 1`) in J. Zuiddam's Lean formalization [Zuiddam2026OmegaLean]
(Apache 2.0). The proof here goes through Mathlib's `addRothNumber_spec` and
`Fin.addRothNumber_eq_rothNumberNat`.

## Main results

* `Cslib.Combinatorics.Additive.exists_threeAPFree_zmod_card_ge`: a 3-AP-free subset of `ZMod p`
  of size at least `p exp(−4 √(log p)) / 3`, for every `p`.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §4
* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  Appendix A.2
* [F. A. Behrend, *On sets of integers which contain no three terms in arithmetical
  progression*][Behrend1946]
* [J. Zuiddam, *A Lean 4 proof that ω < 2.371339*][Zuiddam2026OmegaLean], file CW90Hash.lean
-/

public section

namespace Cslib.Combinatorics.Additive

open Finset

/-- **A 3-AP-free set modulo `n + 1`** ([Coppersmith and Winograd][CoppersmithWinograd1990], §4,
p. 257, equation (4)): there is a 3-AP-free subset of `ZMod (n + 1)` with
`rothNumberNat (n / 2)` elements, from Mathlib's `Fin.addRothNumber_eq_rothNumberNat`. -/
private theorem exists_threeAPFree_zmod (n : ℕ) :
    ∃ B : Finset (ZMod (n + 1)), ThreeAPFree (B : Set (ZMod (n + 1))) ∧
      B.card = rothNumberNat (n / 2) := by
  obtain ⟨B, -, hcard, hB⟩ := addRothNumber_spec (Iio (⟨n / 2, by omega⟩ : Fin (n + 1)))
  exact ⟨B, hB, hcard.trans (Fin.addRothNumber_eq_rothNumberNat (show 2 * (n / 2) ≤ n by omega))⟩

/-- For `p ≥ 2`, `exp (−4 √(log p)) ≤ 3 / 4`. -/
private theorem exp_neg_four_sqrt_log_le {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-4 * Real.sqrt (Real.log p)) ≤ 3 / 4 := by
  have hL : (1 / 12 : ℝ) ^ 2 ≤ Real.log p := by
    have := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast hp)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hs : 1 / 12 ≤ Real.sqrt (Real.log p) := Real.le_sqrt_of_sq_le hL
  rw [neg_mul, Real.exp_neg]
  refine inv_le_of_inv_le₀ (by norm_num) ?_
  linarith [Real.add_one_le_exp (4 * Real.sqrt (Real.log p))]

/-- **Behrend's bound modulo `p`** ([Behrend][Behrend1946], via `Behrend.roth_lower_bound`): for
every `p` there is a 3-AP-free subset of `ZMod p` with at least `p exp(−4 √(log p)) / 3`
elements. -/
theorem exists_threeAPFree_zmod_card_ge (p : ℕ) :
    ∃ B : Finset (ZMod p), ThreeAPFree (B : Set (ZMod p)) ∧
      (p : ℝ) * Real.exp (-4 * Real.sqrt (Real.log p)) / 3 ≤ B.card := by
  have hE : Real.exp (-4 * Real.sqrt (Real.log p)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by nlinarith [Real.sqrt_nonneg (Real.log p)])
  rcases Nat.lt_or_ge p 5 with hp | hp
  · rcases Nat.eq_zero_or_pos p with rfl | hp0
    · exact ⟨∅, by simp, by simp⟩
    refine ⟨{0}, by simp [threeAPFree_singleton], ?_⟩
    rw [card_singleton, Nat.cast_one, div_le_one (by norm_num)]
    rcases Nat.lt_or_ge p 2 with hp1 | hp2
    · cast_nlinarith [(by omega : p ≤ 1), Real.exp_pos (-4 * Real.sqrt (Real.log p))]
    · cast_nlinarith [(by omega : p ≤ 4), exp_neg_four_sqrt_log_le hp2,
        Real.exp_pos (-4 * Real.sqrt (Real.log p))]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨B, hB, hcard⟩ := exists_threeAPFree_zmod n
  refine ⟨B, hB, ?_⟩
  rw [hcard]
  refine le_trans ?_ (Behrend.roth_lower_bound (N := n / 2))
  have hM : ((n + 1 : ℕ) : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n + 1 ≤ n / 2 * 3)
  have hM1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
  have hlog : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (by omega : n / 2 ≤ n + 1))
  have hexp : Real.exp (-4 * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ))) ≤
      Real.exp (-4 * Real.sqrt (Real.log ((n / 2 : ℕ) : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have := Real.sqrt_le_sqrt hlog
    linarith
  calc ((n + 1 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ))) / 3
      = ((n + 1 : ℕ) : ℝ) / 3 * Real.exp (-4 * Real.sqrt (Real.log ((n + 1 : ℕ) : ℝ))) := by
        ring
    _ ≤ ((n / 2 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log ((n / 2 : ℕ) : ℝ))) :=
        mul_le_mul hM hexp (Real.exp_pos _).le (by linarith)

end Cslib.Combinatorics.Additive
