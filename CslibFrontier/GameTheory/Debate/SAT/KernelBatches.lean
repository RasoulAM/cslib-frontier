/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.KernelRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import CslibFrontier.GameTheory.Debate.SAT.KernelBound
import CslibFrontier.GameTheory.Debate.SAT.KernelTail

/-!
# Finite range of the lopsided kernel estimate

For Lemma A.3 of [HeckettCostaWaldchen2026, p. 36], the two outer tails
of the kernel sum move in opposite directions as the size increases. On each block
the left endpoint bounds the small weights and the right endpoint bounds the large
weights, with widened cutoffs. The 25 checks imply
`lopsidedSum_le_of_lt_four_thousand`, which combines with the analytic estimate
to give `lopsidedSum_le`.

The rounding is upwards at every step, at scale `2 ^ 384`.

## Main results

* `lopsidedSum_le`

## References

* [HeckettCostaWaldchen2026, A.6, proof of Lemma A.3, p. 36]
-/

public section
namespace Cslib.GameTheory.Debate.SAT

open Finset
noncomputable section

variable {N : ℕ}

private def Checked (a b : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, a ≤ n → n < b →
    (∑ t ∈ (Icc 1 (n / 3)).filter (fun t => 40 * t < 9 * n ∨ 11 * n < 40 * t),
      kernelTerm n t) ≤ 1 / 800

private theorem raise_size {n k : ℕ} (h : k ≤ n) :
    ((n + 1).choose k : ℚ) = n.choose k * (n + 1 : ℚ) / (n + 1 - k : ℚ) := by
  have hh : (k : ℚ) ≤ n := by exact_mod_cast h
  apply (eq_div_iff (by linarith : (n : ℚ) + 1 - k ≠ 0)).2
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← Nat.cast_sub (by omega : k ≤ n + 1)]
  exact_mod_cast (Nat.choose_mul_succ_eq n k).symm

private theorem size_step {n t : ℕ} (ht : 3 * t ≤ n) :
    let u := (n : ℚ) + 1
    kernelTerm (n + 1) t * ((u - 3 * t) * (3 * u - 1) * (3 * u - 2)) =
      kernelTerm n t * (u * (3 * u - 6 * t - 1) * (3 * u - 6 * t - 2)) := by
  dsimp only
  unfold kernelTerm
  rw [raise_size (by omega : 2 * t ≤ n), raise_size ht,
    show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega,
    raise_size (by omega : 6 * t ≤ 3 * n + 1 + 1),
    raise_size (by omega : 6 * t ≤ 3 * n + 1),
    raise_size (by omega : 6 * t ≤ 3 * n)]
  push_cast
  have h : 3 * (t : ℚ) ≤ n := by exact_mod_cast ht
  have ha : 0 < (n : ℚ) + 1 - 2 * t := by linarith
  have hb : 0 < (n : ℚ) + 1 - t * 3 := by linarith
  have hc : 0 < ((3 * n).choose (6 * t) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 6 * t ≤ 3 * n)
  rw [show 3 * (n : ℚ) + 1 + 1 + 1 = 3 * (n + 1) by ring,
    show 3 * ((n : ℚ) + 1) - 6 * t = 3 * (n + 1 - 2 * t) by ring]
  field_simp [hb.ne']
  ring

private theorem size_change {n t : ℕ} (ht : 3 * t ≤ n) :
    let u := (n : ℚ) + 1
    (kernelTerm (n + 1) t - kernelTerm n t) * ((u - 3 * t) * (3 * u - 1) * (3 * u - 2)) =
      kernelTerm n t * (3 * t * (3 * u * (4 * t - u - 1) + 2)) := by
  dsimp only
  rw [sub_mul, size_step ht]
  ring

private theorem size_denom_pos {n t : ℕ} (ht : 3 * t ≤ n) :
    let u := (n : ℚ) + 1
    0 < (u - 3 * t) * (3 * u - 1) * (3 * u - 2) := by
  have h : 3 * (t : ℚ) ≤ n := by exact_mod_cast ht
  dsimp only
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private theorem left_le {L n t : ℕ} (h : L ≤ n) (ht : 4 * t ≤ L) :
    kernelTerm n t ≤ kernelTerm L t := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have hs : 3 * t ≤ n := by omega
    apply sub_nonpos.mp
    apply le_of_mul_le_mul_right _ (size_denom_pos hs)
    rw [zero_mul, size_change hs]
    refine mul_nonpos_of_nonneg_of_nonpos (kernelTerm_nonneg n t)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    have hh : 4 * (t : ℚ) ≤ n := by exact_mod_cast ht.trans hn
    nlinarith

private theorem right_le {n R t : ℕ} (h : n ≤ R) (hs : 3 * t ≤ n) (ht : R < 4 * t) :
    kernelTerm n t ≤ kernelTerm R t := by
  induction R, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine (ih (by omega)).trans ?_
    apply sub_nonneg.mp
    apply le_of_mul_le_mul_right _ (size_denom_pos (hs.trans hm))
    rw [zero_mul, size_change (hs.trans hm)]
    refine mul_nonneg (kernelTerm_nonneg m t) (mul_nonneg (by positivity) ?_)
    have hh : (m : ℚ) + 1 + 1 ≤ 4 * t := by exact_mod_cast ht
    nlinarith

private theorem outside_le {L R n : ℕ} (lo : L ≤ n) (hi : n ≤ R) (hs : 10 * R ≤ 11 * L) :
    (∑ t ∈ (Icc 1 (n / 3)).filter (fun t => 40 * t < 9 * n ∨ 11 * n < 40 * t),
      kernelTerm n t) ≤
    (∑ t ∈ (Icc 1 (L / 3)).filter (fun t => 40 * t < 9 * R), kernelTerm L t) +
    (∑ t ∈ (Icc 1 (R / 3)).filter (fun t => 11 * L < 40 * t), kernelTerm R t) := by
  let S := (Icc 1 (n / 3)).filter (fun t => 40 * t < 9 * n ∨ 11 * n < 40 * t)
  rw [← sum_filter_add_sum_filter_not S (fun t => 40 * t < 9 * n)]
  apply add_le_add
  · refine (sum_le_sum (g := kernelTerm L) ?_).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => kernelTerm_nonneg L i))
    · intro t ht
      simp only [S, mem_filter, mem_Icc] at ht
      exact left_le lo (by omega)
    · intro t ht
      simp only [S, mem_filter, mem_Icc] at ht ⊢
      omega
  · refine (sum_le_sum (g := kernelTerm R) ?_).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => kernelTerm_nonneg R i))
    · intro t ht
      simp only [S, mem_filter, mem_Icc] at ht
      exact right_le hi (by omega) (by omega)
    · intro t ht
      simp only [S, mem_filter, mem_Icc] at ht ⊢
      omega

open KernelBound in
private def endpointSum (L R D : ℕ) :=
  loopOn (fun t => 40 * t < 9 * R) L (L / 3) 0 D 0 +
  loopOn (fun t => 11 * L < 40 * t) R (R / 3) 0 D 0

private theorem block {L R : ℕ} (h : 10 * R ≤ 11 * L ∧
    800 * endpointSum L R (2 ^ 384) ≤ 2 ^ 384) : Checked L (R + 1) := by
  intro n lo hi
  apply (outside_le lo (Nat.le_of_lt_succ hi) h.1).trans
  let D : ℕ := 2 ^ 384
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < D)
  rw [mul_add]
  refine (add_le_add (KernelBound.sum_le_loopOn _ _ _) (KernelBound.sum_le_loopOn _ _ _)).trans ?_
  rw [← Nat.cast_add]
  change (endpointSum L R D : ℚ) ≤ D * (1 / 800 : ℚ)
  have hc : 800 * (endpointSum L R D : ℚ) ≤ D := by exact_mod_cast h.2
  linarith

private theorem join {a b c : ℕ} (left : Checked a b) (right : Checked b c) :
    Checked a c := by
  intro n lo hi
  rcases lt_or_ge n b with h | h
  · exact left lo h
  · exact right h hi

private theorem b2000 : Checked 2000 2023 := block (R := 2022) (by decide +kernel)
private theorem b2023 : Checked 2023 2049 := block (R := 2048) (by decide +kernel)
private theorem b2049 : Checked 2049 2076 := block (R := 2075) (by decide +kernel)
private theorem b2076 : Checked 2076 2107 := block (R := 2106) (by decide +kernel)
private theorem b2107 : Checked 2107 2143 := block (R := 2142) (by decide +kernel)
private theorem b2143 : Checked 2143 2183 := block (R := 2182) (by decide +kernel)
private theorem b2183 : Checked 2183 2227 := block (R := 2226) (by decide +kernel)
private theorem b2227 : Checked 2227 2275 := block (R := 2274) (by decide +kernel)
private theorem b2275 : Checked 2275 2325 := block (R := 2324) (by decide +kernel)
private theorem b2325 : Checked 2325 2383 := block (R := 2382) (by decide +kernel)
private theorem b2383 : Checked 2383 2445 := block (R := 2444) (by decide +kernel)
private theorem b2445 : Checked 2445 2512 := block (R := 2511) (by decide +kernel)
private theorem b2512 : Checked 2512 2583 := block (R := 2582) (by decide +kernel)
private theorem b2583 : Checked 2583 2663 := block (R := 2662) (by decide +kernel)
private theorem b2663 : Checked 2663 2747 := block (R := 2746) (by decide +kernel)
private theorem b2747 : Checked 2747 2840 := block (R := 2839) (by decide +kernel)
private theorem b2840 : Checked 2840 2940 := block (R := 2939) (by decide +kernel)
private theorem b2940 : Checked 2940 3048 := block (R := 3047) (by decide +kernel)
private theorem b3048 : Checked 3048 3165 := block (R := 3164) (by decide +kernel)
private theorem b3165 : Checked 3165 3290 := block (R := 3289) (by decide +kernel)
private theorem b3290 : Checked 3290 3426 := block (R := 3425) (by decide +kernel)
private theorem b3426 : Checked 3426 3574 := block (R := 3573) (by decide +kernel)
private theorem b3574 : Checked 3574 3732 := block (R := 3731) (by decide +kernel)
private theorem b3732 : Checked 3732 3903 := block (R := 3902) (by decide +kernel)
private theorem b3903 : Checked 3903 4000 := block (R := 3999) (by decide +kernel)

private theorem group0 : Checked 2000 2143 :=
  join b2000 (join b2023 (join b2049 (join b2076 b2107)))

private theorem group1 : Checked 2143 2383 :=
  join b2143 (join b2183 (join b2227 (join b2275 b2325)))

private theorem group2 : Checked 2383 2747 :=
  join b2383 (join b2445 (join b2512 (join b2583 b2663)))

private theorem group3 : Checked 2747 3290 :=
  join b2747 (join b2840 (join b2940 (join b3048 b3165)))

private theorem group4 : Checked 3290 4000 :=
  join b3290 (join b3426 (join b3574 (join b3732 b3903)))

private theorem finite_range : Checked 2000 4000 :=
  join group0 (join group1 (join group2 (join group3 group4)))

/-- The sum of nonzero terms outside the closed balance interval is at most `1 / 800`
for sizes 2000 through 3999. The computation rounds up with 384 fractional bits. -/
private theorem lopsidedSum_le_of_lt_four_thousand (lo : 2000 ≤ N) (hi : N < 4000) :
    (∑ t ∈ (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t),
      kernelTerm N t) ≤ 1 / 800 :=
  finite_range lo hi


/-- The sum over positive weights outside the closed balance interval is at most 1/800. -/
theorem lopsidedSum_le (hN : 2000 ≤ N) :
    (∑ t ∈ (Icc 1 (N / 3)).filter (fun t => 40 * t < 9 * N ∨ 11 * N < 40 * t),
      kernelTerm N t) ≤ 1 / 800 := by
  by_cases h : 4000 ≤ N
  · exact lopsidedSum_le_of_four_thousand h
  exact lopsidedSum_le_of_lt_four_thousand hN (lt_of_not_ge h)

end

end Cslib.GameTheory.Debate.SAT
