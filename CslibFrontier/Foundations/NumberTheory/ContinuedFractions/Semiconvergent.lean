/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/DiophantineApproximation/`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Rat.LimitDenominator
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Data.Rat.Floor
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Foundations.NumberTheory.ContinuedFractions.BestApproximation
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity

/-!
# Best approximations are convergents or semiconvergents

Let `x` be rational, `M ≥ 1`, and let `a / b` be the last convergent of the continued fraction of
`x` with `b ≤ M`. Write `p, q` for the previous continuants (`1, 0` before the zeroth convergent).
The *semiconvergent* `(p + j * a) / (q + j * b)` with `j = ⌊(M - q) / b⌋` has the largest
denominator at most `M` among the fractions of this form. Every best approximation of `x` with
denominator at most `M` is one of these two fractions.

The proof shows that the two fractions are the neighbours of `x` in the Farey sequence of order `M`
(`Cslib.ForMathlib.Rat.IsFareyBracket`): they are unimodular, their denominators sum to more than
`M`, and they lie on either side of `x` because `j` is at most the complete quotient of `x` at this
index.

## Main results

* `Cslib.ForMathlib.Rat.isFareyBracket_convergent_semiconvergent`: the convergent and the
  semiconvergent are the Farey neighbours of `x`, in one of the two orders.
* `Cslib.ForMathlib.Rat.exists_dens_le_and_lt_dens_succ`: for `M ≥ 1` the last convergent with
  denominator at most `M` exists.
* `Cslib.ForMathlib.Rat.IsBestApprox.eq_convs_or_eq_semiconvergent`: a best approximation is the
  last convergent with denominator at most `M`, or the semiconvergent.
-/

public section

open GenContFract (of)

namespace Cslib.ForMathlib.Rat

/-- Let `p, q` and `a, b` be the consecutive integer continuants of `x` at an index `n`, with
`b ≤ M` and the next continuant denominator greater than `M`. Then the convergent `a / b` and the
semiconvergent `(p + j * a) / (q + j * b)`, for `j = (M - q) / b`, are the neighbours of `x` in the
Farey sequence of order `M`. Which one is on the left depends on the parity of `n`. -/
theorem isFareyBracket_convergent_semiconvergent {x : ℚ} {M n : ℕ}
    (hn : (of x).dens n ≤ M) (hnext : M < (of x).dens (n + 1)) :
    ∃ (p a : ℤ) (q b : ℕ), (of x).contsAux n = ⟨p, q⟩ ∧ (of x).contsAux (n + 1) = ⟨a, b⟩ ∧ q ≤ M ∧
      (IsFareyBracket x M a b (p + ((M - q) / b : ℕ) * a) (q + (M - q) / b * b) ∨
        IsFareyBracket x M (p + ((M - q) / b : ℕ) * a) (q + (M - q) / b * b) a b) := by
  have hterm : ¬ (of x).TerminatedAt n := fun h =>
    (hn.trans_lt hnext).ne' (GenContFract.dens_stable_of_terminated n.le_succ h)
  obtain ⟨p, q, a, b, t, hpq, hab, hdet, ht, hx, hdens⟩ := GenContFract.exists_tail x hterm
  have hb : (of x).dens n = (b : ℚ) := by
    rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hab]
  have hbpos : 0 < b := by exact_mod_cast hb ▸ GenContFract.dens_pos x n
  have hbM : b ≤ M := by exact_mod_cast hb ▸ hn
  have hq : 0 ≤ q ∧ q ≤ b := by
    rcases n with _ | m
    · simp only [GenContFract.zeroth_contAux_eq_one_zero, GenContFract.Pair.mk.injEq] at hpq
      have : q = 0 := by exact_mod_cast hpq.2.symm
      omega
    · have hqm : (of x).dens m = (q : ℚ) := by
        rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hpq]
      have h₁ := GenContFract.dens_pos x m
      have h₂ := GenContFract.of_den_mono (v := x) (n := m)
      rw [hqm] at h₁ h₂
      rw [hb] at h₂
      exact ⟨by exact_mod_cast h₁.le, by exact_mod_cast h₂⟩
  have hnext' : (M : ℤ) < q + ⌊t⌋ * b := by exact_mod_cast hdens ▸ hnext
  obtain ⟨hq0, hqb⟩ := hq
  lift q to ℕ using hq0
  lift b to ℕ using hbpos.le
  simp only [Int.cast_natCast] at hpq hab hx
  refine ⟨p, a, q, b, hpq, hab, by omega, ?_⟩
  norm_cast at hbpos hqb hbM
  set j := (M - q) / b with hj
  have hj₁ : j * b ≤ M - q := Nat.div_mul_le_self _ _
  have hj₂ : M - q < j * b + b := Nat.lt_div_mul_add hbpos
  -- The coefficient `j` is at most the complete quotient `t`.
  have hjt : (j : ℚ) ≤ t := by
    have hjb : (j : ℤ) * b < ⌊t⌋ * b := by
      have : (q : ℤ) + j * b ≤ M := by exact_mod_cast (by omega : q + j * b ≤ M)
      linarith
    exact (by exact_mod_cast (lt_of_mul_lt_mul_right hjb (by positivity)).le :
      (j : ℚ) ≤ (⌊t⌋ : ℤ)).trans (Int.floor_le t)
  have hd : 0 < q + j * b := by
    by_contra! h
    have : b ≤ j * b := Nat.le_mul_of_pos_left _ ((Nat.one_le_div_iff hbpos).2 (by omega))
    omega
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hbpos
  have hdQ : (0 : ℚ) < q + j * b := by exact_mod_cast hd
  have hD : (0 : ℚ) < q + t * b := by nlinarith
  -- Signed distances from `x` to the two fractions, with `ε = p * b - q * a = ± 1`.
  have e₁ : x - a / b = (p * b - q * a) / (b * (q + t * b)) := by
    grind
  have e₂ : x - (p + j * a) / (q + j * b) =
      -((p * b - q * a) * (t - j)) / ((q + j * b) * (q + t * b)) := by
    rw [hx, div_sub_div _ _ hD.ne' hdQ.ne']
    congr 1 <;> ring
  rcases (abs_eq zero_le_one).1 hdet with h | h
  · rw [show (p : ℚ) * b - q * a = 1 by exact_mod_cast h] at e₁ e₂
    refine Or.inl ⟨hbpos, hd, hbM, by omega, by omega, by grind,
      sub_nonneg.1 (e₁ ▸ by positivity), ?_⟩
    push_cast
    exact sub_nonpos.1 (e₂ ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  · rw [show (p : ℚ) * b - q * a = -1 by exact_mod_cast h] at e₁ e₂
    refine Or.inr ⟨hd, hbpos, by omega, hbM, by omega, by grind, ?_,
      sub_nonpos.1 (e₁ ▸ div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))⟩
    push_cast
    exact sub_nonneg.1 (e₂ ▸ div_nonneg (by linarith) (by positivity))

/-- For `M ≥ 1` a rational has a last convergent with continuant denominator at most `M`: the
expansion terminates there, or the next denominator is greater than `M`. -/
theorem exists_dens_le_and_lt_dens_succ (x : ℚ) {M : ℕ} (hM : 0 < M) :
    ∃ n, (of x).dens n ≤ M ∧ ((of x).TerminatedAt n ∨ M < (of x).dens (n + 1)) := by
  by_contra! h
  have hle : ∀ n, (of x).dens n ≤ M := fun n => by
    induction n with
    | zero => rw [GenContFract.zeroth_den_eq_one]; exact_mod_cast hM
    | succ n ih => exact (h n ih).2
  obtain ⟨n, hn⟩ := GenContFract.terminates_of_rat x
  exact (h n (hle n)).1 hn

/-- **Best approximations are convergents or semiconvergents.** Let the `n`th convergent be the last
one of `x` with continuant denominator at most `M`: either the expansion terminates at `n`, or the
next denominator is greater than `M`. Every best approximation of `x` with denominator at most `M`
is this convergent, or the semiconvergent `(p + j * a) / (q + j * b)`, where `p, q` and `a, b` are
the continuants before and at `n`, and `j = ⌊(M - q) / b⌋`. For `n = 0` the previous continuants
are `p, q = 1, 0`. -/
theorem IsBestApprox.eq_convs_or_eq_semiconvergent {x r : ℚ} {M n : ℕ} (hr : IsBestApprox x M r)
    (hn : (of x).dens n ≤ M) (hnext : (of x).TerminatedAt n ∨ M < (of x).dens (n + 1)) :
    let prev := (of x).contsAux n
    let j := ⌊(M - prev.b) / (of x).dens n⌋₊
    r = (of x).convs n ∨
      r = (prev.a + j * (of x).nums n) / (prev.b + j * (of x).dens n) := by
  intro prev j
  by_cases hterm : (of x).TerminatedAt n
  · left
    obtain ⟨a, b, hab⟩ := GenContFract.exists_int_contsAux_eq x (n + 1)
    have hb : (of x).dens n = (b : ℚ) := by
      rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hab]
    have hbpos : 0 < b := by exact_mod_cast hb ▸ GenContFract.dens_pos x n
    have hbM : b ≤ M := by exact_mod_cast hb ▸ hn
    have hx : x = (a : ℚ) / b := by
      conv_lhs => rw [GenContFract.of_correctness_of_terminatedAt hterm]
      rw [GenContFract.conv_eq_conts_a_div_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hab]
    have hden : x.den ≤ M := by
      have : x.den ≤ b.natAbs := by
        conv_lhs => rw [hx]
        exact Rat.den_intCast_div_le a hbpos.ne'
      omega
    have h := hr.2 x hden
    rw [sub_self, abs_zero] at h
    rw [← GenContFract.of_correctness_of_terminatedAt hterm]
    linarith [abs_eq_zero.1 (le_antisymm h (abs_nonneg _))]
  · obtain ⟨p, a, q, b, hpq, hab, hqM, hF⟩ :=
      isFareyBracket_convergent_semiconvergent hn (hnext.resolve_left hterm)
    have hnum : (of x).nums n = a := by
      rw [GenContFract.num_eq_conts_a, GenContFract.nth_cont_eq_succ_nth_contAux, hab]
    have hden : (of x).dens n = b := by
      rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hab]
    have hj : j = (M - q) / b := by
      simp only [j, prev, hpq, hden]
      rw [← Nat.cast_sub hqM, Nat.floor_div_eq_div]
    rw [GenContFract.conv_eq_num_div_den, hj, hnum, hden]
    simp only [prev, hpq]
    generalize (M - q) / b = k at hF
    rcases hF with F | F
    · simpa using hr.eq_or_eq_of_isFareyBracket F
    · simpa using (hr.eq_or_eq_of_isFareyBracket F).symm

end Cslib.ForMathlib.Rat
