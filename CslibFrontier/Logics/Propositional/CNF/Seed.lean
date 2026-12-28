/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Coding
import CslibFrontier.Foundations.Data.BitString.Agree
import Mathlib.Algebra.BigOperators.Field

/-!
# Unit clauses and random seeds for CNF

Process coordinates in increasing order of rank. A clause demands a value if
its other literals have already become false. A successful run follows every
demand, and uses its seed at exactly the coordinates with no demand. This
describes the execution by its trace, without constructing residual formulas.
Conflicting demands admit no output.

## Main definitions

* `Cslib.Logic.PL.CNF.Demands` records the residual unit clauses at one step.
* `Cslib.Logic.PL.CNF.IsSeedOutput` describes the non-aborting runs.
* `Cslib.Logic.PL.CNF.seedProb` averages over a uniform order and an independent uniform seed.

## Main results

* `Cslib.Logic.PL.CNF.IsSeedOutput.unique` gives determinism.
* `Cslib.Logic.PL.CNF.IsSeedOutput.eval_iff` characterizes satisfaction on a successful run.
* `Cslib.Logic.PL.CNF.seedProb_eq` counts seeds producing a given satisfying assignment.
* `Cslib.Logic.PL.CNF.two_mul_sum_forced_fraction_le` bounds the sum of forcing probabilities.
* `Cslib.Logic.PL.CNF.two_rpow_le_seedProb_mul` gives a separate geometric mean bound.
* `Cslib.Logic.PL.CNF.one_div_le_forced_fraction` bounds the chance of forcing a sensitive bit.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.17(a–d), p. 109.
* [R. Paturi, P. Pudlák, F. Zane, *Satisfiability coding lemma*][PaturiPudlakZane1999].
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF

open Finset

variable {n w : ℕ} {φ : CNF (Fin n)} {σ : Equiv.Perm (Fin n)} {r x y : BitString n}

/-- At the step for `i`, a residual clause is the single literal `(i,b)`.
Identical copies of the same literal count only once. -/
def Demands (φ : CNF (Fin n)) (σ : Equiv.Perm (Fin n)) (x : BitString n)
    (i : Fin n) (b : Bool) : Prop :=
  ∃ c ∈ φ, (i, b) ∈ c ∧ ∀ l ∈ c, l ≠ (i, b) → σ l.1 < σ i ∧ x l.1 ≠ l.2

/-- The graph of the non-aborting executions in Exercise 4.17.
Here `σ i` is the position of `i`, the inverse of the permutation in the book. -/
def IsSeedOutput (φ : CNF (Fin n)) (σ : Equiv.Perm (Fin n)) (r x : BitString n) : Prop :=
  ∀ i, (∀ b, φ.Demands σ x i b → x i = b) ∧
    ((¬ ∃ b, φ.Demands σ x i b) → x i = r i)

private theorem Demands.congr_prefix {i : Fin n} {b : Bool} (h : φ.Demands σ x i b)
    (he : ∀ j, σ j < σ i → x j = y j) : φ.Demands σ y i b := by
  obtain ⟨c, hc, hi, hr⟩ := h
  refine ⟨c, hc, hi, fun l hl hn => ?_⟩
  obtain ⟨hlt, hf⟩ := hr l hl hn
  exact ⟨hlt, (he _ hlt) ▸ hf⟩

/-- The first difference between two traces would have identical demands and seed. -/
theorem IsSeedOutput.unique (hx : φ.IsSeedOutput σ r x) (hy : φ.IsSeedOutput σ r y) :
    x = y := by
  by_contra hn
  have : Nonempty {i // x i ≠ y i} := nonempty_subtype.2 (Function.ne_iff.1 hn)
  obtain ⟨⟨i, hi⟩, hm⟩ := Finite.exists_min (fun i : {i // x i ≠ y i} => σ i)
  have he (j) (hj : σ j < σ i) : x j = y j := by_contra fun h => hj.not_ge (hm ⟨j, h⟩)
  apply hi
  by_cases hd : ∃ b, φ.Demands σ x i b
  · obtain ⟨b, hb⟩ := hd
    exact ((hx i).1 b hb).trans ((hy i).1 b (hb.congr_prefix he)).symm
  · refine ((hx i).2 hd).trans ((hy i).2 ?_).symm
    exact fun ⟨b, hb⟩ => hd ⟨b, hb.congr_prefix fun j hj => (he j hj).symm⟩

/-- **Exercise 4.17(a)** [O'Donnell][ODonnell2014]. The last variable of
each initially nonempty clause prevents a falsifying output. -/
theorem IsSeedOutput.eval_iff (h : φ.IsSeedOutput σ r x) : φ.eval x = true ↔ [] ∉ φ := by
  constructor
  · intro hx hnil
    have := (CNF.eval_eq_true_iff _ _).mp hx [] hnil
    simp at this
  intro hne
  refine (CNF.eval_eq_true_iff x φ).2 fun c hc => (Clause.eval_eq_true_iff x c).2 ?_
  by_contra! hf
  have hne' := (List.toFinset_nonempty_iff c).mpr fun he => hne (he ▸ hc)
  obtain ⟨⟨i, b⟩, hi, hlast⟩ := exists_max_image c.toFinset (fun l => σ l.1) hne'
  have hmem := List.mem_toFinset.mp hi
  refine hf _ hmem ((h i).1 b ⟨c, hc, hmem, fun l hl hn => ⟨?_, hf l hl⟩⟩)
  refine lt_of_le_of_ne (hlast l (List.mem_toFinset.mpr hl)) fun he => hn ?_
  have he' : l.1 = i := σ.injective he
  refine Prod.ext he' ?_
  have h₂ : x i ≠ l.2 := he' ▸ hf l hl
  exact (Bool.eq_not_of_ne h₂.symm).trans (Bool.eq_not_of_ne (hf _ hmem).symm).symm

/-- An initially empty clause is never a unit clause. The printed procedure
can return the seed on this unsatisfiable formula. -/
theorem empty_clause_seedOutput (σ : Equiv.Perm (Fin n)) (r : BitString n) :
    IsSeedOutput [[]] σ r r ∧ CNF.eval r [[]] = false := by
  simp [IsSeedOutput, Demands]

private theorem Demands.eq_of_eval {i : Fin n} {b : Bool} (h : φ.Demands σ x i b)
    (hx : φ.eval x = true) : x i = b := by
  obtain ⟨c, hc, _, hr⟩ := h
  obtain ⟨l, hl, he⟩ := (Clause.eval_eq_true_iff _ _).1 ((CNF.eval_eq_true_iff _ _).1 hx c hc)
  obtain rfl : l = (i, b) := by_contra fun hn => (hr l hl hn).2 he
  exact he

/-- On a non-aborting trace, the forced coordinates in the coding lemma are
exactly the steps at which the residual CNF contains a unit clause on that variable. -/
theorem IsSeedOutput.mem_forced_iff (h : φ.IsSeedOutput σ r x) (i : Fin n) :
    i ∈ φ.forced σ x ↔ ∃ b, φ.Demands σ x i b := by
  refine ⟨fun hi => ⟨x i, mem_forced.mp hi⟩, ?_⟩
  rintro ⟨b, hb⟩
  exact mem_forced.mpr (show φ.Demands σ x i (x i) from ((h i).1 b hb).symm ▸ hb)

/-- A satisfying assignment is produced precisely by the seeds agreeing off its
forced coordinates. In particular the assignment itself is such a seed. -/
theorem isSeedOutput_iff (hx : φ.eval x = true) :
    φ.IsSeedOutput σ r x ↔ r ∈ φ.agreeOffForced σ x := by
  simp only [agreeOffForced, mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    exact ((h i).2 (mt (h.mem_forced_iff i).mpr hi)).symm
  · intro h i
    exact ⟨fun _ hb => hb.eq_of_eval hx,
      fun hn => (h i fun hi => hn ⟨x i, mem_forced.mp hi⟩).symm⟩

/-- Running with a satisfying assignment as seed reproduces it, with the forced
coordinates recorded by `forced`. -/
theorem isSeedOutput_self (hx : φ.eval x = true) (σ : Equiv.Perm (Fin n)) :
    φ.IsSeedOutput σ x x :=
  (isSeedOutput_iff hx).mpr (mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩)

open scoped Classical in
/-- Probability of producing `x` for independent uniform order and seed. -/
noncomputable def seedProb (φ : CNF (Fin n)) (x : BitString n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (1 / n.factorial : ℝ) *
    ((#{r : BitString n | φ.IsSeedOutput σ r x} : ℝ) / 2 ^ n)

/-- **Exercise 4.17(b)** [O'Donnell][ODonnell2014]. Each of the unforced
coordinates costs one independent fair bit. -/
theorem seedProb_eq (hx : φ.eval x = true) :
    φ.seedProb x = ∑ σ : Equiv.Perm (Fin n), (1 / n.factorial : ℝ) *
      (1 / 2) ^ (n - (φ.forced σ x).card) := by
  classical
  refine sum_congr rfl fun σ _ => congrArg ((1 / n.factorial : ℝ) * ·) ?_
  have h : (univ.filter fun r => φ.IsSeedOutput σ r x) = φ.agreeOffForced σ x := by
    ext
    simp only [mem_filter, mem_univ, true_and, isSeedOutput_iff hx]
  rw [h, agreeOffForced, BitString.card_filter_forall_notMem_eq, Nat.cast_pow, Nat.cast_ofNat,
    div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity), ← pow_add, one_mul,
    Nat.add_sub_of_le (by simpa using card_le_univ (φ.forced σ x))]

private theorem two_pow_mul_seedProb_eq (hx : φ.eval x = true) :
    2 ^ n * φ.seedProb x =
      ∑ σ : Equiv.Perm (Fin n), (1 / n.factorial : ℝ) * 2 ^ (φ.forced σ x).card := by
  rw [seedProb_eq hx, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, div_pow, one_pow, ← mul_div_assoc, mul_one]
  congr 1
  rw [div_eq_iff (by positivity), ← pow_add,
    Nat.add_sub_of_le (by simpa using card_le_univ (φ.forced σ x))]

/-- **Exercise 4.17(c)** [O'Donnell][ODonnell2014]. Twice the sum of the
forcing probabilities is at most the scaled probability of the solution.
Apply `2m ≤ 2^m` to each order before averaging. -/
theorem two_mul_sum_forced_fraction_le (hx : φ.eval x = true) :
    2 * (∑ i, (#{σ : Equiv.Perm (Fin n) | i ∈ φ.forced σ x} : ℝ) / n.factorial) ≤
      2 ^ n * φ.seedProb x := by
  rw [← sum_div, ← Nat.cast_sum, sum_card_filter_mem_forced, Nat.cast_sum, sum_div,
    mul_sum, two_pow_mul_seedProb_eq hx]
  refine sum_le_sum fun σ _ => ?_
  rw [one_div, inv_mul_eq_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_pow (by decide : 2 ≠ 1) (φ.forced σ x).card

/-- A complementary bound from the geometric mean of the seed counts.
For nonintegral means between one and two this can be weaker than part (c). -/
theorem two_rpow_le_seedProb_mul (hx : φ.eval x = true) :
    (2 : ℝ) ^ ((∑ σ : Equiv.Perm (Fin n), ((φ.forced σ x).card : ℝ)) / n.factorial) ≤
      2 ^ n * φ.seedProb x := by
  rw [two_pow_mul_seedProb_eq hx]
  exact two_rpow_average_card_forced_le φ x

/-- **Exercise 4.17(d)** [O'Donnell][ODonnell2014]. An isolated direction is
last in a critical clause with probability at least `1/w`. -/
theorem one_div_le_forced_fraction (hk : ∀ c ∈ φ, c.length ≤ w)
    (hx : φ.eval x = true) {i : Fin n} (hi : φ.eval (Function.update x i (!x i)) = false) :
    (1 : ℝ) / w ≤
      (#{σ : Equiv.Perm (Fin n) | i ∈ φ.forced σ x} : ℝ) / n.factorial := by
  have h := factorial_le_mul_card_filter_mem_forced hk hx hi
  have hw : 0 < w := Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at h
    exact n.factorial_pos.not_ge h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast h

end Cslib.Logic.PL.CNF
