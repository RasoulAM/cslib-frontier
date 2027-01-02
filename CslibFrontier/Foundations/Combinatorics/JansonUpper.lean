/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
public import CslibFrontier.Init
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Janson upper inequality

Proves the standard upper-tail Janson inequality for avoiding a finite family of subsets under a
finite-subset product Bernoulli measure `Bern(p)^⊗s`
(`Cslib.Combinatorics.BernoulliSubset.bernProb`), following [AlonSpencer2016], Chapter 8, and Meka
(SODA 2017, Theorem 3.9). Unlike `CslibFrontier.Foundations.Combinatorics.Janson`, which proves the
greedy spread-family form, this module proves the classical overlap-sum bound
`bernProb s p (∀ i ∈ I, ¬ S i ⊆ R) ≤ (∏ i ∈ I, (1 - p ^ #(S i))) * exp (Δ / (2 * (1 - γ)))`.

## Main results

* `Cslib.Combinatorics.BernoulliSubset.bernProb_avoid_le_exp_delta`: standard Janson upper
  inequality in ordered-pair overlap-sum form.

## References

* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016], 4th ed. (2016),
  Chapter 8.
* R. Meka, *Explicit resilient functions matching Ajtai-Linial*, SODA 2017 (arXiv:1509.00092),
  Theorem 3.9.
* Directly imports in-repo module `Foundations.Combinatorics.BernoulliSubset` authored by
  Swarat Chaudhuri.
-/

public section

namespace Cslib.Combinatorics.BernoulliSubset

open Finset
open scoped BigOperators

section JansonUpper

variable {α ι : Type*}

/-- Ordered-pair overlap sum step for `insert a I`: adding `a ∉ I` adds `2 * ∑_{j ∈ I, j ~ a}`. -/
private theorem sum_overlap_insert [DecidableEq α] [DecidableEq ι] {a : ι} {I : Finset ι}
    (ha : a ∉ I) (S : ι → Finset α) (p : ℝ) :
    ∑ i ∈ insert a I, ∑ j ∈ ((insert a I).erase i).filter (fun j => ¬ Disjoint (S i) (S j)),
        p ^ #(S i ∪ S j) =
      (∑ i ∈ I, ∑ j ∈ (I.erase i).filter (fun j => ¬ Disjoint (S i) (S j)), p ^ #(S i ∪ S j)) +
        2 * ∑ j ∈ I.filter (fun j => ¬ Disjoint (S j) (S a)), p ^ #(S a ∪ S j) := by
  let f (i j : ι) : ℝ := if ¬ Disjoint (S i) (S j) then p ^ #(S i ∪ S j) else 0
  simp_rw [sum_filter]
  rw [sum_insert ha, erase_insert ha]
  have hinner (i : ι) (hi : i ∈ I) :
      ∑ j ∈ (insert a I).erase i, f i j = f i a + ∑ j ∈ I.erase i, f i j := by
    rw [erase_insert_of_ne (show a ≠ i from fun h => ha (h ▸ hi)),
      sum_insert (fun h => ha (mem_of_mem_erase h))]
  rw [sum_congr rfl hinner, sum_add_distrib,
    sum_congr rfl fun i _ => show f i a = f a i by simp only [f, disjoint_comm, union_comm],
    sum_congr rfl fun j _ => show f a j =
      if ¬ Disjoint (S j) (S a) then p ^ #(S a ∪ S j) else 0 by simp only [f, disjoint_comm]]
  ring

/-- **Standard Janson upper inequality** ([AlonSpencer2016], Chapter 8; Meka 2017, Theorem 3.9):
for subsets `S i ⊆ s` (`i ∈ I`) with `p ^ #(S i) ≤ γ < 1` under `Bern(p)^⊗s`,
`bernProb s p (∀ i ∈ I, ¬ S i ⊆ R) ≤ (∏ i ∈ I, (1 - p ^ #(S i))) * exp (Δ / (2 * (1 - γ)))`. -/
theorem bernProb_avoid_le_exp_delta [DecidableEq α] [DecidableEq ι] {s : Finset α}
    {I : Finset ι} {S : ι → Finset α} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ1 : γ < 1)
    (hS : ∀ i ∈ I, S i ⊆ s) (hγ : ∀ i ∈ I, p ^ #(S i) ≤ γ) :
    bernProb s p (fun R => ∀ i ∈ I, ¬ S i ⊆ R) ≤
      (∏ i ∈ I, (1 - p ^ #(S i))) *
        Real.exp ((∑ i ∈ I, ∑ j ∈ (I.erase i).filter (fun j => ¬ Disjoint (S i) (S j)),
          p ^ #(S i ∪ S j)) / (2 * (1 - γ))) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty, zero_div, Real.exp_zero, mul_one,
      bernProb_congr (Q := fun _ => True) fun _ _ => by simp, bernProb_true]
  | insert a I ha ih =>
    set δ := ∑ j ∈ I.filter (fun j => ¬ Disjoint (S j) (S a)), p ^ #(S a ∪ S j)
    let e := I.equivFin
    let x : ℕ → Finset α := fun k => if h : k < #I then S (e.symm ⟨k, h⟩).val else S a
    have hx_top : x #I = S a := dite_eq_right (Nat.lt_irrefl #I)
    have hθ_eq : ∑ j ∈ (range #I).filter (fun j => ¬ Disjoint (x j) (x #I)), p ^ #(x j \ x #I) =
        ∑ i ∈ I.filter (fun i => ¬ Disjoint (S i) (S a)), p ^ #(S i \ S a) := by
      simp_rw [sum_filter, ← Fin.sum_univ_eq_sum_range, hx_top]
      exact (Fintype.sum_equiv e.symm _ _ fun k => by simp only [x, k.isLt, ↓reduceDIte]).trans
        (sum_coe_sort I fun i => if ¬ Disjoint (S i) (S a) then p ^ #(S i \ S a) else 0)
    have hcond := bernProb_subset_and_forall_not_subset_ge (s := s) hp0 hp1 x #I
      (hx_top ▸ hS a (mem_insert_self a I)) hθ_eq.le
    have hiff_all (R : Finset α) : (∀ j < #I, ¬ x j ⊆ R) ↔ ∀ i ∈ I, ¬ S i ⊆ R :=
      ⟨fun h i hi => by
        simpa only [x, (e ⟨i, hi⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] using
          h (e ⟨i, hi⟩).val (e ⟨i, hi⟩).isLt,
        fun h j hj => by simpa only [x, hj, ↓reduceDIte] using h _ (e.symm ⟨j, hj⟩).property⟩
    rw [hx_top, bernProb_congr fun R _ => hiff_all R,
      bernProb_congr fun R _ => and_congr_right fun _ => hiff_all R] at hcond
    have hmul_δ : (∑ i ∈ I.filter (fun i => ¬ Disjoint (S i) (S a)), p ^ #(S i \ S a)) *
        p ^ #(S a) = δ := (sum_mul ..).trans (sum_congr rfl fun i _ => by
      rw [← pow_add, add_comm, ← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union])
    have hsplit : bernProb s p (fun R => ∀ i ∈ insert a I, ¬ S i ⊆ R) +
        bernProb s p (fun R => S a ⊆ R ∧ ∀ i ∈ I, ¬ S i ⊆ R) =
        bernProb s p (fun R => ∀ i ∈ I, ¬ S i ⊆ R) := by
      rw [bernProb, bernProb, bernProb, ← bernExpect_add]
      refine bernExpect_congr fun R _ => ?_
      by_cases h1 : S a ⊆ R <;> by_cases h2 : ∀ i ∈ I, ¬ S i ⊆ R <;>
        simp [h1, h2, mem_insert, forall_eq_or_imp]
    have hstep1 : bernProb s p (fun R => ∀ i ∈ insert a I, ¬ S i ⊆ R) ≤
        bernProb s p (fun R => ∀ i ∈ I, ¬ S i ⊆ R) * (1 - p ^ #(S a) + δ) := by
      have hrew : (1 - ∑ i ∈ I.filter (fun i => ¬ Disjoint (S i) (S a)), p ^ #(S i \ S a)) *
          p ^ #(S a) = p ^ #(S a) - δ := by rw [sub_mul, one_mul, hmul_δ]
      rw [hrew] at hcond
      linarith
    have hpos : 0 < 1 - p ^ #(S a) := by linarith [hγ a (mem_insert_self a I)]
    have h1 : δ / (1 - p ^ #(S a)) ≤ δ / (1 - γ) :=
      div_le_div_of_nonneg_left (sum_nonneg fun _ _ => pow_nonneg hp0 _) (by linarith)
        (by linarith [hγ a (mem_insert_self a I)])
    have hfac : 1 - p ^ #(S a) + δ ≤ (1 - p ^ #(S a)) * Real.exp (δ / (1 - γ)) :=
      (by field_simp [hpos.ne'] : 1 - p ^ #(S a) + δ =
        (1 - p ^ #(S a)) * (1 + δ / (1 - p ^ #(S a)))).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (δ / (1 - γ))]) hpos.le)
    refine (hstep1.trans ((mul_le_mul_of_nonneg_left hfac (bernProb_nonneg s hp0 hp1 _)).trans
      (mul_le_mul_of_nonneg_right
        (ih (fun i hi => hS i (mem_insert_of_mem hi)) (fun i hi => hγ i (mem_insert_of_mem hi)))
        (mul_nonneg hpos.le (Real.exp_pos _).le)))).trans_eq ?_
    rw [prod_insert ha, sum_overlap_insert ha S p, add_div,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_add]
    ring

end JansonUpper

end Cslib.Combinatorics.BernoulliSubset
