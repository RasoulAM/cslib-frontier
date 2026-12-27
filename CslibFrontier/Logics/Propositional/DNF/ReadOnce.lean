/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Foundations.BooleanAnalysis.DisjointProduct
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import CslibFrontier.Logics.Propositional.DNF.ModelCount

/-!
# Spectral norm of a read-once DNF

An AND of literals on distinct variables has indicator norm one and mean `2^(-w)`.
Its complement therefore has norm twice its mean. Multiplying these
complements on disjoint variables gives the indicator that no term succeeds.

## Main results

* `Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_of_readOnce_dedup`
  also handles different widths and repeats
  of a literal within one term.
* `Cslib.Logic.PL.DNF.sum_abs_fourierCoeff_of_readOnce`
  computes the exact sign norm for any number of
  terms of the same width with no repeated variable, including unused input coordinates.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.8, p. 108.
-/

public section

namespace Cslib.Logic.PL

open Cslib.BitString Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

private theorem literal_norm (l : Literal ι) :
    fourierCoeff (fun x => bitVal ℝ (Literal.eval x l)) ∅ = 2⁻¹ ∧
    ∑ S, |fourierCoeff (fun x => bitVal ℝ (Literal.eval x l)) S| = 1 := by
  have he : (fun x => bitVal ℝ (Literal.eval x l)) =
      fun x => 2⁻¹ + (signVal l.2 / 2) * chi ℝ {l.1} x := by
    funext x
    rw [chi_singleton, Literal.eval]
    cases x l.1 <;> cases l.2 <;> norm_num
  rw [he, sum_abs_fourierCoeff_add_const_mul, sum_abs_fourierCoeff_chi, fourierCoeff_add,
    fourierCoeff_const_mul, fourierCoeff_const, fourierCoeff_chi]
  norm_num [abs_div]

/-- An indicator of a term on distinct variables has mean `2^(-w)` and norm one. -/
private theorem Term.fourierCoeff_empty_and_sum_abs {t : Term ι} (ht : (t.map Prod.fst).Nodup) :
    fourierCoeff (fun x => bitVal ℝ (t.eval x)) ∅ = (2⁻¹ : ℝ) ^ t.length ∧
    ∑ S, |fourierCoeff (fun x => bitVal ℝ (t.eval x)) S| = 1 := by
  induction t with
  | nil => simp [fourierCoeff_const, abs_ite]
  | cons l t ih =>
    obtain ⟨hl, ht⟩ := List.nodup_cons.mp ht
    let f := fun x => bitVal ℝ (Literal.eval x l)
    let g := fun x => bitVal ℝ (Term.eval x t)
    have hf : ∀ i ∉ ({l.1} : Finset ι), ∀ x b, f (update x i b) = f x := by
      intro i hi x b
      simp [f, Literal.eval, update_of_ne (Ne.symm (mem_singleton.not.mp hi))]
    have hg : ∀ i ∈ ({l.1} : Finset ι), ∀ x b, g (update x i b) = g x := by
      intro i hi x b
      obtain rfl := mem_singleton.mp hi
      exact congrArg (bitVal ℝ) (Term.eval_update_of_forall_ne
        (fun a ha h => hl (List.mem_map.mpr ⟨a, ha, h⟩)) x b)
    have he : (fun x => bitVal ℝ (Term.eval x (l :: t))) = fun x => f x * g x := by
      funext x
      simp only [Term.eval_cons, f, g]
      cases Literal.eval x l <;> cases Term.eval x t <;> simp
    obtain ⟨h₁, h₂⟩ := literal_norm l
    obtain ⟨h₃, h₄⟩ := ih ht
    rw [he, fourierCoeff_mul_of_disjoint hf hg, sum_abs_fourierCoeff_mul_of_disjoint hf hg]
    simp [f, g, h₁, h₂, h₃, h₄, pow_succ, mul_comm]

private theorem complement_norm {t : Term ι} (ht : (t.map Prod.fst).Nodup) :
    fourierCoeff (fun x => bitVal ℝ (!t.eval x)) ∅ = 1 - (2⁻¹ : ℝ) ^ t.length ∧
    ∑ S, |fourierCoeff (fun x => bitVal ℝ (!t.eval x)) S| =
      2 * (1 - (2⁻¹ : ℝ) ^ t.length) := by
  have he : (fun x => bitVal ℝ (!t.eval x)) =
      fun x => 1 + (-1 : ℝ) * bitVal ℝ (t.eval x) := by
    funext x
    simp [bitVal_not, sub_eq_add_neg]
  obtain ⟨h₁, h₂⟩ := Term.fourierCoeff_empty_and_sum_abs ht
  rw [he, sum_abs_fourierCoeff_add_const_mul, h₂, fourierCoeff_add,
    fourierCoeff_const_mul, fourierCoeff_const, h₁]
  have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) (n := t.length)
  simp only [neg_one_mul, ← sub_eq_add_neg, abs_neg, abs_one,
    abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ t.length)]
  constructor
  · rfl
  · ring

private theorem none_true_norm {F : DNF ι} (hF : (CNF.vars F).Nodup) :
    let p := (F.map fun t => 1 - (2⁻¹ : ℝ) ^ t.length).prod
    fourierCoeff (fun x => bitVal ℝ (!F.eval x)) ∅ = p ∧
    ∑ S, |fourierCoeff (fun x => bitVal ℝ (!F.eval x)) S| = 2 ^ F.length * p := by
  dsimp only
  induction F with
  | nil => simp [fourierCoeff_const, abs_ite]
  | cons t F ih =>
    rw [CNF.vars, List.flatten_cons, List.map_append, List.nodup_append'] at hF
    obtain ⟨ht, hF, hd⟩ := hF
    let A := (t.map Prod.fst).toFinset
    let f := fun x => bitVal ℝ (!Term.eval x t)
    let g := fun x => bitVal ℝ (!DNF.eval x F)
    have hf : ∀ i ∉ A, ∀ x b, f (update x i b) = f x := by
      intro i hi x b
      have ha : ∀ l ∈ t, l.1 ≠ i := fun l hl h => hi
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, h⟩))
      simp only [f, Term.eval_update_of_forall_ne ha]
    have hg : ∀ i ∈ A, ∀ x b, g (update x i b) = g x := by
      intro i hi x b
      have he : DNF.eval (update x i b) F = DNF.eval x F :=
        DNF.eval_congr fun j hj => update_of_ne
          (fun h : j = i => hd (List.mem_toFinset.mp hi) (h ▸ hj)) _ _
      simp only [g, he]
    have he : (fun x => bitVal ℝ (!DNF.eval x (t :: F))) = fun x => f x * g x := by
      funext x
      simp only [DNF.eval_cons, f, g]
      cases Term.eval x t <;> cases DNF.eval x F <;> simp
    obtain ⟨h₁, h₂⟩ := complement_norm ht
    obtain ⟨h₃, h₄⟩ := ih hF
    rw [he, fourierCoeff_mul_of_disjoint hf hg, sum_abs_fourierCoeff_mul_of_disjoint hf hg]
    simp only [f, g, empty_inter, empty_sdiff, h₁, h₂, h₃, h₄, List.map_cons,
      List.prod_cons, List.length_cons, pow_succ]
    exact ⟨trivial, by ring⟩

private theorem sign_norm {F : DNF ι} (hF : (CNF.vars F).Nodup) :
    let p := (F.map fun t => 1 - (2⁻¹ : ℝ) ^ t.length).prod
    ∑ S, |fourierCoeff (fun x => signVal (F.eval x)) S| =
      |2 * p - 1| + 2 * (2 ^ F.length * p - p) := by
  intro p
  obtain ⟨h₁, h₂⟩ := none_true_norm hF
  have he : (fun x => signVal (F.eval x)) =
      fun x => -1 + 2 * bitVal ℝ (!F.eval x) := by
    funext x
    cases F.eval x <;> norm_num
  have hp : 0 ≤ p := by
    refine List.prod_nonneg fun a ha => ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  rw [he, sum_abs_fourierCoeff_add_const_mul, h₁, h₂, abs_of_nonneg hp,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), add_comm (-1 : ℝ), ← sub_eq_add_neg]

/-- The norm for arbitrary widths. After collapsing repeated copies of a literal
within each term, each variable occurs at most once. This condition excludes
opposite signs in one term, as required by Definition 4.1. -/
theorem DNF.sum_abs_fourierCoeff_of_readOnce_dedup {F : DNF ι}
    (hF : (CNF.vars (F.map List.dedup)).Nodup) :
    let p := (F.map fun t => 1 - (2⁻¹ : ℝ) ^ t.dedup.length).prod
    ∑ S, |fourierCoeff (fun x => signVal (F.eval x)) S| =
      |2 * p - 1| + 2 * (2 ^ F.length * p - p) := by
  have he (x) : DNF.eval x (F.map List.dedup) = F.eval x := by
    rw [Bool.eq_iff_iff]
    simp [DNF.eval_eq_true_iff]
  simpa only [he, List.map_map, Function.comp_def, List.length_map] using sign_norm hF

/-- **Exercise 4.8** [O'Donnell][ODonnell2014]. The exact Fourier one-norm of
a read-once DNF with `s` terms of width `w`. The absolute value accounts for
either sign of the bias. -/
theorem DNF.sum_abs_fourierCoeff_of_readOnce {F : DNF ι} (hF : (CNF.vars F).Nodup)
    (hw : ∀ t ∈ F, t.length = w) :
    let q := 1 - (2⁻¹ : ℝ) ^ w
    ∑ S, |fourierCoeff (fun x => signVal (F.eval x)) S| =
      |2 * q ^ F.length - 1| + 2 * ((2 * q) ^ F.length - q ^ F.length) := by
  intro q
  have he : (F.map fun t => 1 - (2⁻¹ : ℝ) ^ t.length) = F.map (fun _ => q) := by
    refine List.map_congr_left fun t ht => ?_
    rw [hw t ht]
  simpa only [he, List.map_const', List.prod_replicate, mul_pow] using sign_norm hF

end Cslib.Logic.PL
