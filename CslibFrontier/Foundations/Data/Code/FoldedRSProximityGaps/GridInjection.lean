/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Schwartz–Zippel and Point-Sampling Injection Counts on Product Grids

Division-free multivariate Schwartz–Zippel bounds on finite product grids `Fintype.piFinset A`,
its nonvanishing-filter corollary, and a falling-factorial count of ordered information sets for
low-degree polynomial subspaces over arbitrary fields.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.mvPolynomial_schwartz_zippel`: division-free Schwartz–Zippel
  bound on `Fintype.piFinset A` over any integral domain.
* `Cslib.Code.FoldedRSProximityGaps.card_filter_mvPolynomial_eval_ne_zero_ge`: real lower bound
  on the nonvanishing subset `{z ∈ H | eval z P ≠ 0}` for `H ⊆ Fintype.piFinset A`.
* `Cslib.Code.FoldedRSProximityGaps.point_sampling_injection_count`: a lower bound on the number
  of ordered `d`-tuples of evaluation points distinguishing all polynomials in a
  `d`-dimensional subspace `V ≤ degreeLT F k`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset

/-- Division-free Schwartz–Zippel bound on finite product grids `Fintype.piFinset A`. -/
theorem mvPolynomial_schwartz_zippel {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {ℓ D qA : ℕ} (P : MvPolynomial (Fin ℓ) F) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ D)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card) :
    qA * ((Fintype.piFinset A).filter (fun z => MvPolynomial.eval z P = 0)).card ≤
      D * (Fintype.piFinset A).card :=
  Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le hP hdeg A hq

/-- Real lower bound on `{z ∈ H | eval z P ≠ 0}` derived from `mvPolynomial_schwartz_zippel`. -/
theorem card_filter_mvPolynomial_eval_ne_zero_ge {F : Type*} [CommRing F] [IsDomain F]
    [DecidableEq F] {ℓ D qA : ℕ} (P : MvPolynomial (Fin ℓ) F) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ D) (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A) :
    (qA * H.card : ℝ) - (D : ℝ) * (Fintype.piFinset A).card ≤
      (qA * (H.filter (fun z => MvPolynomial.eval z P ≠ 0)).card : ℝ) := by
  refine sub_le_iff_le_add.2 ?_
  exact_mod_cast Cslib.ForMathlib.MvPolynomial.mul_card_le_mul_card_filter_eval_ne_zero_add
    hP hdeg A hq hH

/-- A subspace of dimension `d + 1` has a nonzero element of degree at most `k - (d + 1)`.
Intersect it with the low-degree space whose codimension is `d`. -/
private theorem exists_low_degree_mem {F : Type*} [Field F] {k d : ℕ} {V : Submodule F F[X]}
    (hV : V ≤ Polynomial.degreeLT F k) (hd : Module.finrank F V = d + 1) :
    ∃ v ∈ V, v ≠ 0 ∧ v.natDegree ≤ k - (d + 1) := by
  have := (degreeLT_finiteDimensional F k).1
  have := Submodule.finiteDimensional_of_le hV
  let W := Polynomial.degreeLT F (k - d)
  have := (degreeLT_finiteDimensional F (k - d)).1
  have hw : Module.finrank F W = k - d := (degreeLT_finiteDimensional F _).2
  have h := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup := Submodule.finrank_mono (sup_le hV (show W ≤ Polynomial.degreeLT F k
    from Polynomial.degreeLT_mono (Nat.sub_le ..)))
  rw [(degreeLT_finiteDimensional F _).2] at hsup
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V ⊓ W)
    (by
      intro hbot
      rw [hbot, finrank_bot] at h
      omega)
  refine ⟨v, hv.1, hv0, ?_⟩
  simpa only [Nat.sub_sub] using
    Polynomial.natDegree_le_pred_of_degree_lt (Polynomial.mem_degreeLT.mp hv.2)

/-- On a grid of `N` distinct points, at least `(N - (k - d)).descFactorial d` ordered
`d`-tuples evaluate injectively on a `d`-dimensional subspace of polynomials of degree below
`k`. The bound uses truncated subtraction, so small grids and `d = 0` need no exceptions.
Choose the first point off the roots of a low-degree witness, then sample on the kernel. -/
theorem point_sampling_injection_count {F Ω : Type*} [Field F] [Fintype Ω] {k d : ℕ}
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F k) (hd : Module.finrank F V = d)
    (pt : Ω → F) (hpt : Function.Injective pt) :
    (Fintype.card Ω - (k - d)).descFactorial d ≤
      open scoped Classical in
      (univ.filter fun J : Fin d → Ω =>
        ∀ v ∈ V, (∀ a, v.eval (pt (J a)) = 0) → v = 0).card := by
  classical
  have := (degreeLT_finiteDimensional F k).1
  induction d generalizing V with
  | zero =>
    have := Submodule.finiteDimensional_of_le hV
    rw [Nat.descFactorial_zero, Submodule.finrank_eq_zero.mp hd]
    exact card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, fun _ hv _ => hv⟩⟩
  | succ d ih =>
    have := Submodule.finiteDimensional_of_le hV
    have hdk := Submodule.finrank_mono hV
    rw [hd, (degreeLT_finiteDimensional F _).2] at hdk
    obtain ⟨v, hv, hv0, hdeg⟩ := exists_low_degree_mem hV hd
    let good := univ.filter fun w => v.eval (pt w) ≠ 0
    have hgood : Fintype.card Ω - (k - (d + 1)) ≤ good.card := by
      have hbad : (univ.filter fun w => v.eval (pt w) = 0).card ≤ k - (d + 1) :=
        (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hv0 (Set.injOn_of_injective hpt)
          fun _ hw => (mem_filter.mp hw).2).trans hdeg
      have hsum := card_filter_add_card_filter_not (s := univ) (fun w => v.eval (pt w) = 0)
      rw [card_univ] at hsum
      exact Nat.sub_le_iff_le_add'.mpr (hsum.symm.trans_le (Nat.add_le_add_right hbad _))
    let N := Fintype.card Ω - (k - (d + 1))
    have hrec : N.descFactorial (d + 1) = N * (Fintype.card Ω - (k - d)).descFactorial d := by
      have hN : Fintype.card Ω - (k - d) = N - 1 := by
        unfold N
        omega
      rw [hN]
      cases N with
      | zero => simp
      | succ n => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
    rw [hrec]
    refine (Nat.mul_le_mul_right _ hgood).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    simp_rw [card_filter]
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (d + 1) => Ω), Fintype.sum_prod_type]
    refine (sum_le_sum ?_).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    intro w hw
    let φ := (Polynomial.leval (pt w)).domRestrict V
    have hφ : φ ≠ 0 := fun h => (mem_filter.mp hw).2 (LinearMap.congr_fun h ⟨v, hv⟩)
    let U := (LinearMap.ker φ).map V.subtype
    have hU : U ≤ V := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
    have hdim : Module.finrank F U = d := by
      rw [Submodule.finrank_map_subtype_eq]
      exact Nat.add_right_cancel ((Module.Dual.finrank_ker_add_one_of_ne_zero hφ).trans hd)
    refine (ih U (hU.trans hV) hdim).trans ?_
    rw [← card_filter]
    refine card_le_card fun J hJ => mem_filter.mpr ⟨mem_univ _, fun x hx hz => ?_⟩
    exact (mem_filter.mp hJ).2 x ⟨⟨x, hx⟩, hz 0, rfl⟩ fun a => hz a.succ

-- Both orders of the two evaluation points work. A uniform one-root estimate gives only one.
private example {F : Type*} [Field F] :
    2 ≤ open scoped Classical in
      (univ.filter fun J : Fin 2 → Bool =>
        ∀ v ∈ Polynomial.degreeLT F 2, (∀ a, v.eval (if J a then 1 else 0) = 0) → v = 0).card := by
  have hinj : Function.Injective (fun b : Bool => if b then (1 : F) else 0) := by
    intro b c
    cases b <;> cases c <;> simp
  simpa using point_sampling_injection_count (Polynomial.degreeLT F 2) le_rfl
    (degreeLT_finiteDimensional F 2).2 _ hinj

end Cslib.Code.FoldedRSProximityGaps
