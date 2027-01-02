/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.TreeGlue
import CslibFrontier.Logics.Polymorphism.Parallelogram

/-!
# Semantic Arc-Consistency Closure and Acyclic-Covering Obstructions

This submodule defines semantic arc-consistency (1-consistency) closure over subdomain families of
a `MultiSortedCSP` (`arcRound`, `arcConsistentClosure`, `IsOneConsistentFamily`) and establishes
its core algebraic and covering properties:

1. **Arc-consistency closure** (`arcRound_iter_fixpoint`, `arcRound_eq_self_iff_isOneConsistent`,
   `arcConsistentClosure_preserves_isAbsorbingInBy`, `isLocallyNonempty_of_isOneConsistentFamily`):
   iterating `arcRound` for `I.numVars * d + 1` steps reaches the greatest 1-consistent sub-family
   while preserving `w`-subalgebras and uniform `k`-ary absorption.
2. **Covering restriction and Helly absorption** (`restrictAllDoms_covering_spec`,
   `helly_solutionSet_of_ternaryAbs_pair`): restricting a covering along a 1-consistent sub-family
   preserves well-formedness, acyclicity, covering structure, 1-consistency, local nonemptiness,
   and polymorphisms; ternary absorbing subdomain families satisfy pairwise Helly intersection on
   `solutionSet`.
3. **Acyclic-covering obstruction and binary-absorbing nonemptiness**
   (`exists_acyclicCovering_blocking_finset`, `arcConsistentClosure_nonempty_of_binAbs`): every
   finite set of pruned domain values is blocked by a connected acyclic covering, and restricting
   one variable to a nonempty binary absorbing subalgebra preserves pointwise nonemptiness.

## Main definitions

* `Cslib.Complexity.FinCSP.arcRound`: single semantic 1-consistency pruning step on a subdomain
  family.
* `Cslib.Complexity.FinCSP.arcConsistentClosure`: greatest 1-consistent sub-family obtained by
  iterating `arcRound` for `I.numVars * d + 1` steps.
* `Cslib.Complexity.FinCSP.IsOneConsistentFamily`: nonempty subdomain family whose simultaneous
  restriction is 1-consistent and locally nonempty.
* `Cslib.Complexity.FinCSP.IsNonlinearReductionStep`: single prioritized proper nonlinear domain
  reduction step (binary absorbing, central, or proper polynomially complete congruence class).
* `Cslib.Complexity.FinCSP.IsNonlinearStrategy`: chain of nonempty 1-consistent `w`-subalgebra
  families obtained by iterating prioritized nonlinear reductions and `arcConsistentClosure`.

## Main results

* `Cslib.Complexity.FinCSP.arcRound_subset`
* `Cslib.Complexity.FinCSP.arcRound_iter_subset`
* `Cslib.Complexity.FinCSP.arcRound_iter_mono`
* `Cslib.Complexity.FinCSP.arcRound_iter_fixpoint`
* `Cslib.Complexity.FinCSP.arcRound_isSubalg`
* `Cslib.Complexity.FinCSP.arcRound_eq_self_iff_isOneConsistent`
* `Cslib.Complexity.FinCSP.isOneConsistentFamily_top`
* `Cslib.Complexity.FinCSP.exists_acyclicCovering_blocking_finset`
* `Cslib.Complexity.FinCSP.arcConsistentClosure_preserves_isAbsorbingInBy`
* `Cslib.Complexity.FinCSP.arcConsistentClosure_nonempty_of_binAbs`
* `Cslib.Complexity.FinCSP.mem_restrictAllDoms_solutionSet_iff`
* `Cslib.Complexity.FinCSP.restrictAllDoms_covering_spec`
* `Cslib.Complexity.FinCSP.helly_solutionSet_of_ternaryAbs_pair`
* `Cslib.Complexity.FinCSP.isLocallyNonempty_of_isOneConsistentFamily`
* `Cslib.Complexity.FinCSP.isSubalg_solutionSet_wnu`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

public section

/-- One semantic arc-consistency pruning round on a subdomain family `D`: keeps `a ∈ D x ∩ D_I(x)`
that extends in every incident constraint to a tuple lying in `D ∩ D_I` and agreeing on repeated
scope variables. -/
@[expose] def arcRound (d : ℕ) (I : MultiSortedCSP) (D : Fin I.numVars → Set (Fin d)) :
    Fin I.numVars → Set (Fin d) :=
  fun x => D x ∩ I.domSet d x.val ∩
    {a | ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, c.scope[i.val] = x.val →
      ∃ t ∈ c.relSet d, t i = a ∧
        (∀ j : Fin c.scope.length, t j ∈ I.domSet d c.scope[j.val] ∧
          ∃ hj : c.scope[j.val] < I.numVars, t j ∈ D ⟨c.scope[j.val], hj⟩) ∧
        (∀ j₁ j₂ : Fin c.scope.length, c.scope[j₁.val] = c.scope[j₂.val] → t j₁ = t j₂)}

/-- Semantic arc-consistency closure of a subdomain family `D`, iterating `arcRound d I` for
`I.numVars * d + 1` steps. -/
@[expose] def arcConsistentClosure (d : ℕ) (I : MultiSortedCSP)
    (D : Fin I.numVars → Set (Fin d)) : Fin I.numVars → Set (Fin d) :=
  (arcRound d I)^[I.numVars * d + 1] D

/-- A subdomain family `D` is 1-consistent on `I` when every `D x` is a nonempty subset of
`I.domSet d x.val` and `restrictAllDoms d I D` is both 1-consistent and locally nonempty. -/
@[expose] def IsOneConsistentFamily (d : ℕ) (I : MultiSortedCSP)
    (D : Fin I.numVars → Set (Fin d)) : Prop :=
  (∀ x : Fin I.numVars, (D x).Nonempty) ∧
  (∀ x : Fin I.numVars, D x ⊆ I.domSet d x.val) ∧
  (restrictAllDoms d I D).Is1Consistent d ∧
  (restrictAllDoms d I D).isLocallyNonempty = true

/-- A single prioritized proper nonlinear domain reduction `C ⊂ D y₀` on a `w`-invariant subdomain
family `D`: binary absorbing, central (when every `D z` is binary-absorption-free), or a class of
a proper polynomially complete congruence (when every `D z` is binary-absorption-free and
central-free). -/
@[expose] def IsNonlinearReductionStep {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (D : Fin I.numVars → Set (Fin d))
    (hsub : IsSubalgFamily I w hw_idem hpoly D)
    (y₀ : Fin I.numVars) (C : Set (Fin d)) : Prop :=
  C.Nonempty ∧ C ⊂ D y₀ ∧
  let A (z : Fin I.numVars) := (hsub z).2.2.subtypeAlg
  let C' : Set {a : I.domSet d y₀.val // a.val ∈ D y₀} := {a | a.val.val ∈ C}
  (A y₀).IsBinAbsorbing C' ∨
  ((∀ z, (A z).IsBinAbsFree) ∧ (A y₀).IsCentralSubalg C') ∨
  ((∀ z, (A z).IsBinAbsFree ∧ (A z).IsCentralFree) ∧
    ∃ (θ : SetRel {a : I.domSet d y₀.val // a.val ∈ D y₀}
                  {a : I.domSet d y₀.val // a.val ∈ D y₀})
      (hθ : (A y₀).IsCong θ),
      θ ≠ Set.univ ∧ hθ.quotAlg.IsPolynomiallyComplete ∧
      ∃ a₀, C' = {b | (a₀, b) ∈ θ})

/-- A length-`s` nonlinear 1-consistent strategy on `I`: a chain `D 0, ..., D s` of nonempty
1-consistent `w`-subalgebra families starting at `I.domSet d` where each `D (i + 1)` is the
arc-consistency closure of replacing one variable `y_i` by a prioritized nonlinear reduction
`C_i ⊂ D i y_i`. -/
@[expose] def IsNonlinearStrategy {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w) (s : ℕ)
    (D : Fin (s + 1) → Fin I.numVars → Set (Fin d)) : Prop :=
  (D 0 = fun y => I.domSet d y.val) ∧
  (∀ i : Fin (s + 1), IsOneConsistentFamily d I (D i)) ∧
  ∃ hsub : (∀ i : Fin (s + 1), IsSubalgFamily I w hw_idem hpoly (D i)),
    ∀ i : Fin s, ∃ (y : Fin I.numVars) (C : Set (Fin d)),
      IsNonlinearReductionStep hw_idem hpoly (D i.castSucc) (hsub i.castSucc) y C ∧
      D i.succ = arcConsistentClosure d I (Function.update (D i.castSucc) y C)

end

/-! ### Public arc-round primitives and internal helpers -/

/-- A single semantic arc-consistency round shrinks each variable's domain into
`D x ∩ I.domSet d x.val`. -/
public theorem arcRound_subset {d : ℕ} {I : MultiSortedCSP} (D : Fin I.numVars → Set (Fin d))
    (x : Fin I.numVars) : arcRound d I D x ⊆ D x ∩ I.domSet d x.val :=
  Set.inter_subset_left

theorem arcRound_mono_inter {d : ℕ} {I : MultiSortedCSP} {D₁ D₂ : Fin I.numVars → Set (Fin d)}
    (h : ∀ x, D₁ x ∩ I.domSet d x.val ⊆ D₂ x ∩ I.domSet d x.val) (x : Fin I.numVars) :
    arcRound d I D₁ x ⊆ arcRound d I D₂ x := by
  rintro a ⟨⟨haD, haI⟩, hsup⟩
  refine ⟨h x ⟨haD, haI⟩, fun c hc i hi => ?_⟩
  obtain ⟨t, ht, hti, htd, hteq⟩ := hsup c hc i hi
  exact ⟨t, ht, hti, fun j =>
    let ⟨hjI, hj, hjD⟩ := htd j
    ⟨hjI, hj, (h ⟨_, hj⟩ ⟨hjD, hjI⟩).1⟩, hteq⟩

/-- Iterating `arcRound d I` yields a subdomain family pointwise contained in `D`. -/
public theorem arcRound_iter_subset {d : ℕ} {I : MultiSortedCSP} (D : Fin I.numVars → Set (Fin d)) :
    ∀ n x, (arcRound d I)^[n] D x ⊆ D x
  | 0, _ => Set.Subset.rfl
  | n + 1, x => by
      rw [Function.iterate_succ_apply']
      exact (arcRound_subset _ x).trans (Set.inter_subset_left.trans (arcRound_iter_subset D n x))

/-- `n`-fold iteration of `arcRound d I` is monotone in the input subdomain family. -/
public theorem arcRound_iter_mono {d : ℕ} {I : MultiSortedCSP} {D₁ D₂ : Fin I.numVars → Set (Fin d)}
    (h : ∀ x, D₁ x ⊆ D₂ x) : ∀ n x, (arcRound d I)^[n] D₁ x ⊆ (arcRound d I)^[n] D₂ x
  | 0, x => h x
  | n + 1, x => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact arcRound_mono_inter (fun y _ hb => ⟨arcRound_iter_mono h n y hb.1, hb.2⟩) x

/-- Iterating `arcRound d I` for `I.numVars * d + 1` steps reaches a fixpoint. -/
public theorem arcRound_iter_fixpoint {d : ℕ} {I : MultiSortedCSP}
    (D : Fin I.numVars → Set (Fin d)) :
    arcRound d I ((arcRound d I)^[I.numVars * d + 1] D) =
      (arcRound d I)^[I.numVars * d + 1] D := by
  classical
  let f := arcRound d I
  let wt (n : ℕ) : ℕ := ∑ x : Fin I.numVars, (f^[n] D x).ncard
  have hfix_of : ∀ {k n : ℕ}, k ≤ n → f (f^[k] D) = f^[k] D → f (f^[n] D) = f^[n] D := by
    intro k n hkn hk
    have hstep : ∀ m, f^[k + m] D = f^[k] D := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hk]
    rw [show n = k + (n - k) by omega, hstep, hk]
  by_contra hne
  have hlt : ∀ k ≤ I.numVars * d + 1, wt (k + 1) < wt k := by
    intro k hk
    have hk_ne : f (f^[k] D) ≠ f^[k] D := fun heq => hne (hfix_of hk heq)
    have hsub : ∀ x, f^[k + 1] D x ⊆ f^[k] D x := fun x => by
      rw [Function.iterate_succ_apply']
      exact (arcRound_subset _ x).trans Set.inter_subset_left
    have hex : ∃ x, f^[k + 1] D x ⊂ f^[k] D x := by
      by_contra hall
      push Not at hall
      refine hk_ne (funext fun x => Set.Subset.antisymm (hsub x) ?_)
      by_contra hns
      exact hall x (Set.ssubset_iff_subset_ne.mpr ⟨hsub x, fun heq => hns heq.symm.subset⟩)
    obtain ⟨x, hx⟩ := hex
    exact Finset.sum_lt_sum (fun y _ => Set.ncard_le_ncard (hsub y) (Set.toFinite _))
      ⟨x, Finset.mem_univ x, Set.ncard_lt_ncard hx (Set.toFinite _)⟩
  have hdrop : ∀ k ≤ I.numVars * d + 1, wt k + k ≤ wt 0 := fun k => by
    induction k with
    | zero => intro _; omega
    | succ k ih =>
        intro hk
        have := ih (by omega)
        have := hlt k (by omega)
        omega
  have hw0 : wt 0 ≤ I.numVars * d := by
    calc wt 0 ≤ ∑ _x : Fin I.numVars, d := Finset.sum_le_sum fun x _ => by
            rw [Set.ncard_eq_toFinset_card' (f^[0] D x)]
            simpa only [Fintype.card_fin] using Finset.card_le_univ (f^[0] D x).toFinset
      _ = I.numVars * d := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have := hdrop (I.numVars * d + 1) le_rfl
  omega

/-- On a well-formed `w`-polymorphic instance, `arcRound d I` preserves pointwise
`w`-subalgebras. -/
public theorem arcRound_isSubalg {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {D : Fin I.numVars → Set (Fin d)}
    (hD : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsSubalg {a : I.domSet d x.val | a.val ∈ D x})
    (x : Fin I.numVars) :
    (I.domWNUAlg d w hw_idem hpoly x).IsSubalg
      {a : I.domSet d x.val | a.val ∈ arcRound d I D x} := by
  rintro n ⟨hnm⟩ u hu
  subst n
  refine ⟨⟨(hD x).op_mem (IdemAlg.wnuOp m) u fun k => (hu k).1.1,
    ((I.domWNUAlg d w hw_idem hpoly x).op (IdemAlg.wnuOp m) u).property⟩, fun c hc i hi => ?_⟩
  choose ts hts_rel hts_i hts_d hts_eq using fun k => (hu k).2 c hc i hi
  refine ⟨fun j => w (fun k => ts k j), hpoly.2 c hc ts hts_rel,
    congrArg w (funext hts_i), fun j => ?_, fun j₁ j₂ h => ?_⟩
  · have hj : c.scope[j.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt)
    exact ⟨hpoly.1 _ hj _ fun k => (hts_d k j).1, hj,
      (hD ⟨c.scope[j.val], hj⟩).op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨ts k j, (hts_d k j).1⟩) fun k => (hts_d k j).2.2⟩
  · exact congrArg w (funext fun k => hts_eq k j₁ j₂ h)

theorem arcRound_isAbsorbingInBy {d m k : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    {F D : Fin I.numVars → Set (Fin d)}
    (hFD : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
        {a : I.domSet d x.val | a.val ∈ F x} {a : I.domSet d x.val | a.val ∈ D x})
    (x : Fin I.numVars) :
    (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
      {a : I.domSet d x.val | a.val ∈ arcRound d I F x}
      {a : I.domSet d x.val | a.val ∈ arcRound d I D x} := by
  have heval_val (y : Fin I.numVars) (u : Fin k → I.domSet d y.val) :
      ((I.domWNUAlg d w hw_idem hpoly y).eval t u).val =
        (IdemAlg.wnuAlg m w hw_idem).eval t (fun i => (u i).val) :=
    IdemAlg.map_eval Subtype.val (fun f _ => by rcases f with ⟨rfl⟩; rfl) t u
  have hsub_inter : ∀ y, F y ∩ I.domSet d y.val ⊆ D y ∩ I.domSet d y.val := fun y b hb =>
    ⟨(hFD y).2.2.1 (show (⟨b, hb.2⟩ : I.domSet d y.val) ∈ {a | a.val ∈ F y} from hb.1), hb.2⟩
  refine ⟨arcRound_isSubalg hw_idem hwf hpoly (fun y => (hFD y).1) x,
    arcRound_isSubalg hw_idem hwf hpoly (fun y => (hFD y).2.1) x,
    fun a ha => arcRound_mono_inter hsub_inter x ha, fun u j₀ huD huF => ?_⟩
  refine ⟨⟨(hFD x).2.2.2 u j₀ (fun i => (huD i).1.1) (fun i hi => (huF i hi).1.1),
    ((I.domWNUAlg d w hw_idem hpoly x).eval t u).property⟩, fun c hc pos hpos => ?_⟩
  have hex_i : ∀ i : Fin k, ∃ r ∈ c.relSet d, r pos = (u i).val ∧
      (∀ j : Fin c.scope.length, r j ∈ I.domSet d c.scope[j.val] ∧
        ∃ hj : c.scope[j.val] < I.numVars,
          r j ∈ D ⟨c.scope[j.val], hj⟩ ∧ (i ≠ j₀ → r j ∈ F ⟨c.scope[j.val], hj⟩)) ∧
      (∀ j₁ j₂ : Fin c.scope.length, c.scope[j₁.val] = c.scope[j₂.val] → r j₁ = r j₂) := by
    intro i
    by_cases hij : i = j₀
    · obtain ⟨r, hr, hrp, hrd, hreq⟩ := (huD i).2 c hc pos hpos
      exact ⟨r, hr, hrp, fun j =>
        let ⟨h1, h2, h3⟩ := hrd j; ⟨h1, h2, h3, fun hne => absurd hij hne⟩, hreq⟩
    · obtain ⟨r, hr, hrp, hrd, hreq⟩ := (huF i hij).2 c hc pos hpos
      exact ⟨r, hr, hrp, fun j =>
        let ⟨h1, h2, h3⟩ := hrd j
        ⟨h1, h2, (hsub_inter ⟨_, h2⟩ ⟨h3, h1⟩).1, fun _ => h3⟩, hreq⟩
  choose rs hrs_rel hrs_p hrs_d hrs_eq using hex_i
  have hrel_mem : (fun j : Fin c.scope.length =>
      (IdemAlg.wnuAlg m w hw_idem).eval t (fun i => rs i j)) ∈ c.relSet d := by
    have hsub : ((IdemAlg.wnuAlg m w hw_idem).pow c.scope.length).IsSubalg (c.relSet d) := by
      rintro _ ⟨hnm⟩ v hv; subst hnm; exact hpoly.2 c hc v hv
    have hm := hsub.eval_mem t hrs_rel
    rwa [show ((IdemAlg.wnuAlg m w hw_idem).pow c.scope.length).eval t rs = _ from
      funext fun j => IdemAlg.eval_pi _ t rs j] at hm
  refine ⟨_, hrel_mem, ?_, fun j => ?_, fun j₁ j₂ h => ?_⟩
  · rw [heval_val]; exact congrArg _ (funext hrs_p)
  · have hj : c.scope[j.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt)
    let y : Fin I.numVars := ⟨c.scope[j.val], hj⟩
    let v : Fin k → I.domSet d y.val := fun i => ⟨rs i j, (hrs_d i j).1⟩
    rw [← heval_val y v]
    exact ⟨((I.domWNUAlg d w hw_idem hpoly y).eval t v).property, hj,
      (hFD y).2.2.2 v j₀ (fun i => (hrs_d i j).2.2.1) (fun i hi => (hrs_d i j).2.2.2 hi)⟩
  · exact congrArg _ (funext fun i => hrs_eq i j₁ j₂ h)

theorem restrictAllDoms_relSet_iff {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (D : Fin I.numVars → Set (Fin d)) {c : MultiConstraint} (hc : c ∈ I.constraints)
    (t : Fin c.scope.length → Fin d) :
    t ∈ (filterConstraint d (restrictAllDoms d I D).domains c).relSet d ↔
      t ∈ c.relSet d ∧
      (∀ i : Fin c.scope.length, ∃ hx : c.scope[i.val] < I.numVars,
        t i ∈ I.domSet d c.scope[i.val] ∧ t i ∈ D ⟨c.scope[i.val], hx⟩) ∧
      (∀ i j : Fin c.scope.length, c.scope[i.val] = c.scope[j.val] → t i = t j) := by
  have hdom := (restrictAllDoms_spec hwf D).2
  rw [(filterConstraint_spec (restrictAllDoms d I D).domains (hwf.2.2 c hc)).2 t]
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · have hx : c.scope[i.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
    exact ⟨hx, (hdom ⟨_, hx⟩).subset (h i)⟩
  · obtain ⟨hx, hI, hD⟩ := h i
    exact (hdom ⟨_, hx⟩).symm.subset ⟨hI, hD⟩

/-- On a well-formed, locally nonempty instance, a pointwise nonempty subdomain family
`D ⊆ I.domSet d` is a fixpoint of `arcRound d I` if and only if it is 1-consistent. -/
public theorem arcRound_eq_self_iff_isOneConsistent {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d)
    (hloc : I.isLocallyNonempty = true) {D : Fin I.numVars → Set (Fin d)}
    (hne : ∀ x, (D x).Nonempty) (hsub : ∀ x, D x ⊆ I.domSet d x.val) :
    arcRound d I D = D ↔ IsOneConsistentFamily d I D := by
  obtain ⟨hwfR, hdomR⟩ := restrictAllDoms_spec hwf D
  have hdomEq (x : Fin I.numVars) : (restrictAllDoms d I D).domSet d x.val = D x :=
    (hdomR x).trans (Set.inter_eq_right.mpr (hsub x))
  constructor
  · intro hfix
    have h1c : (restrictAllDoms d I D).Is1Consistent d := by
      refine ⟨fun c' hc' t ht => ?_, fun c' hc' i a ha => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        obtain ⟨_, htd, hteq⟩ := (restrictAllDoms_relSet_iff hwf D hc t).mp ht
        exact ⟨fun i => let ⟨hx, _, hD⟩ := htd i; (hdomEq ⟨_, hx⟩).symm.subset hD, hteq⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hx : c.scope[i.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem i.isLt)
        have haD : a ∈ D ⟨_, hx⟩ := (hdomEq ⟨_, hx⟩).subset ha
        have haR : a ∈ arcRound d I D ⟨_, hx⟩ := hfix.symm ▸ haD
        obtain ⟨t, ht, hti, htd, hteq⟩ := haR.2 c hc i rfl
        exact ⟨t, (restrictAllDoms_relSet_iff hwf D hc t).mpr
          ⟨ht, fun j => let ⟨h1, h2, h3⟩ := htd j; ⟨h2, h1, h3⟩, hteq⟩, hti⟩
    refine ⟨hne, hsub, h1c, (MultiSortedCSP.isLocallyNonempty_iff hwfR).mpr ⟨fun x => ?_, ?_⟩⟩
    · rw [hdomEq x]; exact hne x
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      by_cases hlen : c.scope.length = 0
      · obtain ⟨t, ht⟩ := ((I.isLocallyNonempty_iff hwf).mp hloc).2 c hc
        exact ⟨t, (restrictAllDoms_relSet_iff hwf D hc t).mpr
          ⟨ht, fun i => absurd (show i.val < 0 by omega) (Nat.not_lt_zero _),
            fun i => absurd (show i.val < 0 by omega) (Nat.not_lt_zero _)⟩⟩
      · let i₀ : Fin c.scope.length := ⟨0, Nat.pos_of_ne_zero hlen⟩
        have hx : c.scope[i₀.val] < I.numVars := (hwf.2.2 c hc).1 _ (List.getElem_mem i₀.isLt)
        obtain ⟨a, ha⟩ := hne ⟨_, hx⟩
        obtain ⟨t, ht, _⟩ := h1c.2 _ (List.mem_map_of_mem hc) i₀ a
          ((hdomEq ⟨_, hx⟩).symm.subset ha)
        exact ⟨t, ht⟩
  · intro ⟨_, _, h1c, _⟩
    refine funext fun x =>
      Set.Subset.antisymm ((arcRound_subset D x).trans Set.inter_subset_left) ?_
    intro a ha
    refine ⟨⟨ha, hsub x ha⟩, fun c hc i hi => ?_⟩
    have haR : a ∈ (restrictAllDoms d I D).domSet d c.scope[i.val] :=
      hi.symm ▸ (hdomEq x).symm.subset ha
    obtain ⟨t, ht, hti⟩ := h1c.2 _ (List.mem_map_of_mem hc) i a haR
    obtain ⟨ht0, htd, hteq⟩ := (restrictAllDoms_relSet_iff hwf D hc t).mp ht
    exact ⟨t, ht0, hti, fun j => let ⟨h1, h2, h3⟩ := htd j; ⟨h2, h1, h3⟩, hteq⟩

theorem arcRound_restrictAllDoms {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    {D : Fin I.numVars → Set (Fin d)} (hD : ∀ x, D x ⊆ I.domSet d x.val)
    {F : Fin I.numVars → Set (Fin d)} (hFD : ∀ x, F x ⊆ D x) :
    arcRound d (restrictAllDoms d I D) F = arcRound d I F := by
  have hdomEq (x : Fin I.numVars) : (restrictAllDoms d I D).domSet d x.val = D x :=
    ((restrictAllDoms_spec hwf D).2 x).trans (Set.inter_eq_right.mpr (hD x))
  refine funext fun x => Set.ext fun a => ⟨fun ⟨⟨haF, _⟩, hsup⟩ => ?_, fun ⟨⟨haF, _⟩, hsup⟩ => ?_⟩
  · refine ⟨⟨haF, hD x (hFD x haF)⟩, fun c hc i hi => ?_⟩
    obtain ⟨t, ht, hti, htd, hteq⟩ := hsup _ (List.mem_map_of_mem hc) i hi
    obtain ⟨ht0, _, _⟩ := (restrictAllDoms_relSet_iff hwf D hc t).mp ht
    exact ⟨t, ht0, hti, fun j =>
      let ⟨hjD, hj, hjF⟩ := htd j
      ⟨hD ⟨_, hj⟩ ((hdomEq ⟨_, hj⟩).subset hjD), hj, hjF⟩, hteq⟩
  · refine ⟨⟨haF, (hdomEq x).symm.subset (hFD x haF)⟩, fun c' hc' i hi => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨t, ht, hti, htd, hteq⟩ := hsup c hc i hi
    have htR := (restrictAllDoms_relSet_iff hwf D hc t).mpr
      ⟨ht, fun j => let ⟨hjI, hj, hjF⟩ := htd j; ⟨hj, hjI, hFD _ hjF⟩, hteq⟩
    exact ⟨t, htR, hti, fun j =>
      let ⟨_, hj, hjF⟩ := htd j
      ⟨(hdomEq ⟨_, hj⟩).symm.subset (hFD _ hjF), hj, hjF⟩, hteq⟩

theorem arcConsistentClosure_restrictAllDoms {d : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    {D : Fin I.numVars → Set (Fin d)} (hD : ∀ x, D x ⊆ I.domSet d x.val)
    {U : Fin I.numVars → Set (Fin d)} (hUD : ∀ x, U x ⊆ D x) :
    arcConsistentClosure d (restrictAllDoms d I D) U = arcConsistentClosure d I U := by
  have hiter : ∀ n, (arcRound d (restrictAllDoms d I D))^[n] U = (arcRound d I)^[n] U := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
        have hstep : (arcRound d (restrictAllDoms d I D))^[n + 1] U =
            arcRound d (restrictAllDoms d I D) ((arcRound d (restrictAllDoms d I D))^[n] U) :=
          Function.iterate_succ_apply' (arcRound d (restrictAllDoms d I D)) n U
        exact hstep.trans <| (congrArg (arcRound d (restrictAllDoms d I D)) ih).trans <|
          (arcRound_restrictAllDoms hwf hD
            fun x => (arcRound_iter_subset U n x).trans (hUD x)).trans
            (Function.iterate_succ_apply' (arcRound d I) n U).symm
  exact hiter (I.numVars * d + 1)

theorem restrictAllDoms_hasPolymorphism {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {D : Fin I.numVars → Set (Fin d)} (hsub : IsSubalgFamily I w hw_idem hpoly D) :
    (restrictAllDoms d I D).HasPolymorphism d w := by
  have hdomEq (x : Fin I.numVars) : (restrictAllDoms d I D).domSet d x.val = D x :=
    ((restrictAllDoms_spec hwf D).2 x).trans (Set.inter_eq_right.mpr (hsub x).2.1)
  refine ⟨fun x hx a ha => ?_, fun c' hc' => ?_⟩
  · have ha' : ∀ j, a j ∈ D ⟨x, hx⟩ := fun j => (hdomEq ⟨x, hx⟩).subset (ha j)
    exact (hdomEq ⟨x, hx⟩).symm.subset
      ((hsub ⟨x, hx⟩).2.2.op_mem (IdemAlg.wnuOp m)
        (fun j => ⟨a j, (hsub ⟨x, hx⟩).2.1 (ha' j)⟩) ha')
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    refine isPolymorphism_filterConstraint (hpoly.2 c hc) fun x hx a ha => ?_
    have hxlt : x < I.numVars := (hwf.2.2 c hc).1 x hx
    have ha' : ∀ j, a j ∈ D ⟨x, hxlt⟩ := fun j => (hdomEq ⟨x, hxlt⟩).subset (ha j)
    exact (hdomEq ⟨x, hxlt⟩).symm.subset
      ((hsub ⟨x, hxlt⟩).2.2.op_mem (IdemAlg.wnuOp m)
        (fun j => ⟨a j, (hsub ⟨x, hxlt⟩).2.1 (ha' j)⟩) ha')

/-- The full domain family `fun x => I.domSet d x.val` of a well-formed, locally nonempty,
1-consistent instance is a 1-consistent family. -/
public theorem isOneConsistentFamily_top {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1c : I.Is1Consistent d) :
    IsOneConsistentFamily d I (fun x => I.domSet d x.val) := by
  have hne := ((I.isLocallyNonempty_iff hwf).mp hloc).1
  refine (arcRound_eq_self_iff_isOneConsistent hwf hloc hne fun _ => Set.Subset.rfl).mp ?_
  refine funext fun x => Set.Subset.antisymm (Set.inter_subset_left.trans Set.inter_subset_left) ?_
  intro a ha
  refine ⟨⟨ha, ha⟩, fun c hc i hi => ?_⟩
  obtain ⟨t, ht, hti⟩ := h1c.2 c hc i a (hi.symm ▸ ha)
  have h1 := h1c.1 c hc t ht
  exact ⟨t, ht, hti, fun j => ⟨h1.1 j, (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt), h1.1 j⟩, h1.2⟩

theorem restrictAllDoms_covering_isCovering {d : ℕ} {T I : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hcov : T.IsCovering d I φ) {D : Fin I.numVars → Set (Fin d)}
    (hDsub : ∀ x, D x ⊆ I.domSet d x.val) :
    (restrictAllDoms d T (D ∘ φ)).IsCovering d (restrictAllDoms d I D) φ := by
  have hdomT'_eq (v : Fin T.numVars) : (restrictAllDoms d T (D ∘ φ)).domSet d v.val = D (φ v) :=
    ((restrictAllDoms_spec hwfT (D ∘ φ)).2 v).trans
      (by rw [hcov.1 v]; exact Set.inter_eq_right.mpr (hDsub (φ v)))
  have hdomI'_eq (x : Fin I.numVars) : (restrictAllDoms d I D).domSet d x.val = D x :=
    ((restrictAllDoms_spec hwfI D).2 x).trans (Set.inter_eq_right.mpr (hDsub x))
  refine ⟨fun v => (hdomT'_eq v).trans (hdomI'_eq (φ v)).symm, fun c₁ hc₁ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc₁
  obtain ⟨c', hc', hlen, hmap, hrel⟩ := hcov.2 c hc
  refine ⟨filterConstraint d (restrictAllDoms d I D).domains c', List.mem_map_of_mem hc',
    hlen, hmap, fun t => ?_⟩
  have h1 := restrictAllDoms_relSet_iff hwfT (D ∘ φ) hc t
  have h2 := restrictAllDoms_relSet_iff hwfI D hc' (fun i : Fin c'.scope.length => t (i.cast hlen))
  refine Iff.trans h1 (Iff.trans ?_ h2.symm)
  rw [hrel t]
  refine and_congr_right fun ht' => ⟨fun ⟨htd, _⟩ => ⟨fun i => ?_, (h1cI.1 c' hc' _ ht').2⟩,
    fun ⟨htd, hteq⟩ => ⟨fun i => ?_, fun i j hij => ?_⟩⟩
  · obtain ⟨hv, hT, hDv⟩ := htd (i.cast hlen)
    obtain ⟨hv', heq⟩ := hmap (i.cast hlen)
    refine ⟨heq ▸ (φ ⟨_, hv'⟩).isLt, ?_, ?_⟩
    · have : c'.scope[i.val] = (φ ⟨_, hv⟩).val := heq.symm
      exact this ▸ hcov.1 ⟨_, hv⟩ ▸ hT
    · have heq' : (⟨c'.scope[i.val], heq ▸ (φ ⟨_, hv'⟩).isLt⟩ : Fin I.numVars) = φ ⟨_, hv⟩ :=
        Fin.ext heq.symm
      rw [heq']; exact hDv
  · obtain ⟨hv', heq⟩ := hmap i
    obtain ⟨hx', hI, hDx⟩ := htd (i.cast hlen.symm)
    refine ⟨hv', (hcov.1 ⟨_, hv'⟩).symm ▸ (heq.symm ▸ hI), ?_⟩
    have heq' : (⟨c'.scope[(i.cast hlen.symm).val], hx'⟩ : Fin I.numVars) = φ ⟨_, hv'⟩ :=
      Fin.ext heq.symm
    dsimp only [Function.comp_apply]
    rwa [heq'] at hDx
  · obtain ⟨hv₁, heq₁⟩ := hmap i
    obtain ⟨hv₂, heq₂⟩ := hmap j
    have : c'.scope[(i.cast hlen.symm).val] = c'.scope[(j.cast hlen.symm).val] := by
      dsimp only [Fin.val_cast]
      rw [← heq₁, ← heq₂]
      exact congrArg (fun z => (φ z).val) (Fin.ext hij)
    exact hteq (i.cast hlen.symm) (j.cast hlen.symm) this

theorem restrictAllDoms_incidenceGraph_isAcyclic {d : ℕ} {T : MultiSortedCSP}
    (D : Fin T.numVars → Set (Fin d)) (hacyc : T.incidenceGraph.IsAcyclic) :
    (restrictAllDoms d T D).incidenceGraph.IsAcyclic := by
  let T' := restrictAllDoms d T D
  have hlen_c : T'.constraints.length = T.constraints.length := List.length_map _
  have hsc_eq (k : Fin T'.constraints.length) :
      T'.constraints[k.val].scope = (T.constraints[k.val]'(hlen_c ▸ k.isLt)).scope := by
    have hm := List.getElem_map (filterConstraint d T'.domains) (l := T.constraints) (i := k.val)
      (h := by simpa only [List.length_map] using hlen_c ▸ k.isLt)
    exact (congrArg MultiConstraint.scope hm).trans rfl
  let f : T'.incidenceGraph ↪g T.incidenceGraph :=
    { toFun := Sum.map id (Fin.cast hlen_c)
      inj' := Sum.map_injective.mpr ⟨Function.injective_id, Fin.cast_injective _⟩
      map_rel_iff' := by
        rintro (v | k) (u | l)
        · exact Iff.rfl
        · exact iff_of_eq (congrArg (fun s => v.val ∈ s) (hsc_eq l).symm)
        · exact iff_of_eq (congrArg (fun s => u.val ∈ s) (hsc_eq k).symm)
        · exact Iff.rfl }
  exact fun _ p hp => hacyc (p.map f.toHom) (hp.map f.injective)

/-- Every value `a ∈ I.domSet d y.val` removed by `n` iterations of `arcRound d I` from `D₀` is
blocked by a connected, well-formed, locally nonempty acyclic covering `(T, φ)` rooted at `u₀`
with `φ u₀ = y`. -/
theorem not_mem_arcRound_iter_exists_acyclicCovering {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1c : I.Is1Consistent d)
    (D₀ : Fin I.numVars → Set (Fin d)) (n : ℕ) (y : Fin I.numVars) {a : Fin d}
    (haI : a ∈ I.domSet d y.val) (hna : a ∉ (arcRound d I)^[n] D₀ y) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = y ∧
      ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ D₀ (φ v)) → σ u₀ ≠ a := by
  classical
  induction n generalizing y a with
  | zero =>
    obtain ⟨T, φ, u₀, h1, h2, h3, h4, h5, hφ⟩ := singleVar_acyclicCovering hwf hloc y
    exact ⟨T, φ, u₀, h1, h2, h3, h4, h5, hφ, fun σ _ hσD h => hna (h ▸ hφ ▸ hσD u₀)⟩
  | succ n ih =>
    let Dn := (arcRound d I)^[n] D₀
    have hna' : a ∉ arcRound d I Dn y := by rwa [Function.iterate_succ_apply'] at hna
    by_cases haDn : a ∈ Dn y
    · simp only [arcRound, Set.mem_inter_iff, Set.mem_ofPred_eq, haDn, haI, and_self, true_and,
        not_forall] at hna'
      obtain ⟨c, hc, i₀, hi₀, hno⟩ := hna'
      let hsc := (hwf.2.2 c hc).1
      let bad : Finset (Fin c.scope.length × Fin d) :=
        Finset.univ.filter fun p => p.2 ∈ I.domSet d c.scope[p.1.val] ∧
          p.2 ∉ Dn ⟨c.scope[p.1.val], hsc _ (List.getElem_mem p.1.isLt)⟩
      have hbuild : ∀ s : Finset (Fin c.scope.length × Fin d), s ⊆ bad →
          ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars)
            (κ : Fin c.scope.length → Fin T.numVars),
            T.WellFormed d ∧ T.isLocallyNonempty = true ∧
            T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
            T.IsCovering d I φ ∧
            (∀ j, φ (κ j) = ⟨c.scope[j.val], hsc _ (List.getElem_mem j.isLt)⟩) ∧
            (∀ σ ∈ T.solutionSet d, (σ ∘ κ) ∈ c.relSet d) ∧
            ∀ p ∈ s, ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ D₀ (φ v)) → σ (κ p.1) ≠ p.2 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨T, φ, κ, h1, h2, h3, h4, h5, hφ, hrel⟩ :=
            singleConstraint_acyclicCovering hwf hloc hc
          exact ⟨T, φ, κ, h1, h2, h3, h4, h5, hφ, hrel, fun _ hp => nomatch hp⟩
        | insert p s _ ihs =>
          intro hs
          obtain ⟨T₁, φ₁, κ₁, h1, h2, h3, h4, h5, hφ₁, hrel₁, hblk₁⟩ :=
            ihs ((Finset.subset_insert p s).trans hs)
          have hp := Finset.mem_filter.mp (hs (Finset.mem_insert_self p s))
          obtain ⟨T₂, φ₂, u₂, g1, g2, g3, g4, g5, hφ₂, hblk₂⟩ :=
            ih ⟨c.scope[p.1.val], hsc _ (List.getElem_mem p.1.isLt)⟩ hp.2.1 hp.2.2
          obtain ⟨T, φ, _, ι₁, ι₂, t1, t2, t3, t4, t5, _, hι₁, hι₂, hφ₁', hφ₂', hsol⟩ :=
            glue_acyclicCovering_at_root (κ₁ p.1) u₂ ((hφ₁ p.1).trans hφ₂.symm)
              h1 g1 h2 g2 h3 g3 h4 g4 h5 g5
          refine ⟨T, φ, ι₁ ∘ κ₁, t1, t2, t3, t4, t5, fun j => (hφ₁' (κ₁ j)).trans (hφ₁ j),
            fun σ hσ => hrel₁ (σ ∘ ι₁) (hsol σ hσ).1, fun q hq σ hσ hσD => ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · change σ (ι₁ (κ₁ q.1)) ≠ q.2
            rw [hι₁, ← hι₂]
            exact hblk₂ (σ ∘ ι₂) (hsol σ hσ).2 (fun v => hφ₂' v ▸ hσD (ι₂ v))
          · exact hblk₁ q hqs (σ ∘ ι₁) (hsol σ hσ).1 (fun v => hφ₁' v ▸ hσD (ι₁ v))
      obtain ⟨T, φ, κ, h1, h2, h3, h4, h5, hφ, hrel, hblk⟩ := hbuild bad Finset.Subset.rfl
      refine ⟨T, φ, κ i₀, h1, h2, h3, h4, h5, (hφ i₀).trans (Fin.ext hi₀),
        fun σ hσ hσD heq => ?_⟩
      obtain ⟨hdomt, heqt⟩ := h1c.1 c hc (σ ∘ κ) (hrel σ hσ)
      exact hno ⟨σ ∘ κ, hrel σ hσ, heq, fun j => ⟨hdomt j, hsc _ (List.getElem_mem j.isLt),
        by_contra fun hnot =>
          hblk (j, σ (κ j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdomt j, hnot⟩)
            σ hσ hσD rfl⟩, heqt⟩
    · exact ih y haI haDn

/-- Helly intersection for `t`-absorbing variable subdomains on `I.solutionSet d`: if every
subfamily of size `≤ k - 1` admits a simultaneous solution, then there is a global solution
landing in `F x` for all `x ∈ s`. -/
theorem helly_solutionSet_of_absorbing_family
    {d m k : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : I.HasPolymorphism d w)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    (s : Finset (Fin I.numVars)) (F : Fin I.numVars → Set (Fin d))
    (hF : ∀ x ∈ s,
      (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
        {a : I.domSet d x.val | a.val ∈ F x} Set.univ)
    (hsub : ∀ r ⊆ s, r.card ≤ k - 1 → ∃ σ ∈ I.solutionSet d, ∀ x ∈ r, σ x ∈ F x) :
    ∃ σ ∈ I.solutionSet d, ∀ x ∈ s, σ x ∈ F x := by
  let A_pi := IdemAlg.pi fun x : Fin I.numVars => I.domWNUAlg d w hw_idem hpoly x
  let Sol : Set (∀ x : Fin I.numVars, I.domSet d x.val) :=
    {u | (fun x => (u x).val) ∈ I.solutionSet d}
  have hSol : A_pi.IsSubalg Sol := by
    rintro n ⟨hnm⟩ u hu
    subst hnm
    refine ⟨fun x => hpoly.1 x.val x.isLt _ fun j => (u j x).property, fun c hc => ?_⟩
    have hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < I.numVars :=
      (hu ⟨0, NeZero.pos n⟩).2 c hc |>.1
    exact ⟨hsc, hpoly.2 c hc (fun j i => (u j ⟨c.scope[i.val], hsc i⟩).val)
      fun j => (hu j).2 c hc |>.2⟩
  have hF' : ∀ x ∈ s, hSol.subtypeAlg.IsAbsorbingInBy t
      {u : Sol | (u.val x).val ∈ F x} Set.univ := fun x hx =>
    (hF x hx).preimage (fun u : Sol => u.val x) fun _ _ => rfl
  have hsub' : ∀ r ⊆ s, r.card ≤ k - 1 → ∃ u : Sol, ∀ x ∈ r, (u.val x).val ∈ F x := by
    intro r hr hcard
    obtain ⟨σ, hσ, hσr⟩ := hsub r hr hcard
    exact ⟨⟨fun x => ⟨σ x, hσ.1 x⟩, hσ⟩, hσr⟩
  obtain ⟨u, hu⟩ := IdemAlg.helly_of_isAbsorbingInBy (A := hSol.subtypeAlg) (t := t) (s := s)
    (fun x => {u : Sol | (u.val x).val ∈ F x}) hF' hsub'
  exact ⟨fun x => (u.val x).val, u.property, hu⟩

/-! ### Public API and headline theorems -/

public section

/-- For any `w`-polymorphic instance `T`, `T.solutionSet d` is a subalgebra of
`(IdemAlg.wnuAlg m w hw_idem).pow T.numVars`. -/
theorem isSubalg_solutionSet_wnu {d m : ℕ} [NeZero m] {T : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : T.HasPolymorphism d w) :
    ((IdemAlg.wnuAlg m w hw_idem).pow T.numVars).IsSubalg (T.solutionSet d) := by
  rintro n ⟨hn⟩ u hu
  subst n
  refine ⟨fun v => hpoly.1 v.val v.isLt _ fun k => (hu k).1 v, fun c hc => ?_⟩
  have hsc : ∀ i : Fin c.scope.length, c.scope[i.val] < T.numVars :=
    (hu ⟨0, NeZero.pos m⟩).2 c hc |>.1
  exact ⟨hsc, hpoly.2 c hc (fun k i => u k ⟨c.scope[i.val], hsc i⟩) fun k => (hu k).2 c hc |>.2⟩

/-- Every `IsOneConsistentFamily` on a well-formed instance implies `I.isLocallyNonempty = true`. -/
theorem isLocallyNonempty_of_isOneConsistentFamily {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) {D : Fin I.numVars → Set (Fin d)} (hD : IsOneConsistentFamily d I D) :
    I.isLocallyNonempty = true := by
  obtain ⟨hwfR, _⟩ := restrictAllDoms_spec hwf D
  refine (I.isLocallyNonempty_iff hwf).mpr
    ⟨fun x => let ⟨a, ha⟩ := hD.1 x; ⟨a, hD.2.1 x ha⟩, fun c hc => ?_⟩
  obtain ⟨t, ht⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hwfR).mp hD.2.2.2).2 _
    (List.mem_map_of_mem hc)
  exact ⟨t, ((restrictAllDoms_relSet_iff hwf D hc t).mp ht).1⟩

/-- A variable assignment `σ` is a solution of `restrictAllDoms d T D` if and only if it is a
solution of `T` landing in `D v` at every variable `v`. -/
theorem mem_restrictAllDoms_solutionSet_iff {d : ℕ} {T : MultiSortedCSP}
    (hwf : T.WellFormed d) {D : Fin T.numVars → Set (Fin d)} {σ : Fin T.numVars → Fin d} :
    σ ∈ (restrictAllDoms d T D).solutionSet d ↔ σ ∈ T.solutionSet d ∧ ∀ v, σ v ∈ D v := by
  have hdom := (restrictAllDoms_spec hwf D).2
  refine ⟨fun ⟨hσdom, hσc⟩ => ⟨⟨fun v => ((hdom v).subset (hσdom v)).1, fun c hc => ?_⟩,
      fun v => ((hdom v).subset (hσdom v)).2⟩,
    fun ⟨⟨hσdom, hσc⟩, hσD⟩ => ⟨fun v => (hdom v).symm.subset ⟨hσdom v, hσD v⟩, fun c' hc' => ?_⟩⟩
  · obtain ⟨hsc, ht⟩ := hσc _ (List.mem_map_of_mem hc)
    exact ⟨hsc, ((restrictAllDoms_relSet_iff hwf D hc _).mp ht).1⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hsc, hrel⟩ := hσc c hc
    exact ⟨hsc, (restrictAllDoms_relSet_iff hwf D hc _).mpr
      ⟨hrel, fun i => ⟨hsc i, hσdom ⟨_, hsc i⟩, hσD ⟨_, hsc i⟩⟩,
        fun _ _ hij => congrArg σ (Fin.ext hij)⟩⟩

/-- Restricting a covering `(T, φ)` of a 1-consistent instance `I` along a 1-consistent sub-family
`D` yields a well-formed, locally nonempty, 1-consistent covering of `restrictAllDoms d I D` with
the same bipartite incidence graph; any `w`-subalgebra structure on `D` transfers to a polymorphism
of the restricted covering, and every solution pulls back to `T` inside `D ∘ φ`. -/
theorem restrictAllDoms_covering_spec {d : ℕ} {T I : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hcov : T.IsCovering d I φ)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsOneConsistentFamily d I D) :
    let T' := restrictAllDoms d T (D ∘ φ)
    T'.WellFormed d ∧
    (∀ v : Fin T.numVars, T'.domSet d v.val = D (φ v)) ∧
    T'.IsCovering d (restrictAllDoms d I D) φ ∧
    T'.Is1Consistent d ∧
    T'.isLocallyNonempty = true ∧
    (T.incidenceGraph.IsAcyclic → T'.incidenceGraph.IsAcyclic) ∧
    (∀ σ ∈ T'.solutionSet d, σ ∈ T.solutionSet d ∧ ∀ v, σ v ∈ D (φ v)) ∧
    (∀ {m : ℕ} [NeZero m] {w : (Fin m → Fin d) → Fin d}
      (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : I.HasPolymorphism d w),
      IsSubalgFamily I w hw_idem hpoly D → T'.HasPolymorphism d w) := by
  let T' := restrictAllDoms d T (D ∘ φ)
  obtain ⟨hwfT', hdomT'⟩ := restrictAllDoms_spec hwfT (D ∘ φ)
  obtain ⟨hwfI', _⟩ := restrictAllDoms_spec hwfI D
  have hdomT'_eq (v : Fin T.numVars) : T'.domSet d v.val = D (φ v) :=
    (hdomT' v).trans (by rw [hcov.1 v]; exact Set.inter_eq_right.mpr (hD.2.1 (φ v)))
  have hcov' : T'.IsCovering d (restrictAllDoms d I D) φ :=
    restrictAllDoms_covering_isCovering hwfT hwfI h1cI hcov hD.2.1
  have h1cT' : T'.Is1Consistent d := (MultiSortedCSP.isCovering_spec.{0} hcov').2.2.1 hD.2.2.1
  have hlocT' : T'.isLocallyNonempty = true :=
    (MultiSortedCSP.isLocallyNonempty_iff hwfT').mpr
      ⟨fun v => (hdomT'_eq v).symm ▸ hD.1 (φ v), fun c₁ hc₁ => by
        obtain ⟨c₂, hc₂, hlen, _, hrel⟩ := hcov'.2 c₁ hc₁
        obtain ⟨t, ht⟩ := ((MultiSortedCSP.isLocallyNonempty_iff hwfI').mp hD.2.2.2).2 c₂ hc₂
        exact ⟨fun i => t (i.cast hlen.symm), (hrel _).mpr ht⟩⟩
  refine ⟨hwfT', hdomT'_eq, hcov', h1cT', hlocT', restrictAllDoms_incidenceGraph_isAcyclic (D ∘ φ),
    fun σ hσ => ?_, fun hw_idem hpoly hsub => ?_⟩
  · refine ⟨⟨fun v => (hcov.1 v).symm ▸ hD.2.1 (φ v) ((hdomT'_eq v).subset (hσ.1 v)),
      fun c hc => ?_⟩, fun v => (hdomT'_eq v).subset (hσ.1 v)⟩
    obtain ⟨hsc, ht⟩ := hσ.2 _ (List.mem_map_of_mem hc)
    exact ⟨hsc, ((restrictAllDoms_relSet_iff hwfT (D ∘ φ) hc _).mp ht).1⟩
  · exact (MultiSortedCSP.isCovering_spec.{0} hcov').2.2.2.2.1
      (restrictAllDoms_hasPolymorphism hw_idem hwfI hpoly hsub)

/-- `arcConsistentClosure` preserves uniform `k`-ary absorption relative to any 1-consistent
super-family `D`. -/
theorem arcConsistentClosure_preserves_isAbsorbingInBy {d m k : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k))
    {F D : Fin I.numVars → Set (Fin d)} (hD : IsOneConsistentFamily d I D)
    (hFD : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
        {a : I.domSet d x.val | a.val ∈ F x} {a : I.domSet d x.val | a.val ∈ D x})
    (x : Fin I.numVars) :
    (I.domWNUAlg d w hw_idem hpoly x).IsAbsorbingInBy t
      {a : I.domSet d x.val | a.val ∈ arcConsistentClosure d I F x}
      {a : I.domSet d x.val | a.val ∈ D x} := by
  have hDfix : arcRound d I D = D :=
    (arcRound_eq_self_iff_isOneConsistent hwf
      (isLocallyNonempty_of_isOneConsistentFamily hwf hD) hD.1 hD.2.1).mpr hD
  have hiter : ∀ n y, (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
      {a : I.domSet d y.val | a.val ∈ (arcRound d I)^[n] F y}
      {a : I.domSet d y.val | a.val ∈ D y} := fun n => by
    induction n with
    | zero => exact hFD
    | succ n ih =>
        intro y
        rw [Function.iterate_succ_apply']
        simpa only [hDfix] using arcRound_isAbsorbingInBy hw_idem hwf hpoly t ih y
  exact hiter _ x

/-- Simultaneous acyclic-covering obstruction for any finite set `s` of domain values pruned by
`arcConsistentClosure d I D₀` at `y`. -/
theorem exists_acyclicCovering_blocking_finset {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1c : I.Is1Consistent d)
    (D₀ : Fin I.numVars → Set (Fin d)) (y : Fin I.numVars) (s : Finset (Fin d))
    (hs : ∀ a ∈ s, a ∈ I.domSet d y.val ∧ a ∉ arcConsistentClosure d I D₀ y) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = y ∧
      ∀ a ∈ s, ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ D₀ (φ v)) → σ u₀ ≠ a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨T₀, φ₀, u₀, h1, h2, h3, h4, h5, hφ₀⟩ := singleVar_acyclicCovering hwf hloc y
      exact ⟨T₀, φ₀, u₀, h1, h2, h3, h4, h5, hφ₀, fun _ ha => nomatch ha⟩
  | insert a s _ ih =>
      obtain ⟨T₁, φ₁, u₁, hwf₁, hloc₁, hacyc₁, hconn₁, hcov₁, hφ₁, hblk₁⟩ :=
        ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      have ha_bad := hs a (Finset.mem_insert_self a s)
      obtain ⟨T₂, φ₂, u₂, hwf₂, hloc₂, hacyc₂, hconn₂, hcov₂, hφ₂, hblk₂⟩ :=
        not_mem_arcRound_iter_exists_acyclicCovering hwf hloc h1c D₀ (I.numVars * d + 1) y
          ha_bad.1 ha_bad.2
      obtain ⟨T, φ, u₀, ι₁, ι₂, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, hι₁, hι₂,
        hφ₁', hφ₂', hsol⟩ :=
        glue_acyclicCovering_at_root u₁ u₂ (hφ₁.trans hφ₂.symm) hwf₁ hwf₂ hloc₁ hloc₂
          hacyc₁ hacyc₂ hconn₁ hconn₂ hcov₁ hcov₂
      refine ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ.trans hφ₁, fun b hb σ hσ hσD => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · rw [← hι₂]
        exact hblk₂ (σ ∘ ι₂) (hsol σ hσ).2 (fun v => hφ₂' v ▸ hσD (ι₂ v))
      · rw [← hι₁]
        exact hblk₁ b hbs (σ ∘ ι₁) (hsol σ hσ).1 (fun v => hφ₁' v ▸ hσD (ι₁ v))

/-- Pulls back a `k`-ary absorbing subdomain `C` of a `w`-subalgebra `(hsub y₀).2.2.subtypeAlg` to
the domain WNU algebra of any variable `v` of a `w`-polymorphic instance `T` whose domain equals
`D y₀`. -/
theorem isAbsorbingInBy_domWNUAlg_of_subalg {d m k : ℕ} [NeZero m] {I T : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    {hpoly : I.HasPolymorphism d w} {hpolyT : T.HasPolymorphism d w}
    {D : Fin I.numVars → Set (Fin d)} (hsub : IsSubalgFamily I w hw_idem hpoly D)
    {y₀ : Fin I.numVars} {v : Fin T.numVars} (hdom : T.domSet d v.val = D y₀)
    {C : Set (Fin d)} {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)}
    (ht : (hsub y₀).2.2.subtypeAlg.IsAbsorbingInBy t {a | a.val.val ∈ C} Set.univ) :
    (T.domWNUAlg d w hw_idem hpolyT v).IsAbsorbingInBy t
      {a : T.domSet d v.val | a.val ∈ C} Set.univ := by
  exact ht.preimage (A := T.domWNUAlg d w hw_idem hpolyT v)
    (fun a : T.domSet d v.val =>
      ⟨⟨a.val, (hsub y₀).2.1 (hdom.subset a.property)⟩, hdom.subset a.property⟩)
    fun {n} f _ => match n, f with | _, ⟨rfl⟩ => rfl

/-- Restricting a single variable `y₀` of a 1-consistent `w`-subalgebra family `D` to a nonempty
binary absorbing subalgebra `C ⊆ D y₀` keeps `arcConsistentClosure` pointwise nonempty. -/
theorem arcConsistentClosure_nonempty_of_binAbs {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {D : Fin I.numVars → Set (Fin d)} (hD : IsOneConsistentFamily d I D)
    (hsub : IsSubalgFamily I w hw_idem hpoly D)
    (y₀ : Fin I.numVars) {C : Set (Fin d)} (hCne : C.Nonempty) (hCD : C ⊆ D y₀)
    (hC : (hsub y₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ C})
    (z : Fin I.numVars) :
    (arcConsistentClosure d I (Function.update D y₀ C) z).Nonempty := by
  classical
  obtain ⟨t, ht⟩ := hC
  let I' := restrictAllDoms d I D
  obtain ⟨hwfI', hdomI'⟩ := restrictAllDoms_spec hwf D
  have hdomI'_eq (x : Fin I.numVars) : I'.domSet d x.val = D x :=
    (hdomI' x).trans (Set.inter_eq_right.mpr (hD.2.1 x))
  let U := Function.update D y₀ C
  have hUD (x : Fin I.numVars) : U x ⊆ D x := by
    by_cases hx : x = y₀
    · subst hx
      simpa only [U, Function.update_self] using hCD
    · simp only [U, Function.update_of_ne hx, Set.Subset.rfl]
  have hclo_eq : arcConsistentClosure d I' U = arcConsistentClosure d I U :=
    arcConsistentClosure_restrictAllDoms hwf hD.2.1 hUD
  let bad : Finset (Fin d) :=
    Finset.univ.filter fun a => a ∈ I'.domSet d z.val ∧ a ∉ arcConsistentClosure d I' U z
  obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, _, hcovT, hφu₀, hblk⟩ :=
    exists_acyclicCovering_blocking_finset hwfI' hD.2.2.2 hD.2.2.1 U z bad
      fun _ ha => (Finset.mem_filter.mp ha).2
  have hcov_spec := MultiSortedCSP.isCovering_spec.{0} hcovT
  have hpolyT : T.HasPolymorphism d w :=
    hcov_spec.2.2.2.2.1 (restrictAllDoms_hasPolymorphism hw_idem hwf hpoly hsub)
  have hdomT_eq (v : Fin T.numVars) : T.domSet d v.val = D (φ v) :=
    (hcovT.1 v).trans (hdomI'_eq (φ v))
  let S : Finset (Fin T.numVars) := Finset.univ.filter fun v => φ v = y₀
  obtain ⟨hTne, hText, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT
    (hcov_spec.2.2.1 hD.2.2.1) hlocT hacycT
  obtain ⟨σ, hσ, hσS⟩ := helly_solutionSet_of_absorbing_family hw_idem hpolyT t S (fun _ => C)
    (fun v hv => isAbsorbingInBy_domWNUAlg_of_subalg hw_idem hsub
      ((Finset.mem_filter.mp hv).2 ▸ hdomT_eq v) ht)
    fun r hr hrc => by
      rcases Finset.eq_empty_or_nonempty r with rfl | ⟨v, hv⟩
      · exact let ⟨σ, hσ⟩ := hTne; ⟨σ, hσ, fun _ h => nomatch h⟩
      · obtain ⟨c₀, hc₀⟩ := hCne
        obtain ⟨σ, hσ, hσv⟩ := hText v c₀
          ((hdomT_eq v).symm.subset ((Finset.mem_filter.mp (hr hv)).2.symm ▸ hCD hc₀))
        exact ⟨σ, hσ, fun u hu => (Finset.card_le_one.mp hrc u hu v hv) ▸ hσv ▸ hc₀⟩
  refine ⟨σ u₀, hclo_eq ▸ by_contra fun hnot => hblk (σ u₀)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφu₀ ▸ (hcovT.1 u₀).subset (hσ.1 u₀), hnot⟩)
      σ hσ (fun v => ?_) rfl⟩
  by_cases hv : (⟨(φ v).val, (φ v).isLt⟩ : Fin I.numVars) = y₀
  · exact show σ v ∈ Function.update D y₀ C ⟨(φ v).val, (φ v).isLt⟩ by
      rw [hv, Function.update_self]
      exact hσS v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (congrArg Fin.val hv)⟩)
  · exact show σ v ∈ Function.update D y₀ C ⟨(φ v).val, (φ v).isLt⟩ by
      rw [Function.update_of_ne hv]
      exact (hdomT_eq v).subset (hσ.1 v)

/-- Ternary Helly specialization of `helly_solutionSet_of_absorbing_family`: if a uniform set `B`
is ternary `t`-absorbing on every variable `v ∈ S`, `T` has a solution, every single variable in
`S` extends with a value in `B`, and every distinct pair in `S` extends with both values in `B`,
then `T` has a solution mapping all of `S` into `B`. -/
theorem helly_solutionSet_of_ternaryAbs_pair {d m : ℕ} [NeZero m] {T : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : T.HasPolymorphism d w)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 3))
    (S : Finset (Fin T.numVars)) (B : Set (Fin d))
    (hF : ∀ v ∈ S, (T.domWNUAlg d w hw_idem hpoly v).IsAbsorbingInBy t
      {a : T.domSet d v.val | a.val ∈ B} Set.univ)
    (hne : (T.solutionSet d).Nonempty)
    (hsingle : ∀ v ∈ S, ∃ σ ∈ T.solutionSet d, σ v ∈ B)
    (hpair : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ ≠ v₂ → ∃ σ ∈ T.solutionSet d, σ v₁ ∈ B ∧ σ v₂ ∈ B) :
    ∃ σ ∈ T.solutionSet d, ∀ v ∈ S, σ v ∈ B := by
  refine helly_solutionSet_of_absorbing_family hw_idem hpoly t S (fun _ => B) hF fun r hr hrc => ?_
  rcases Finset.eq_empty_or_nonempty r with rfl | ⟨v₁, hv₁⟩
  · exact let ⟨σ, hσ⟩ := hne; ⟨σ, hσ, fun _ h => nomatch h⟩
  · by_cases h1 : r.card ≤ 1
    · obtain ⟨σ, hσ, hσ₁⟩ := hsingle v₁ (hr hv₁)
      exact ⟨σ, hσ, fun u hu => (Finset.card_le_one.mp h1 u hu v₁ hv₁) ▸ hσ₁⟩
    · obtain ⟨v₂, hv₂, hne12⟩ : ∃ v₂ ∈ r, v₂ ≠ v₁ := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le h1)
        exact if hav : a = v₁ then ⟨b, hb, hav ▸ hab.symm⟩ else ⟨a, ha, hav⟩
      obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := hpair v₁ (hr hv₁) v₂ (hr hv₂) hne12.symm
      refine ⟨σ, hσ, fun u hu => ?_⟩
      have heq2 : ({v₁, v₂} : Finset _) = r := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hv₁ (Finset.singleton_subset_iff.mpr hv₂))
        (by rw [Finset.card_pair hne12.symm]; omega)
      rw [← heq2, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption

end

end Cslib.Complexity.FinCSP
