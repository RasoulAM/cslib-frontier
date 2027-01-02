/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ExpandedCovering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure
public import CslibFrontier.Logics.Polymorphism.Absorption.Binary
public import CslibFrontier.Logics.Polymorphism.FourTypes.Basic

import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.PairInter
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.TreeGlue
import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear
import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse

/-!
# Arc-Consistency Closure, Acyclic Coverings, and Nonlinear 1-Consistent Strategies

This module provides the public entry point for semantic arc-consistency closure, acyclic-covering
obstructions, and prioritized nonlinear 1-consistent strategies for multi-sorted finite-domain CSPs
(`MultiSortedCSP`) carrying a special-WNU polymorphism `w`:

1. **Arc-consistency closure and acyclic-covering obstructions** (definitions re-exported from
   `NonlinearStrategy.ArcClosure`, with tree-gluing helpers in `NonlinearStrategy.TreeGlue`):
   `arcRound`, `arcConsistentClosure`, `IsOneConsistentFamily`, `arcConsistentClosure_spec`,
   `exists_acyclicCovering_blocking_arcConsistentClosure`,
   `acyclicCovering_pair_extends_of_cycleConsistent`, and
   `arcConsistentClosure_nonempty_of_ternaryAbs`.
2. **Prioritized nonlinear 1-consistent strategies** (`IsNonlinearReductionStep` and
   `IsNonlinearStrategy` re-exported from `NonlinearStrategy.ArcClosure`, with pairwise-step
   machinery in `NonlinearStrategy.PairInter`): `strategy_solution_inter_pair`,
   `exists_next_nonlinear_strategy_step`, and `exists_nonlinear_closed_strategy` —
   pairwise compatibility of any nonlinear 1-consistent strategy with a next prioritized reduction
   on any connected acyclic covering (`strategy_solution_inter_pair`), single-step nonemptiness of
   `arcConsistentClosure` (`exists_next_nonlinear_strategy_step`), and termination in a
   nonlinear-closed strategy whose final domains are binary-absorption-free, central-free, and free
   of proper polynomially complete congruences (`exists_nonlinear_closed_strategy`).

## Main definitions

* `Cslib.Complexity.FinCSP.arcRound`
* `Cslib.Complexity.FinCSP.arcConsistentClosure`
* `Cslib.Complexity.FinCSP.IsOneConsistentFamily`
* `Cslib.Complexity.FinCSP.IsNonlinearReductionStep`
* `Cslib.Complexity.FinCSP.IsNonlinearStrategy`

## Main results

* `Cslib.Complexity.FinCSP.arcConsistentClosure_spec`
* `Cslib.Complexity.FinCSP.exists_acyclicCovering_blocking_arcConsistentClosure`
* `Cslib.Complexity.FinCSP.acyclicCovering_pair_extends_of_cycleConsistent`
* `Cslib.Complexity.FinCSP.arcConsistentClosure_nonempty_of_ternaryAbs`
* `Cslib.Complexity.FinCSP.strategy_solution_inter_pair`
* `Cslib.Complexity.FinCSP.exists_next_nonlinear_strategy_step`
* `Cslib.Complexity.FinCSP.exists_nonlinear_closed_strategy`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

public section

/-- Full specification of `arcConsistentClosure`: subset of `D ∩ D_I`, fixpoint of `arcRound`,
monotone, greatest `arcRound`-fixpoint inside `D`, preserves `w`-subalgebras, and yields an
`IsOneConsistentFamily` whenever pointwise nonempty on a well-formed locally nonempty instance. -/
theorem arcConsistentClosure_spec {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (D : Fin I.numVars → Set (Fin d)) :
    let Dstar := arcConsistentClosure d I D
    (∀ x, Dstar x ⊆ D x ∩ I.domSet d x.val) ∧
    arcRound d I Dstar = Dstar ∧
    (∀ E, (∀ x, E x ⊆ D x) → arcRound d I E = E → ∀ x, E x ⊆ Dstar x) ∧
    (∀ {D'}, (∀ x, D x ⊆ D' x) → ∀ x, Dstar x ⊆ arcConsistentClosure d I D' x) ∧
    (∀ {m : ℕ} [NeZero m] {w : (Fin m → Fin d) → Fin d}
      (hw_idem : ∀ a : Fin d, w (fun _ => a) = a) (hpoly : I.HasPolymorphism d w),
      (∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSubalg {a | a.val ∈ D x}) →
      ∀ x, (I.domWNUAlg d w hw_idem hpoly x).IsSubalg {a | a.val ∈ Dstar x}) ∧
    (I.isLocallyNonempty = true → (∀ x, (Dstar x).Nonempty) →
      IsOneConsistentFamily d I Dstar) := by
  let Dstar := arcConsistentClosure d I D
  have hsub : ∀ x, Dstar x ⊆ D x ∩ I.domSet d x.val := fun x => by
    have h1 := arcRound_subset ((arcRound d I)^[I.numVars * d] D) x
    have h2 := arcRound_iter_subset D (I.numVars * d) x
    dsimp only [Dstar, arcConsistentClosure]
    rw [Function.iterate_succ_apply']
    exact fun a ha => ⟨h2 (h1 ha).1, (h1 ha).2⟩
  have hfix : arcRound d I Dstar = Dstar := arcRound_iter_fixpoint D
  refine ⟨hsub, hfix, fun E hED hEfix x => ?_, fun hDD' x => arcRound_iter_mono hDD' _ x,
    fun {m} _ {w} hw_idem hpoly hD x => ?_, fun hloc hne =>
      (arcRound_eq_self_iff_isOneConsistent hwf hloc hne
        fun x => (hsub x).trans Set.inter_subset_right).mp hfix⟩
  · have hiter : ∀ n, (arcRound d I)^[n] E = E := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hEfix]
    simpa only [Dstar, arcConsistentClosure, hiter] using
      arcRound_iter_mono hED (I.numVars * d + 1) x
  · have hiter : ∀ n y, (I.domWNUAlg d w hw_idem hpoly y).IsSubalg
        {a : I.domSet d y.val | a.val ∈ (arcRound d I)^[n] D y} := fun n => by
      induction n with
      | zero => exact hD
      | succ n ih =>
          intro y
          rw [Function.iterate_succ_apply']
          exact arcRound_isSubalg hw_idem hwf hpoly ih y
    exact hiter _ x

/-- Acyclic-covering obstruction for `arcConsistentClosure`: for any `y` and `D₀`, there is a
connected, well-formed, locally nonempty acyclic covering `(T, φ)` of `I` rooted at `u₀` with
`φ u₀ = y` such that every solution of `T` lying in `D₀ ∘ φ` maps `u₀` into
`arcConsistentClosure d I D₀ y`. -/
theorem exists_acyclicCovering_blocking_arcConsistentClosure {d : ℕ} {I : MultiSortedCSP}
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (h1c : I.Is1Consistent d)
    (D₀ : Fin I.numVars → Set (Fin d)) (y : Fin I.numVars) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin I.numVars) (u₀ : Fin T.numVars),
      T.WellFormed d ∧ T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧ T.incidenceGraph.Connected ∧
      T.IsCovering d I φ ∧ φ u₀ = y ∧
      ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ D₀ (φ v)) →
        σ u₀ ∈ arcConsistentClosure d I D₀ y := by
  classical
  let bad : Finset (Fin d) :=
    Finset.univ.filter fun a => a ∈ I.domSet d y.val ∧ a ∉ arcConsistentClosure d I D₀ y
  obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, hblk⟩ :=
    exists_acyclicCovering_blocking_finset hwf hloc h1c D₀ y bad
      fun _ ha => (Finset.mem_filter.mp ha).2
  refine ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, hφ, fun σ hσ hσD => ?_⟩
  by_contra hnot
  have haI : σ u₀ ∈ I.domSet d y.val := hφ ▸ (hcovT.1 u₀).subset (hσ.1 u₀)
  exact hblk (σ u₀) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haI, hnot⟩) σ hσ hσD rfl

/-- In a connected, well-formed acyclic covering `(T, φ)` of a cycle-consistent instance `I`, any
two variables `v₁, v₂` with the same image `φ v₁ = φ v₂` admit a solution of `T` assigning them
the same value `a ∈ I.domSet d (φ v₁).val`. -/
theorem acyclicCovering_pair_extends_of_cycleConsistent {d : ℕ} {T I : MultiSortedCSP}
    {φ : Fin T.numVars → Fin I.numVars}
    (hccI : I.IsCycleConsistent d) (hwfT : T.WellFormed d)
    (hacyc : T.incidenceGraph.IsAcyclic) (hconn : T.incidenceGraph.Connected)
    (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hφ : φ v₁ = φ v₂) {a : Fin d}
    (ha : a ∈ I.domSet d (φ v₁).val) :
    ∃ σ ∈ T.solutionSet d, σ v₁ = a ∧ σ v₂ = a := by
  have hcov_spec := MultiSortedCSP.isCovering_spec.{0} hcov
  refine acyclic_pair_extends_of_pathRel hwfT (hcov_spec.2.2.1 hccI.1) hacyc hconn v₁ v₂
    ((hcov.1 v₂).symm ▸ hφ ▸ ha) fun ps hps => ?_
  obtain ⟨psI, hpsI, hrelEq⟩ := hcov_spec.2.1 hps
  exact hrelEq ▸ hccI.2 (φ v₁).val (φ v₁).isLt a ha psI (hφ ▸ hpsI)

/-- Restricting a single variable `x₀` of a cycle-consistent, locally nonempty `w`-invariant
instance `I` to a nonempty ternary `t`-absorbing subdomain `B` keeps `arcConsistentClosure`
pointwise nonempty, yielding an `IsOneConsistentFamily` and `IsSubalgFamily` with `D x₀ ⊆ B`
whose domains remain `t`-absorbing in `I.domSet d`. -/
theorem arcConsistentClosure_nonempty_of_ternaryAbs {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true) (hcc : I.IsCycleConsistent d)
    (hpoly : I.HasPolymorphism d w) (x₀ : Fin I.numVars) {B : Set (Fin d)}
    (hBne : B.Nonempty) (hBsub : B ⊆ I.domSet d x₀.val)
    (t : (IdemAlg.wnuSig m).toLanguage.Term (Fin 3))
    (ht : (I.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : I.domSet d x₀.val | a.val ∈ B} Set.univ) :
    let D := arcConsistentClosure d I (Function.update (fun y => I.domSet d y.val) x₀ B)
    IsOneConsistentFamily d I D ∧ IsSubalgFamily I w hw_idem hpoly D ∧ D x₀ ⊆ B ∧
    ∀ y : Fin I.numVars, (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
      {a : I.domSet d y.val | a.val ∈ D y} Set.univ := by
  classical
  let top (y : Fin I.numVars) : Set (Fin d) := I.domSet d y.val
  let U := Function.update top x₀ B
  have htu (y : Fin I.numVars) : {a : I.domSet d y.val | a.val ∈ top y} = Set.univ :=
    Set.eq_univ_of_forall fun a => a.property
  have hne (z : Fin I.numVars) : (arcConsistentClosure d I U z).Nonempty := by
    obtain ⟨T, φ, u₀, hwfT, hlocT, hacycT, hconnT, hcovT, _, hblk⟩ :=
      exists_acyclicCovering_blocking_arcConsistentClosure hwf hloc hcc.1 U z
    have hspecT := MultiSortedCSP.isCovering_spec.{0} hcovT
    have hpolyT : T.HasPolymorphism d w := hspecT.2.2.2.2.1 hpoly
    obtain ⟨hTne, hText, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T hwfT
      (hspecT.2.2.1 hcc.1) hlocT hacycT
    obtain ⟨b₀, hb₀⟩ := hBne
    obtain ⟨σ, hσ, hσS⟩ := helly_solutionSet_of_ternaryAbs_pair hw_idem hpolyT t
      (Finset.univ.filter fun v => φ v = x₀) B
      (fun v hv => by
        exact ht.preimage (A := T.domWNUAlg d w hw_idem hpolyT v)
          (fun a : T.domSet d v.val =>
            ⟨a.val, (Finset.mem_filter.mp hv).2 ▸ (hcovT.1 v).subset a.property⟩)
          fun {n} f _ => match n, f with | _, ⟨rfl⟩ => rfl)
      hTne
      (fun v hv =>
        let ⟨σ, hσ, hσv⟩ := hText v b₀
          ((hcovT.1 v).symm.subset ((Finset.mem_filter.mp hv).2.symm ▸ hBsub hb₀))
        ⟨σ, hσ, hσv ▸ hb₀⟩)
      (fun v₁ hv₁ v₂ hv₂ _ =>
        let hf₁ : φ v₁ = x₀ := (Finset.mem_filter.mp hv₁).2
        let ⟨σ, hσ, hσ₁, hσ₂⟩ := acyclicCovering_pair_extends_of_cycleConsistent hcc hwfT
          hacycT hconnT hcovT v₁ v₂ (hf₁.trans (Finset.mem_filter.mp hv₂).2.symm)
          (hf₁.symm ▸ hBsub hb₀)
        ⟨σ, hσ, hσ₁ ▸ hb₀, hσ₂ ▸ hb₀⟩)
    refine ⟨σ u₀, hblk σ hσ fun v => ?_⟩
    by_cases hv : φ v = x₀
    · rw [hv]
      simpa only [U, Function.update_self] using
        hσS v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    · simpa only [U, Function.update_of_ne hv] using (hcovT.1 v).subset (hσ.1 v)
  have hUabs (y : Fin I.numVars) : (I.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
      {a : I.domSet d y.val | a.val ∈ U y} {a : I.domSet d y.val | a.val ∈ top y} := by
    rw [htu y]
    by_cases hy : y = x₀
    · subst hy
      simpa only [U, Function.update_self] using ht
    · rw [show {a : I.domSet d y.val | a.val ∈ U y} = Set.univ from
        Set.eq_univ_of_forall fun a => by
          simpa only [U, Function.update_of_ne hy, top, Set.mem_ofPred_eq] using a.property]
      exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, Set.Subset.rfl, fun _ _ _ _ => trivial⟩
  have hspecC := arcConsistentClosure_spec hwf U
  have hDabs := arcConsistentClosure_preserves_isAbsorbingInBy hw_idem hwf hpoly t
    (isOneConsistentFamily_top hwf hloc hcc.1) hUabs
  refine ⟨hspecC.2.2.2.2.2 hloc hne,
    fun y => ⟨hne y, (hspecC.1 y).trans Set.inter_subset_right,
      hspecC.2.2.2.2.1 hw_idem hpoly (fun z => (hUabs z).1) y⟩,
    ((hspecC.1 x₀).trans Set.inter_subset_left).trans (by simp only [U, Function.update_self,
      Set.Subset.rfl]),
    fun y => htu y ▸ hDabs y⟩

/-- Pairwise compatibility of a nonlinear 1-consistent strategy with a next prioritized nonlinear
reduction on any connected acyclic covering `(T, φ)` of a cycle-consistent instance `I`: for any
`v₁, v₂` with `φ v₁ = φ v₂ = y₀`, the strategy-restricted covering admits a solution placing both
`v₁` and `v₂` in `C`. -/
theorem strategy_solution_inter_pair {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C)
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic)
    (hconn : T.incidenceGraph.Connected) (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hv₁ : φ v₁ = y₀) (hv₂ : φ v₂ = y₀) :
    ∃ σ ∈ (restrictAllDoms d T (D (Fin.last s) ∘ φ)).solutionSet d,
      σ v₁ ∈ C ∧ σ v₂ ∈ C := by
  have htI (x : Fin I.numVars) : (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm :=
    ⟨m, IdemAlg.wnuTerm m, IdemAlg.isTaylorTerm_of_isWNUTerm (hspecI x).1⟩
  have hind : ∀ k (hk : k ≤ s),
      ∃ σ ∈ (restrictAllDoms d T (D ⟨k, Nat.lt_succ_of_le hk⟩ ∘ φ)).solutionSet d,
        σ v₁ ∈ C ∧ σ v₂ ∈ C := fun k => by
    induction k with
    | zero =>
      intro _
      obtain ⟨c₀, hc₀⟩ := hstep.1
      have hc₀I : c₀ ∈ I.domSet d (φ v₁).val :=
        hv₁.symm ▸ (hstrat.2.1 (Fin.last s)).2.1 y₀ (hstep.2.1.subset hc₀)
      obtain ⟨σ, hσ, hσ1, hσ2⟩ := acyclicCovering_pair_extends_of_cycleConsistent hccI hwfT hacyc
        hconn hcov v₁ v₂ (hv₁.trans hv₂.symm) hc₀I
      exact ⟨σ, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
        ⟨hσ, fun v => show σ v ∈ D 0 (φ v) from hstrat.1.symm ▸ (hcov.1 v).subset (hσ.1 v)⟩,
        hσ1.symm ▸ hc₀, hσ2.symm ▸ hc₀⟩
    | succ k ih =>
      intro hk
      let j : Fin s := ⟨k, hk⟩
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨y_j, C_j, hstep_j, hDj_succ⟩ := hstrat.2.2.choose_spec j
      have hsub_j := hstrat.2.2.choose j.castSucc
      have hDs_sub : ∀ x, D (Fin.last s) x ⊆
          arcConsistentClosure d I (Function.update (D j.castSucc) y_j C_j) x :=
        fun x => hDj_succ ▸ isNonlinearStrategy_antitone hstrat (Fin.le_last j.succ) x
      rcases hstep_j.2.2 with hBA | ⟨_, hCent⟩ | ⟨hBC_j, θ_j, hθ_j, hθ_jne, hθ_jPC, a_j, hC_jeq⟩
      · exact hDj_succ.symm ▸ strategy_step_abs_or_central hw_idem hwfI hccI.1 hpolyI
          (hstrat.2.1 j.castSucc) hsub_j hstep_j.2.1.subset (Or.inl hBA) (hstrat.2.1 (Fin.last s))
          hsub_s hDs_sub ((htI y₀).subtype (hsub_s y₀).2.2) hstep hwfT hacyc hcov v₁ v₂ hv₁ hv₂
          hprev
      · exact hDj_succ.symm ▸ strategy_step_abs_or_central hw_idem hwfI hccI.1 hpolyI
          (hstrat.2.1 j.castSucc) hsub_j hstep_j.2.1.subset (Or.inr hCent) (hstrat.2.1 (Fin.last s))
          hsub_s hDs_sub ((htI y₀).subtype (hsub_s y₀).2.2) hstep hwfT hacyc hcov v₁ v₂ hv₁ hv₂
          hprev
      · exact strategy_step_pc hw_idem hwfI hccI.1 hpolyI htI hstrat hsub_s hstep j hsub_j
          (hBC_j y_j).1 (hBC_j y_j).2 hθ_j hθ_jne hθ_jPC a_j hC_jeq hDj_succ hwfT hacyc hcov
          v₁ v₂ hv₁ hv₂ hprev
  exact hind s le_rfl

end

/-! ### Internal helpers: single-step strategy extension (`exists_next_nonlinear_strategy_step`) -/

/-- Central-reduction branch of `exists_next_nonlinear_strategy_step`: restricting `y₀` to a
nonempty central subuniverse `C ⊂ D (Fin.last s) y₀` keeps `arcConsistentClosure` pointwise
nonempty via ternary Helly intersection and `strategy_solution_inter_pair`. -/
theorem exists_next_step_nonempty_central {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C)
    (hCent : (hsub_s y₀).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ C})
    (z : Fin I.numVars) :
    (arcConsistentClosure d I (Function.update (D (Fin.last s)) y₀ C) z).Nonempty := by
  classical
  let Ds := D (Fin.last s)
  let U := Function.update Ds y₀ C
  have hDs1c : IsOneConsistentFamily d I Ds := hstrat.2.1 (Fin.last s)
  have hlocI := isLocallyNonempty_of_isOneConsistentFamily hwfI hDs1c
  obtain ⟨T, φ, u₀, hwfT, _, hacycT, hconnT, hcovT, _, hblk⟩ :=
    exists_acyclicCovering_blocking_arcConsistentClosure hwfI hlocI hccI.1 U z
  obtain ⟨hwfT', hdomT', _, h1cT', hlocT', hacycT', hpull, hpoly_fn⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI hccI.1 hcovT hDs1c
  let T' := restrictAllDoms d T (Ds ∘ φ)
  have hpolyT' : T'.HasPolymorphism d w := hpoly_fn hw_idem hpolyI hsub_s
  obtain ⟨t, ht⟩ := IdemAlg.exists_ternary_absorbing_of_isCentralSubalg _ hCent
  let S : Finset (Fin T'.numVars) := Finset.univ.filter fun v => φ v = y₀
  obtain ⟨hT'ne, hT'ext, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T' hwfT' h1cT' hlocT'
    (hacycT' hacycT)
  obtain ⟨c₀, hc₀⟩ := hstep.1
  obtain ⟨σ, hσ, hσS⟩ := helly_solutionSet_of_ternaryAbs_pair hw_idem hpolyT' t S C
    (fun v hv => isAbsorbingInBy_domWNUAlg_of_subalg hw_idem hsub_s
      ((Finset.mem_filter.mp hv).2 ▸ hdomT' v) ht)
    hT'ne
    (fun v hv =>
      let ⟨σ, hσ, hσv⟩ := hT'ext v c₀
        ((hdomT' v).symm.subset ((Finset.mem_filter.mp hv).2.symm ▸ hstep.2.1.subset hc₀))
      ⟨σ, hσ, hσv ▸ hc₀⟩)
    (fun v₁ hv₁ v₂ hv₂ _ => strategy_solution_inter_pair hw_idem hwfI hccI hpolyI hspecI hstrat
      hsub_s hstep hwfT hacycT hconnT hcovT v₁ v₂ (Finset.mem_filter.mp hv₁).2
      (Finset.mem_filter.mp hv₂).2)
  obtain ⟨hσT, hσD⟩ := hpull σ hσ
  refine ⟨σ u₀, hblk σ hσT fun v => ?_⟩
  by_cases hv : φ v = y₀
  · rw [hv]
    simpa only [U, Function.update_self] using hσS v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · simpa only [U, Function.update_of_ne hv] using hσD v

/-- PC-congruence branch of `exists_next_nonlinear_strategy_step`: restricting `y₀` to a class of a
proper polynomially complete congruence keeps `arcConsistentClosure` pointwise nonempty via
`subdirect_pc_primeLinear_decomp` and `strategy_solution_inter_pair`. -/
theorem exists_next_step_nonempty_pc {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C)
    (hBC : ∀ z, (hsub_s z).2.2.subtypeAlg.IsBinAbsFree ∧ (hsub_s z).2.2.subtypeAlg.IsCentralFree)
    {θ : SetRel {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀}
                {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀}}
    (hθ : (hsub_s y₀).2.2.subtypeAlg.IsCong θ) (hθne : θ ≠ Set.univ)
    (hθPC : hθ.quotAlg.IsPolynomiallyComplete)
    (a₀ : {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀})
    (hCeq : ({a : {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀} | a.val.val ∈ C}) =
      {b | (a₀, b) ∈ θ})
    (z : Fin I.numVars) :
    (arcConsistentClosure d I (Function.update (D (Fin.last s)) y₀ C) z).Nonempty := by
  classical
  let Ds := D (Fin.last s)
  let U := Function.update Ds y₀ C
  have hDs1c := hstrat.2.1 (Fin.last s)
  obtain ⟨T, φ, u₀, hwfT, _, hacycT, hconnT, hcovT, _, hblk⟩ :=
    exists_acyclicCovering_blocking_arcConsistentClosure hwfI
      (isLocallyNonempty_of_isOneConsistentFamily hwfI hDs1c) hccI.1 U z
  obtain ⟨hwfT', hdomT', _, h1cT', hlocT', hacycT', hpull, hpoly_fn⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI hccI.1 hcovT hDs1c
  let T' := restrictAllDoms d T (Ds ∘ φ)
  let ι := {v : Fin T'.numVars // φ v = y₀}
  let toAy (σ : Fin T'.numVars → Fin d) (hσ : σ ∈ T'.solutionSet d) (v : ι) :
      {a : I.domSet d y₀.val // a.val ∈ Ds y₀} :=
    have hv : σ v.val ∈ Ds y₀ := by
      have h := (hdomT' v.val).subset (hσ.1 v.val)
      rwa [v.property] at h
    ⟨⟨σ v.val, hDs1c.2.1 y₀ hv⟩, hv⟩
  let R : Set (ι → Quotient hθ.setoid) :=
    {q | ∃ (σ : Fin T'.numVars → Fin d) (hσ : σ ∈ T'.solutionSet d),
      (fun v => Quotient.mk hθ.setoid (toAy σ hσ v)) = q}
  have hgood := IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete
    ⟨m, IdemAlg.wnuTerm m,
      IdemAlg.isTaylorTerm_of_isWNUTerm ((hspecI y₀).subtype (hsub_s y₀).2.2).1⟩
    (hBC y₀).1 (hBC y₀).2 hθ hθne hθPC
  have hRsub : (IdemAlg.pi fun _ : ι => hθ.quotAlg).IsSubalg R := by
    rintro n ⟨hn⟩ qs hqs
    subst n
    choose σs hσs hσq using hqs
    have hσ := (isSubalg_solutionSet_wnu hw_idem (hpoly_fn hw_idem hpolyI hsub_s)).op_mem
      (IdemAlg.wnuOp m) σs hσs
    refine ⟨_, hσ, funext fun v => ?_⟩
    change Quotient.mk hθ.setoid (toAy _ hσ v) =
      hθ.quotAlg.op (IdemAlg.wnuOp m) (fun j => qs j v)
    rw [show (fun j => qs j v) = fun j => Quotient.mk hθ.setoid (toAy (σs j) (hσs j) v) from
      funext fun j => (congrFun (hσq j) v).symm]
    exact (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) fun j => toAy (σs j) (hσs j) v).symm
  obtain ⟨hT'ne, hT'ext, _⟩ := MultiSortedCSP.acyclic_is1Consistent_spec d T' hwfT' h1cT' hlocT'
    (hacycT' hacycT)
  have hsubR (v : ι) (q : Quotient hθ.setoid) : ∃ r ∈ R, r v = q := by
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨σ, hσ, hσv⟩ := hT'ext v.val b.val.val
      ((hdomT' v.val).symm.subset (v.property.symm ▸ b.property))
    exact ⟨_, ⟨σ, hσ, rfl⟩, congrArg (Quotient.mk hθ.setoid) (Subtype.ext (Subtype.ext hσv))⟩
  have hhit : (fun _ : ι => Quotient.mk hθ.setoid a₀) ∈ R :=
    ((IdemAlg.subdirect_pc_primeLinear_decomp (fun _ : ι => hθ.quotAlg)
      (fun _ => Or.inl ⟨hgood.2.2.1, hgood.2.2.2.1, hgood.2.2.2.2.1, hgood.2.2.2.2.2⟩)
      hRsub hsubR).1 (fun _ => Quotient.mk hθ.setoid a₀)).mpr ⟨fun i j _ _ => by
        obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := strategy_solution_inter_pair hw_idem hwfI hccI hpolyI
          hspecI hstrat hsub_s hstep hwfT hacycT hconnT hcovT i.val j.val i.property j.property
        have hmk (u : ι) (hu : σ u.val ∈ C) :
            Quotient.mk hθ.setoid (toAy σ hσ u) = Quotient.mk hθ.setoid a₀ :=
          (Quotient.sound ((Set.ext_iff.mp hCeq (toAy σ hσ u)).mp hu)).symm
        exact ⟨_, ⟨σ, hσ, rfl⟩, hmk i hσ₁, hmk j hσ₂⟩,
        let ⟨σ, hσ⟩ := hT'ne
        ⟨_, ⟨σ, hσ, rfl⟩, fun _ hlin =>
          (IdemAlg.IsPrimeLinearWNU.not_isPolynomiallyComplete hlin hθPC).elim⟩⟩
  obtain ⟨σ, hσ, hσq⟩ := hhit
  obtain ⟨hσT, hσD⟩ := hpull σ hσ
  refine ⟨σ u₀, hblk σ hσT fun v => ?_⟩
  by_cases hv : φ v = y₀
  · rw [hv]
    simp only [U, Function.update_self]
    exact (Set.ext_iff.mp hCeq (toAy σ hσ ⟨v, hv⟩)).mpr (Quotient.exact (congrFun hσq ⟨v, hv⟩).symm)
  · simpa only [U, Function.update_of_ne hv] using hσD v

/-- Updating a `w`-subalgebra family `D` at `y₀` by a prioritized nonlinear reduction `C` yields
a `w`-subalgebra at every variable. -/
theorem isSubalg_update_of_nonlinearReductionStep {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w} {D : Fin I.numVars → Set (Fin d)}
    {hsub : IsSubalgFamily I w hw_idem hpoly D} {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpoly D hsub y₀ C) (x : Fin I.numVars) :
    (I.domWNUAlg d w hw_idem hpoly x).IsSubalg
      {a : I.domSet d x.val | a.val ∈ Function.update D y₀ C x} := by
  by_cases hx : x = y₀
  · subst hx
    have hCsub : (hsub x).2.2.subtypeAlg.IsSubalg
        {a : {a : I.domSet d x.val // a.val ∈ D x} | a.val.val ∈ C} := by
      rcases hstep.2.2 with ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, θ, hθ, _, _, a₀, hCeq⟩
      · exact h.1
      · exact h.choose_spec.choose_spec.1
      · have hcl : (hsub x).2.2.subtypeAlg.IsSubalg {b | (a₀, b) ∈ θ} := by
          rintro n ⟨hn⟩ u hu
          subst n
          have hcong := hθ.2 m (IdemAlg.wnuOp m) (fun i => (a₀, u i)) hu
          change (_, _) ∈ θ at hcong
          dsimp only [Function.comp_def] at hcong
          rwa [IdemAlg.op_idem] at hcong
        exact hCeq.symm ▸ hcl
    rintro n ⟨hn⟩ u hu
    subst n
    have huC : ∀ j, (u j).val ∈ C := fun j => by
      simpa only [Function.update_self, Set.mem_ofPred_eq] using hu j
    have hres := hCsub.op_mem (IdemAlg.wnuOp m) (fun j => ⟨u j, hstep.2.1.subset (huC j)⟩) huC
    exact show w (fun j => (u j).val) ∈ Function.update D x C x by
      rw [Function.update_self]; exact hres
  · simpa only [Function.update_of_ne hx] using (hsub x).2.2

public section

/-- For any prioritized nonlinear reduction step `C ⊂ D (Fin.last s) y₀` at the end of a nonlinear
1-consistent strategy, the arc-consistency closure
`D' := arcConsistentClosure d I (Function.update (D (Fin.last s)) y₀ C)` is a 1-consistent
`w`-subalgebra family (`IsOneConsistentFamily d I D' ∧ IsSubalgFamily I w hw_idem hpolyI D'`). -/
theorem exists_next_nonlinear_strategy_step {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C) :
    let D' := arcConsistentClosure d I (Function.update (D (Fin.last s)) y₀ C)
    IsOneConsistentFamily d I D' ∧ IsSubalgFamily I w hw_idem hpolyI D' := by
  let U := Function.update (D (Fin.last s)) y₀ C
  have hDs1c : IsOneConsistentFamily d I (D (Fin.last s)) := hstrat.2.1 (Fin.last s)
  have hlocI := isLocallyNonempty_of_isOneConsistentFamily hwfI hDs1c
  have hne : ∀ z, (arcConsistentClosure d I U z).Nonempty := fun z => by
    rcases hstep.2.2 with hBA | ⟨_, hCent⟩ | ⟨hBC, θ, hθ, hθne, hθPC, a₀, hCeq⟩
    · exact arcConsistentClosure_nonempty_of_binAbs hw_idem hwfI hpolyI hDs1c hsub_s
        y₀ hstep.1 hstep.2.1.subset hBA z
    · exact exists_next_step_nonempty_central hw_idem hwfI hccI hpolyI hspecI hstrat hsub_s
        hstep hCent z
    · exact exists_next_step_nonempty_pc hw_idem hwfI hccI hpolyI hspecI hstrat hsub_s
        hstep hBC hθ hθne hθPC a₀ hCeq z
  have hspecC := arcConsistentClosure_spec hwfI U
  exact ⟨hspecC.2.2.2.2.2 hlocI hne,
    fun x => ⟨hne x, (hspecC.1 x).trans Set.inter_subset_right,
      hspecC.2.2.2.2.1 hw_idem hpolyI (isSubalg_update_of_nonlinearReductionStep hstep) x⟩⟩

end

/-! ### Internal helpers: strategy extension and closure termination -/

/-- Extending a length-`s` nonlinear strategy by one prioritized reduction step
`C ⊂ D (Fin.last s) y₀` produces a length-`s + 1` strategy whose total domain cardinality
strictly decreases. -/
theorem isNonlinearStrategy_snoc_step {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    {hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s))}
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C) :
    let Dnew := arcConsistentClosure d I (Function.update (D (Fin.last s)) y₀ C)
    let D' : Fin (s + 1 + 1) → Fin I.numVars → Set (Fin d) := Fin.snoc D Dnew
    IsNonlinearStrategy hw_idem hpolyI (s + 1) D' ∧
    (∀ y, Dnew y ⊆ D (Fin.last s) y) ∧
    ∑ y : Fin I.numVars, (D' (Fin.last (s + 1)) y).ncard <
      ∑ y : Fin I.numVars, (D (Fin.last s) y).ncard := by
  classical
  obtain ⟨hD0, hD1c, hsubs, hsteps⟩ := hstrat
  obtain ⟨h1c', hsub'⟩ := exists_next_nonlinear_strategy_step hw_idem hwfI hccI hpolyI hspecI
    ⟨hD0, hD1c, hsubs, hsteps⟩ hsub_s hstep
  let Ds := D (Fin.last s)
  let Dnew := arcConsistentClosure d I (Function.update Ds y₀ C)
  let D' : Fin (s + 1 + 1) → Fin I.numVars → Set (Fin d) := Fin.snoc D Dnew
  have hstrat' : IsNonlinearStrategy hw_idem hpolyI (s + 1) D' :=
    ⟨by simpa only [D', ← Fin.castSucc_zero, Fin.snoc_castSucc] using hD0,
      fun i => Fin.lastCases (by simpa only [D', Fin.snoc_last] using h1c')
        (fun j => by simpa only [D', Fin.snoc_castSucc] using hD1c j) i,
      fun i => Fin.lastCases (by simpa only [D', Fin.snoc_last] using hsub')
        (fun j => by simpa only [D', Fin.snoc_castSucc] using hsubs j) i,
      fun i => Fin.lastCases
        ⟨y₀, C, by simpa only [D', Fin.snoc_castSucc] using hstep, by
          simp only [D', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]; rfl⟩
        (fun j => let ⟨y, E, hst, heq⟩ := hsteps j
          ⟨y, E, by simpa only [D', Fin.snoc_castSucc] using hst, by
            rw [show j.castSucc.succ = j.succ.castSucc from rfl]
            simpa only [D', Fin.snoc_castSucc] using heq⟩) i⟩
  have hle : ∀ y, Dnew y ⊆ Ds y := fun y => by
    have h1 := ((arcConsistentClosure_spec hwfI (Function.update Ds y₀ C)).1 y).trans
      Set.inter_subset_left
    by_cases hy : y = y₀
    · subst hy
      exact h1.trans (by simpa only [Function.update_self] using hstep.2.1.subset)
    · exact h1.trans (by simpa only [Function.update_of_ne hy] using Set.Subset.rfl)
  have hss : Dnew y₀ ⊂ Ds y₀ := Set.ssubset_of_subset_of_ssubset
    ((((arcConsistentClosure_spec hwfI _).1 y₀).trans Set.inter_subset_left).trans
      (by rw [Function.update_self])) hstep.2.1
  refine ⟨hstrat', hle, ?_⟩
  rw [Fin.snoc_last]
  exact Finset.sum_lt_sum (fun y _ => Set.ncard_le_ncard (hle y) (Set.toFinite _))
    ⟨y₀, Finset.mem_univ y₀, Set.ncard_lt_ncard hss (Set.toFinite _)⟩

/-- Pushing a nonempty proper subset `E` of `{a : I.domSet d y.val // a.val ∈ Ds y}` to `Fin d`
produces a nonempty strict subset `C ⊂ Ds y` whose preimage recovers `E`. -/
theorem exists_image_ssubset_of_ne_univ {d : ℕ} {I : MultiSortedCSP}
    {Ds : Fin I.numVars → Set (Fin d)} (y : Fin I.numVars)
    {E : Set {a : I.domSet d y.val // a.val ∈ Ds y}} (hEne : E.Nonempty) (hEnu : E ≠ Set.univ) :
    let C := (fun a : {a : I.domSet d y.val // a.val ∈ Ds y} => a.val.val) '' E
    C.Nonempty ∧ C ⊂ Ds y ∧ {a | a.val.val ∈ C} = E := by
  refine ⟨hEne.image _, Set.ssubset_iff_subset_ne.mpr
      ⟨by rintro _ ⟨a, _, rfl⟩; exact a.property, fun heq => hEnu <| Set.eq_univ_of_forall
        fun a => ?_⟩,
    Set.ext fun a => ⟨fun ⟨b, hb, hba⟩ => (Subtype.ext (Subtype.ext hba)) ▸ hb,
      fun ha => ⟨a, ha, rfl⟩⟩⟩
  have : a.val.val ∈ (fun b : {b : I.domSet d y.val // b.val ∈ Ds y} => b.val.val) '' E :=
    heq.symm ▸ a.property
  obtain ⟨b, hb, hba⟩ := this
  exact (Subtype.ext (Subtype.ext hba)) ▸ hb

public section

/-- Iteratively extending any nonlinear 1-consistent strategy via
`exists_next_nonlinear_strategy_step` terminates in a strategy whose final domain family is
everywhere binary-absorption-free, central-free, and free of proper polynomially complete
congruences. -/
theorem exists_nonlinear_closed_strategy {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hccI : I.IsCycleConsistent d)
    (hpolyI : I.HasPolymorphism d w)
    (hspecI : ∀ x : Fin I.numVars,
      (I.domWNUAlg d w hw_idem hpolyI x).IsSpecialWNUTerm (IdemAlg.wnuTerm m))
    {s₀ : ℕ} {D₀ : Fin (s₀ + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat₀ : IsNonlinearStrategy hw_idem hpolyI s₀ D₀) :
    ∃ (s : ℕ) (D : Fin (s + 1) → Fin I.numVars → Set (Fin d)),
      IsNonlinearStrategy hw_idem hpolyI s D ∧
      (∀ y, D (Fin.last s) y ⊆ D₀ (Fin.last s₀) y) ∧
      ∃ hsub : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)),
        ∀ y, let A := (hsub y).2.2.subtypeAlg
          A.IsBinAbsFree ∧ A.IsCentralFree ∧
          ∀ (θ : SetRel _ _) (hθ : A.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete := by
  classical
  let wt (F : Fin I.numVars → Set (Fin d)) : ℕ := ∑ y : Fin I.numVars, (F y).ncard
  let Goal (s : ℕ) (D : Fin (s + 1) → Fin I.numVars → Set (Fin d)) : Prop :=
    ∃ (s' : ℕ) (D' : Fin (s' + 1) → Fin I.numVars → Set (Fin d)),
      IsNonlinearStrategy hw_idem hpolyI s' D' ∧
      (∀ y, D' (Fin.last s') y ⊆ D (Fin.last s) y) ∧
      ∃ hsub : IsSubalgFamily I w hw_idem hpolyI (D' (Fin.last s')),
        ∀ y, let A := (hsub y).2.2.subtypeAlg
          A.IsBinAbsFree ∧ A.IsCentralFree ∧
          ∀ (θ : SetRel _ _) (hθ : A.IsCong θ),
            θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete
  suffices h : ∀ k s (D : Fin (s + 1) → Fin I.numVars → Set (Fin d)),
      wt (D (Fin.last s)) = k → IsNonlinearStrategy hw_idem hpolyI s D → Goal s D from
    h _ s₀ D₀ rfl hstrat₀
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro s D hwk hstrat
      have hsub_s := hstrat.2.2.choose (Fin.last s)
      have hstep_to_res {y₀ C}
          (hstep : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C) :
          Goal s D := by
        obtain ⟨hstrat', hle, hlt⟩ := isNonlinearStrategy_snoc_step hw_idem hwfI hccI hpolyI hspecI
          hstrat hstep
        obtain ⟨s', D'', hst'', hsub'', hfin⟩ := ih _ (hwk ▸ hlt) (s + 1) _ rfl hstrat'
        exact ⟨s', D'', hst'', fun y => (hsub'' y).trans (by
          simpa only [Fin.snoc_last] using hle y), hfin⟩
      have hfrom_sub {P : ∀ y, Set {a : I.domSet d y.val // a.val ∈ D (Fin.last s) y} → Prop}
          (hnot : ¬ ∀ y E, E.Nonempty → E ≠ Set.univ → ¬ P y E)
          (hmk : ∀ y E, P y E →
            let C := (fun a : {a : I.domSet d y.val // a.val ∈ D (Fin.last s) y} => a.val.val) '' E
            C.Nonempty → C ⊂ D (Fin.last s) y → {a | a.val.val ∈ C} = E →
            IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y C) :
          Goal s D := by
        push Not at hnot
        obtain ⟨y₀, E, hEne, hEnu, hP⟩ := hnot
        obtain ⟨h1, h2, h3⟩ := exists_image_ssubset_of_ne_univ (Ds := D (Fin.last s)) y₀ hEne hEnu
        exact hstep_to_res (hmk y₀ E hP h1 h2 h3)
      by_cases hBAF : ∀ y, (hsub_s y).2.2.subtypeAlg.IsBinAbsFree
      · by_cases hCF : ∀ y, (hsub_s y).2.2.subtypeAlg.IsCentralFree
        · by_cases hPC : ∀ y (θ : SetRel _ _) (hθ : (hsub_s y).2.2.subtypeAlg.IsCong θ),
              θ ≠ Set.univ → ¬ hθ.quotAlg.IsPolynomiallyComplete
          · exact ⟨s, D, hstrat, fun _ => Set.Subset.rfl, hsub_s,
              fun y => ⟨hBAF y, hCF y, hPC y⟩⟩
          · push Not at hPC
            obtain ⟨y₀, θ, hθ, hθne, hθPC⟩ := hPC
            obtain ⟨a₀, b₀, hab⟩ : ∃ a b, (a, b) ∉ θ := by
              by_contra h
              push Not at h
              exact hθne (Set.eq_univ_of_forall fun p => h p.1 p.2)
            obtain ⟨h1, h2, h3⟩ := exists_image_ssubset_of_ne_univ (Ds := D (Fin.last s)) y₀
              (E := {b | (a₀, b) ∈ θ}) ⟨a₀, hθ.1.refl a₀⟩
              fun hU => hab (show b₀ ∈ {b | (a₀, b) ∈ θ} from Set.eq_univ_iff_forall.mp hU b₀)
            exact hstep_to_res ⟨h1, h2, Or.inr (Or.inr ⟨fun z => ⟨hBAF z, hCF z⟩,
              θ, hθ, hθne, hθPC, a₀, h3⟩)⟩
        · exact hfrom_sub hCF fun _ _ hP h1 h2 h3 => ⟨h1, h2, Or.inr (Or.inl ⟨hBAF, h3.symm ▸ hP⟩)⟩
      · exact hfrom_sub hBAF fun _ _ hP h1 h2 h3 => ⟨h1, h2, Or.inl (h3.symm ▸ hP)⟩

end

/-! ### Non-vacuity and boundary witnesses -/

/-- Boundary witness: on the empty-variable CSP `⟨0, [], []⟩`, the trivial family `Fin.elim0`
satisfies `IsOneConsistentFamily` and forms a length-0 `IsNonlinearStrategy`. -/
private example :
    let I : MultiSortedCSP := ⟨0, [], []⟩
    let w : (Fin 2 → Fin 2) → Fin 2 := fun x => min (x 0) (x 1)
    let hw_idem : ∀ a : Fin 2, w (fun _ => a) = a := fun a => min_self a
    let hpoly : I.HasPolymorphism 2 w :=
      ⟨fun _ hx => False.elim (Nat.not_lt_zero _ hx), fun _ hc => False.elim (List.not_mem_nil hc)⟩
    IsOneConsistentFamily 2 I Fin.elim0 ∧
      IsNonlinearStrategy hw_idem hpoly 0 (fun _ => Fin.elim0) := by
  intro I w hw_idem hpoly
  have h1c : IsOneConsistentFamily 2 I Fin.elim0 :=
    ⟨fun x => x.elim0, fun x => x.elim0,
      ⟨fun _ hc => False.elim (List.not_mem_nil hc),
       fun _ hc => False.elim (List.not_mem_nil hc)⟩, rfl⟩
  exact ⟨h1c, funext fun x => x.elim0, fun _ => h1c,
    ⟨fun _ x => x.elim0, fun i => i.elim0⟩⟩

/-- Non-vacuity witness: a 1-variable 2-element semilattice CSP `(Fin 2, min)` admits a length-0
`IsNonlinearStrategy` and a proper binary-absorbing `IsNonlinearReductionStep` `{0} ⊂ {0, 1}`. -/
private example :
    let I : MultiSortedCSP := ⟨1, [[0, 1]], []⟩
    let w : (Fin 2 → Fin 2) → Fin 2 := fun x => min (x 0) (x 1)
    let hw_idem : ∀ a : Fin 2, w (fun _ => a) = a := fun a => min_self a
    let hpoly : I.HasPolymorphism 2 w :=
      ⟨fun x hx a _ => by
          rw [Nat.lt_one_iff.mp hx]
          have := (min (a 0) (a 1)).isLt
          change (min (a 0) (a 1)).val ∈ [0, 1]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega,
       fun _ hc => False.elim (List.not_mem_nil hc)⟩
    let D₀ : Fin 1 → Set (Fin 2) := fun y => I.domSet 2 y.val
    let hsub : IsSubalgFamily I w hw_idem hpoly D₀ := fun y =>
      ⟨⟨0, by
          change (0 : ℕ) ∈ I.domains.getD y.val []
          rw [Nat.lt_one_iff.mp y.isLt]
          exact List.mem_cons_self⟩,
       Set.Subset.rfl, fun _ f u _ => ((I.domWNUAlg 2 w hw_idem hpoly y).op f u).property⟩
    IsNonlinearStrategy hw_idem hpoly 0 (fun _ => D₀) ∧
      IsNonlinearReductionStep hw_idem hpoly D₀ hsub 0 {0} := by
  intro I w hw_idem hpoly D₀ hsub
  have hwfI : I.WellFormed 2 :=
    ⟨rfl, fun dom hdom a ha => by
        rw [List.mem_singleton.mp hdom] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        omega,
      fun _ hc => False.elim (List.not_mem_nil hc)⟩
  obtain ⟨hwfR, hdomR⟩ := restrictAllDoms_spec hwfI D₀
  have hlocR : (restrictAllDoms 2 I D₀).isLocallyNonempty = true :=
    (MultiSortedCSP.isLocallyNonempty_iff hwfR).mpr
      ⟨fun y => by rw [hdomR y, Set.inter_self]; exact (hsub y).1,
       fun _ hc => False.elim (List.not_mem_nil hc)⟩
  have h1c : IsOneConsistentFamily 2 I D₀ :=
    ⟨fun x => (hsub x).1, fun _ => Set.Subset.rfl,
      ⟨fun _ hc => False.elim (List.not_mem_nil hc),
       fun _ hc => False.elim (List.not_mem_nil hc)⟩, hlocR⟩
  have h1mem : (1 : Fin 2) ∈ D₀ 0 := List.mem_cons_of_mem 0 List.mem_cons_self
  refine ⟨⟨rfl, fun _ => h1c, ⟨fun _ => hsub, fun i => i.elim0⟩⟩,
    ⟨0, rfl⟩, Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr List.mem_cons_self,
      fun heq => absurd (show (1 : Fin 2) ∈ ({0} : Set (Fin 2)) from heq.symm ▸ h1mem)
        (by decide)⟩, Or.inl ⟨IdemAlg.wnuTerm 2, ?_, IdemAlg.isSubalg_univ _,
      Set.subset_univ _, fun u j _ hu => ?_⟩⟩
  · rintro n ⟨hn⟩ u hu
    subst n
    change min (u 0).val.val (u 1).val.val = 0
    rw [show (u 0).val.val = 0 from hu 0, show (u 1).val.val = 0 from hu 1]
    rfl
  · change min (u 0).val.val (u 1).val.val = 0
    match j with
    | 0 => exact (congrArg (min _) (hu 1 (by decide))).trans (min_eq_right (Fin.zero_le _))
    | 1 =>
      exact (congrArg (fun a => min a _) (hu 0 (by decide))).trans (min_eq_left (Fin.zero_le _))

end Cslib.Complexity.FinCSP
