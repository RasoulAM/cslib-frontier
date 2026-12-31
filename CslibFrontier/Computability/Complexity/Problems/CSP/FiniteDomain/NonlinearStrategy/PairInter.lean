/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy.ArcClosure

import CslibFrontier.Logics.Polymorphism.FourTypes
import CslibFrontier.Logics.Polymorphism.PCLinear

/-!
# Pairwise Intersection Steps for Nonlinear 1-Consistent Strategies

This submodule contains the inductive step machinery for pairwise compatibility of a nonlinear
1-consistent strategy with a next prioritized nonlinear reduction on a connected acyclic covering
(used by `Cslib.Complexity.FinCSP.strategy_solution_inter_pair` in
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy`):

1. **Strategy monotonicity and centrality preservation** (`isNonlinearStrategy_antitone`,
   `arcConsistentClosure_preserves_isCentralSubalg`): domain families along a nonlinear strategy are
   antitone, and `arcConsistentClosure` preserves centrality of sub-families `F ⊆ D` relative to a
   1-consistent `w`-subalgebra family `D`.
2. **Binary-absorbing / central strategy step** (`strategy_step_abs_or_central`): advancing a pair
   witness `(σ v₁ ∈ C ∧ σ v₂ ∈ C)` across a single binary-absorbing or central arc-consistency
   closure step.
3. **Polynomially complete strategy step** (`pc_blocking_endpoint_step`, `strategy_step_pc`):
   tracking onto-or-constant PC blocking pins across subsequent endpoint restrictions and imposing
   all pins jointly to advance a pair witness across a proper PC congruence reduction step.

## Main results

* `Cslib.Complexity.FinCSP.isNonlinearStrategy_antitone`
* `Cslib.Complexity.FinCSP.strategy_step_abs_or_central`
* `Cslib.Complexity.FinCSP.strategy_step_pc`

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

/-- Along any nonlinear 1-consistent strategy `D`, the variable domains are antitone:
`i ≤ j → D j x ⊆ D i x`. -/
public theorem isNonlinearStrategy_antitone {d m s : ℕ} [NeZero m] {I : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} {hw_idem : ∀ a : Fin d, w (fun _ => a) = a}
    {hpoly : I.HasPolymorphism d w}
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpoly s D) :
    ∀ {i j : Fin (s + 1)}, i ≤ j → ∀ x : Fin I.numVars, D j x ⊆ D i x := by
  obtain ⟨_, _, _, hsteps⟩ := hstrat
  have hsucc : ∀ (k : Fin s) (x : Fin I.numVars), D k.succ x ⊆ D k.castSucc x := fun k x => by
    obtain ⟨y, C, hst, heq⟩ := hsteps k
    rw [heq]
    have h1 := arcRound_iter_subset (Function.update (D k.castSucc) y C) (I.numVars * d + 1) x
    by_cases hx : x = y
    · subst hx
      exact h1.trans (by simpa only [Function.update_self] using hst.2.1.subset)
    · exact h1.trans (by simpa only [Function.update_of_ne hx] using Set.Subset.rfl)
  intro i j hij x
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction k generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this
    exact Set.Subset.rfl
  | succ k ih =>
    have hjpos : 0 < j.val := by omega
    let j' : Fin s := ⟨j.val - 1, by omega⟩
    have hj_eq : j'.succ = j := Fin.ext (by dsimp only [j', Fin.val_succ]; omega)
    have hle : i ≤ j'.castSucc :=
      Fin.le_iff_val_le_val.mpr (by dsimp only [j', Fin.val_castSucc]; omega)
    exact (hj_eq ▸ hsucc j' x).trans (ih hle (by dsimp only [j', Fin.val_castSucc]; omega))

/-- `arcConsistentClosure` preserves centrality of variable subdomains `F ⊆ D` relative to a
1-consistent `w`-subalgebra family `D`. -/
theorem arcConsistentClosure_preserves_isCentralSubalg {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwf : I.WellFormed d) (hpoly : I.HasPolymorphism d w)
    {F D : Fin I.numVars → Set (Fin d)}
    (hD : IsOneConsistentFamily d I D) (hsub : IsSubalgFamily I w hw_idem hpoly D)
    (hFD_sub : ∀ x : Fin I.numVars, F x ⊆ D x)
    (hFD : ∀ x : Fin I.numVars,
      (hsub x).2.2.subtypeAlg.IsCentralSubalg
        {a : {a : I.domSet d x.val // a.val ∈ D x} | a.val.val ∈ F x})
    (x : Fin I.numVars) :
    (hsub x).2.2.subtypeAlg.IsCentralSubalg
      {a : {a : I.domSet d x.val // a.val ∈ D x} | a.val.val ∈ arcConsistentClosure d I F x} := by
  classical
  have hDfix : arcRound d I D = D :=
    (arcRound_eq_self_iff_isOneConsistent hwf
      (isLocallyNonempty_of_isOneConsistentFamily hwf hD) hD.1 hD.2.1).mpr hD
  have h_round : ∀ {G : Fin I.numVars → Set (Fin d)}, (∀ y, G y ⊆ D y) →
      (∀ y, (hsub y).2.2.subtypeAlg.IsCentralSubalg
        {a : {a : I.domSet d y.val // a.val ∈ D y} | a.val.val ∈ G y}) →
      ∀ y, (hsub y).2.2.subtypeAlg.IsCentralSubalg
        {a : {a : I.domSet d y.val // a.val ∈ D y} | a.val.val ∈ arcRound d I G y} := by
    intro G hGD hG y
    let sup (c : MultiConstraint) (i : Fin c.scope.length)
        (a : {a : I.domSet d y.val // a.val ∈ D y}) : Prop :=
      ∃ t ∈ c.relSet d, t i = a.val.val ∧
        (∀ j, t j ∈ I.domSet d c.scope[j.val] ∧
          ∃ hj : c.scope[j.val] < I.numVars, t j ∈ G ⟨c.scope[j.val], hj⟩) ∧
        ∀ j₁ j₂, c.scope[j₁.val] = c.scope[j₂.val] → t j₁ = t j₂
    have h_ci (c : MultiConstraint) (hc : c ∈ I.constraints) (i : Fin c.scope.length)
        (hi : c.scope[i.val] = y.val) :
        (hsub y).2.2.subtypeAlg.IsCentralSubalg {a | sup c i a} := by
      have hsc (j : Fin c.scope.length) : c.scope[j.val] < I.numVars :=
        (hwf.2.2 c hc).1 _ (List.getElem_mem j.isLt)
      let T : Set (Fin c.scope.length → Fin d) :=
        {t | t ∈ c.relSet d ∧ (∀ j, t j ∈ I.domSet d c.scope[j.val] ∧ t j ∈ D ⟨_, hsc j⟩) ∧
          ∀ j₁ j₂, c.scope[j₁.val] = c.scope[j₂.val] → t j₁ = t j₂}
      have hT : ((IdemAlg.wnuAlg m w hw_idem).pow c.scope.length).IsSubalg T
        | _, ⟨rfl⟩, u, hu => ⟨hpoly.2 c hc u fun k => (hu k).1,
          fun j => ⟨hpoly.1 _ (hsc j) _ fun k => ((hu k).2.1 j).1,
            (hsub ⟨_, hsc j⟩).2.2.op_mem (IdemAlg.wnuOp m)
              (fun k => ⟨u k j, ((hu k).2.1 j).1⟩) fun k => ((hu k).2.1 j).2⟩,
          fun j₁ j₂ hj => congrArg w (funext fun k => (hu k).2.2 j₁ j₂ hj)⟩
      let S_c : Set T := ⋂ j ∈ (Finset.univ : Finset (Fin c.scope.length)),
        {t : T | t.val j ∈ G ⟨c.scope[j.val], hsc j⟩}
      have hSc : hT.subtypeAlg.IsCentralSubalg S_c :=
        IdemAlg.central_biInter (A := hT.subtypeAlg) Finset.univ fun j _ =>
          (hG ⟨_, hsc j⟩).preimage (B := (hsub ⟨_, hsc j⟩).2.2.subtypeAlg)
            (fun t : T => ⟨⟨t.val j, (t.property.2.1 j).1⟩, (t.property.2.1 j).2⟩)
            fun {n} f _ => match n, f with | _, ⟨rfl⟩ => rfl
      let R : SetRel T {a : I.domSet d y.val // a.val ∈ D y} := {p | p.1.val i = p.2.val.val}
      have hR : (hT.subtypeAlg.prod (hsub y).2.2.subtypeAlg).IsSubalg R
        | _, ⟨rfl⟩, _, hu => congrArg w (funext hu)
      have hR2 (a : {a : I.domSet d y.val // a.val ∈ D y}) : ∃ t : T, (t, a) ∈ R :=
        let ⟨t, ht, hti, htd, hteq⟩ := ((congrFun hDfix y).symm.subset a.property).2 c hc i hi
        ⟨⟨t, ht, fun j => ⟨(htd j).1, (htd j).2.2⟩, hteq⟩, hti⟩
      have hEq : {a | ∃ t ∈ S_c, (t, a) ∈ R} = {a | sup c i a} := Set.ext fun _ =>
        ⟨fun ⟨t, htS, hti⟩ => ⟨t.val, t.property.1, hti, fun j =>
            ⟨(t.property.2.1 j).1, hsc j, Set.mem_iInter₂.mp htS j (Finset.mem_univ j)⟩,
          t.property.2.2⟩,
        fun ⟨t, ht, hti, htd, hteq⟩ => ⟨⟨t, ht, fun j => ⟨(htd j).1, hGD _ (htd j).2.2⟩, hteq⟩,
          Set.mem_iInter₂.mpr fun j _ => (htd j).2.2, hti⟩⟩
      exact hEq ▸ IdemAlg.central_image hR hR2 hSc
    have h_all := IdemAlg.central_biInter (A := (hsub y).2.2.subtypeAlg) I.constraints.toFinset
      fun c hc => IdemAlg.central_biInter
        (Finset.univ.filter fun i : Fin c.scope.length => c.scope[i.val] = y.val)
        fun i hi => h_ci c (List.mem_toFinset.mp hc) i (Finset.mem_filter.mp hi).2
    have h_eq : {a : {a : I.domSet d y.val // a.val ∈ D y} | a.val.val ∈ arcRound d I G y} =
        {a | a.val.val ∈ G y} ∩ ⋂ c ∈ I.constraints.toFinset,
          ⋂ i ∈ Finset.univ.filter (fun i : Fin c.scope.length => c.scope[i.val] = y.val),
            {a | sup c i a} := Set.ext fun a => by
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, Set.mem_ofPred_eq, arcRound, sup, a.val.property, and_true]
    exact h_eq ▸ IdemAlg.central_inter (hG y) h_all
  have hiter : ∀ n, (∀ y, (arcRound d I)^[n] F y ⊆ D y) ∧
      ∀ y, (hsub y).2.2.subtypeAlg.IsCentralSubalg
        {a : {a : I.domSet d y.val // a.val ∈ D y} | a.val.val ∈ (arcRound d I)^[n] F y} :=
    Nat.rec ⟨hFD_sub, hFD⟩ fun n ih => by
      rw [Function.iterate_succ_apply']
      exact ⟨fun y => (arcRound_subset _ y).trans (Set.inter_subset_left.trans (ih.1 y)),
        h_round ih.1 ih.2⟩
  exact (hiter _).2 x

/-- Pulling back a binary-absorbing single-variable `arcConsistentClosure` step
`Dj' = arcConsistentClosure d I (Function.update Dj y_j C_j)` along finitely many `w`-homomorphisms
`ev i : X → Dj (ψ i)` yields a binary-absorbing subalgebra of `X`. -/
theorem isBinAbsorbing_preimage_arcClosure {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hpolyI : I.HasPolymorphism d w)
    {Dj : Fin I.numVars → Set (Fin d)}
    (hDj1c : IsOneConsistentFamily d I Dj)
    (hsub_j : IsSubalgFamily I w hw_idem hpolyI Dj)
    {y_j : Fin I.numVars} {C_j : Set (Fin d)}
    (hC_jsub : C_j ⊆ Dj y_j)
    (hC_j : (hsub_j y_j).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ C_j})
    {ι γ : Type*} {X : IdemAlg (IdemAlg.wnuSig m) γ}
    (ψ : ι → Fin I.numVars) (ev : ι → γ → Fin d)
    (hev_mem : ∀ i x, ev i x ∈ Dj (ψ i))
    (hev_hom : ∀ i (u : Fin m → γ), ev i (X.op (IdemAlg.wnuOp m) u) = w (fun k => ev i (u k))) :
    X.IsBinAbsorbing
      {x : γ | ∀ i, ev i x ∈ arcConsistentClosure d I (Function.update Dj y_j C_j) (ψ i)} := by
  let Dj' := arcConsistentClosure d I (Function.update Dj y_j C_j)
  obtain ⟨t, ht⟩ := hC_j
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · rw [show {x : γ | ∀ i, ev i x ∈ Dj' (ψ i)} = Set.univ from
      Set.eq_univ_of_forall fun _ i => hEmpty.elim i]
    exact ⟨.var 0, IdemAlg.isSubalg_univ X, IdemAlg.isSubalg_univ X, Set.Subset.rfl,
      fun _ _ _ _ => trivial⟩
  have hDj'_abs := arcConsistentClosure_preserves_isAbsorbingInBy hw_idem hwfI hpolyI t hDj1c
    fun x => by
      by_cases hx : x = y_j
      · subst hx
        have hup (a : I.domSet d x.val) :
            a.val ∈ Function.update Dj x C_j x ↔ a.val ∈ C_j := by
          simp only [Function.update_self]
        refine ⟨fun n f u hu => ?_, (hsub_j x).2.2, fun a ha => hC_jsub ((hup a).mp ha),
          fun u j huD huF => ?_⟩
        · rcases f with ⟨hn⟩
          subst n
          have hu' : ∀ k, (u k).val ∈ C_j := fun k => (hup (u k)).mp (hu k)
          exact (hup _).mpr
            (ht.1.op_mem (IdemAlg.wnuOp m) (fun k => ⟨u k, hC_jsub (hu' k)⟩) hu')
        · let u' : Fin 2 → {a : I.domSet d x.val // a.val ∈ Dj x} := fun k => ⟨u k, huD k⟩
          exact (hup _).mpr (congrArg Subtype.val ((hsub_j x).2.2.subtypeAlg_eval_val t u') ▸
            ht.2.2.2 u' j (fun _ => trivial) fun k hk => (hup (u k)).mp (huF k hk))
      · simp only [Function.update_of_ne hx]
        exact ⟨(hsub_j x).2.2, (hsub_j x).2.2, Set.Subset.rfl,
          fun u _ hu _ => (hsub_j x).2.2.eval_mem t hu⟩
  refine ⟨t, ?_⟩
  rw [show {x : γ | ∀ i, ev i x ∈ Dj' (ψ i)} = ⋂ i : ι, {x : γ | ev i x ∈ Dj' (ψ i)} from
    Set.ext fun _ => by simp only [Set.mem_iInter, Set.mem_ofPred_eq]]
  refine IdemAlg.isAbsorbingInBy_iInter (fun i => ?_) hNe
  let ev₀ : γ → I.domSet d (ψ i).val := fun x => ⟨ev i x, hDj1c.2.1 (ψ i) (hev_mem i x)⟩
  have hev₀ : ∀ {n} (g : (IdemAlg.wnuSig m).toLanguage.Functions n) (u : Fin n → γ),
      ev₀ (X.op g u) = (I.domWNUAlg d w hw_idem hpolyI (ψ i)).op g (ev₀ ∘ u)
    | _, ⟨rfl⟩, u => Subtype.ext (hev_hom i u)
  exact ⟨(hDj'_abs (ψ i)).1.preimage ev₀ hev₀, IdemAlg.isSubalg_univ X, Set.subset_univ _,
    fun u j _ hu => show (ev₀ (X.eval t u)).val ∈ Dj' (ψ i) from
      (congrArg Subtype.val (IdemAlg.map_eval ev₀ hev₀ t u)).symm ▸
        (hDj'_abs (ψ i)).2.2.2 (ev₀ ∘ u) j (fun k => hev_mem i (u k)) hu⟩

/-- Pulling back a central single-variable `arcConsistentClosure` step
`Dj' = arcConsistentClosure d I (Function.update Dj y_j C_j)` along finitely many `w`-homomorphisms
`ev i : X → Dj (ψ i)` yields a central subuniverse of `X`. -/
theorem isCentralSubalg_preimage_arcClosure {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (hpolyI : I.HasPolymorphism d w)
    {Dj : Fin I.numVars → Set (Fin d)}
    (hDj1c : IsOneConsistentFamily d I Dj)
    (hsub_j : IsSubalgFamily I w hw_idem hpolyI Dj)
    {y_j : Fin I.numVars} {C_j : Set (Fin d)}
    (hC_jsub : C_j ⊆ Dj y_j)
    (hC_j : (hsub_j y_j).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ C_j})
    {ι γ : Type*} [Finite ι] {X : IdemAlg (IdemAlg.wnuSig m) γ}
    (ψ : ι → Fin I.numVars) (ev : ι → γ → Fin d)
    (hev_mem : ∀ i x, ev i x ∈ Dj (ψ i))
    (hev_hom : ∀ i (u : Fin m → γ), ev i (X.op (IdemAlg.wnuOp m) u) = w (fun k => ev i (u k))) :
    X.IsCentralSubalg
      {x : γ | ∀ i, ev i x ∈ arcConsistentClosure d I (Function.update Dj y_j C_j) (ψ i)} := by
  classical
  have := Fintype.ofFinite ι
  let Dj' := arcConsistentClosure d I (Function.update Dj y_j C_j)
  let evSub (i : ι) (x : γ) : {a : I.domSet d (ψ i).val // a.val ∈ Dj (ψ i)} :=
    ⟨⟨ev i x, hDj1c.2.1 (ψ i) (hev_mem i x)⟩, hev_mem i x⟩
  have hevSub_hom (i : ι) : ∀ {n} (g : (IdemAlg.wnuSig m).toLanguage.Functions n) (u : Fin n → γ),
      evSub i (X.op g u) = (hsub_j (ψ i)).2.2.subtypeAlg.op g (evSub i ∘ u)
    | _, ⟨rfl⟩, u => Subtype.ext (Subtype.ext (hev_hom i u))
  have hDj'_c := arcConsistentClosure_preserves_isCentralSubalg
    (F := Function.update Dj y_j C_j) hw_idem hwfI hpolyI hDj1c hsub_j
    (fun x => by
      by_cases hx : x = y_j
      · subst hx
        simpa only [Function.update_self] using hC_jsub
      · rw [Function.update_of_ne hx])
    (fun x => by
      by_cases hx : x = y_j
      · subst hx
        rw [show {a : {a : I.domSet d x.val // a.val ∈ Dj x} |
            a.val.val ∈ Function.update Dj x C_j x} = {a | a.val.val ∈ C_j} from
          Set.ext fun _ => by simp only [Set.mem_ofPred_eq, Function.update_self]]
        exact hC_j
      · rw [show {a : {a : I.domSet d x.val // a.val ∈ Dj x} |
            a.val.val ∈ Function.update Dj y_j C_j x} = Set.univ from
          Set.eq_univ_of_forall fun a => by
            simpa only [Set.mem_ofPred_eq, Function.update_of_ne hx] using a.property]
        exact IdemAlg.central_univ _)
  rw [show {x : γ | ∀ i, ev i x ∈ Dj' (ψ i)} =
      ⋂ i ∈ (Finset.univ : Finset ι), {x : γ | ev i x ∈ Dj' (ψ i)} from
    Set.ext fun _ => by simp only [Set.mem_iInter, Finset.mem_univ, forall_const,
      Set.mem_ofPred_eq]]
  exact IdemAlg.central_biInter (A := X) Finset.univ fun i _ =>
    (hDj'_c (ψ i)).preimage (B := (hsub_j (ψ i)).2.2.subtypeAlg) (evSub i) (hevSub_hom i)

/-- On a well-formed acyclic covering `(T, φ)` of a 1-consistent instance `I` restricted to a
1-consistent `w`-subalgebra family `Ds`, any nonempty binary-absorbing subalgebra `C ⊆ Ds y₀` is
hit simultaneously at any pair `v₁, v₂` lying over `y₀`. -/
theorem exists_solution_pair_of_isBinAbsorbing {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    {Ds : Fin I.numVars → Set (Fin d)}
    (hDs1c : IsOneConsistentFamily d I Ds)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI Ds)
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hCne : C.Nonempty) (hCsub : C ⊆ Ds y₀)
    (hC : (hsub_s y₀).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ C})
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic) (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hv₁ : φ v₁ = y₀) (hv₂ : φ v₂ = y₀) :
    ∃ σ ∈ (restrictAllDoms d T (Ds ∘ φ)).solutionSet d, σ v₁ ∈ C ∧ σ v₂ ∈ C := by
  let Ts := restrictAllDoms d T (Ds ∘ φ)
  obtain ⟨t, ht⟩ := hC
  obtain ⟨hwfTs, hdomTs, _, h1cTs, hlocTs, hacycTs, hpullTs, hpolyTs⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDs1c
  have hcovTs (u : Fin T.numVars) (hu : φ u = y₀) {a : Fin d} (ha : a ∈ Ds y₀) :
      ∃ σ ∈ Ts.solutionSet d, σ u = a :=
    (MultiSortedCSP.acyclic_is1Consistent_spec d Ts hwfTs h1cTs hlocTs (hacycTs hacyc)).2.1 u _
      ((hdomTs u).symm.subset (hu.symm ▸ ha))
  obtain ⟨c₀, hc₀⟩ := hCne
  obtain ⟨σ₁, hσ₁, hσ₁v⟩ := hcovTs v₁ hv₁ (hCsub hc₀)
  obtain ⟨σ₂, hσ₂, hσ₂v⟩ := hcovTs v₂ hv₂ (hCsub hc₀)
  have hτ := (isSubalg_solutionSet_wnu hw_idem (hpolyTs hw_idem hpolyI hsub_s)).eval_mem t
    (x := ![σ₁, σ₂]) (fun | 0 => hσ₁ | 1 => hσ₂)
  have hev (u : Fin T.numVars) (hu : φ u = y₀) (j : Fin 2)
      (ho : ∀ i : Fin 2, i ≠ j → (![σ₁, σ₂] i) u ∈ C) :
      ((IdemAlg.wnuAlg m w hw_idem).pow T.numVars).eval t ![σ₁, σ₂] u ∈ C := by
    let xs : Fin 2 → {a : I.domSet d y₀.val // a.val ∈ Ds y₀} := fun i =>
      have hm := (hpullTs (![σ₁, σ₂] i) (by fin_cases i <;> assumption)).2 u
      ⟨⟨(![σ₁, σ₂] i) u, hDs1c.2.1 y₀ (hu ▸ hm)⟩, hu ▸ hm⟩
    have hval := IdemAlg.map_eval (A := (hsub_s y₀).2.2.subtypeAlg)
      (B := IdemAlg.wnuAlg m w hw_idem) (fun a => a.val.val)
      (fun {n} f _ => match n, f with | _, ⟨rfl⟩ => rfl) t xs
    rw [IdemAlg.eval_pi]
    exact hval ▸ ht.2.2.2 xs j (fun _ => trivial) ho
  exact ⟨_, hτ,
    hev v₁ hv₁ 1 (fun | 0, _ => show σ₁ v₁ ∈ C from hσ₁v.symm ▸ hc₀ | 1, h => (h rfl).elim),
    hev v₂ hv₂ 0 (fun | 0, h => (h rfl).elim | 1, _ => show σ₂ v₂ ∈ C from hσ₂v.symm ▸ hc₀)⟩

/-- Advancing a pair witness `(σ v₁ ∈ C ∧ σ v₂ ∈ C)` across a single binary-absorbing or central
arc-consistency closure step `Dj' = arcConsistentClosure d I (Function.update Dj y_j C_j)` above a
1-consistent terminal family `Ds ⊆ Dj'`. -/
public theorem strategy_step_abs_or_central {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    {Dj Ds : Fin I.numVars → Set (Fin d)}
    (hDj1c : IsOneConsistentFamily d I Dj)
    (hsub_j : IsSubalgFamily I w hw_idem hpolyI Dj)
    {y_j : Fin I.numVars} {C_j : Set (Fin d)}
    (hC_jsub : C_j ⊆ Dj y_j)
    (hC_j : (hsub_j y_j).2.2.subtypeAlg.IsBinAbsorbing {a | a.val.val ∈ C_j} ∨
      (hsub_j y_j).2.2.subtypeAlg.IsCentralSubalg {a | a.val.val ∈ C_j})
    (hDs1c : IsOneConsistentFamily d I Ds)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI Ds)
    (hDs_sub : ∀ x : Fin I.numVars,
      Ds x ⊆ arcConsistentClosure d I (Function.update Dj y_j C_j) x)
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (ht_y₀ : (hsub_s y₀).2.2.subtypeAlg.HasTaylorTerm)
    (hstep_s : IsNonlinearReductionStep hw_idem hpolyI Ds hsub_s y₀ C)
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic) (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hv₁ : φ v₁ = y₀) (hv₂ : φ v₂ = y₀)
    (hprev : ∃ σ ∈ (restrictAllDoms d T (Dj ∘ φ)).solutionSet d,
      σ v₁ ∈ C ∧ σ v₂ ∈ C) :
    ∃ σ ∈ (restrictAllDoms d T
        (arcConsistentClosure d I (Function.update Dj y_j C_j) ∘ φ)).solutionSet d,
      σ v₁ ∈ C ∧ σ v₂ ∈ C := by
  let Dj' := arcConsistentClosure d I (Function.update Dj y_j C_j)
  have hDj'_sub (x : Fin I.numVars) : Dj' x ⊆ Dj x := (arcRound_iter_subset _ _ x).trans <| by
    by_cases hx : x = y_j
    · subst hx
      simpa only [Function.update_self] using hC_jsub
    · rw [Function.update_of_ne hx]
  obtain ⟨_, hdomDj, _, _, _, _, hpullDj, hpolyDj⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDj1c
  obtain ⟨hwfTs, hdomTs, _, h1cTs, hlocTs, hacycTs, hpullTs, _⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDs1c
  rcases hstep_s.2.2 with hBA | ⟨_, hCent⟩ | ⟨hBC, θ, hθ, hθne, hθPC, a₀, hCeq⟩
  · obtain ⟨σ, hσ, hσ1, hσ2⟩ := exists_solution_pair_of_isBinAbsorbing hw_idem hwfI h1cI hpolyI
      hDs1c hsub_s hstep_s.1 hstep_s.2.1.subset hBA hwfT hacyc hcov v₁ v₂ hv₁ hv₂
    exact ⟨σ, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullTs σ hσ).1, fun v => hDs_sub _ ((hpullTs σ hσ).2 v)⟩, hσ1, hσ2⟩
  all_goals
    let X_set : Set (Fin T.numVars → Fin d) :=
      {σ | σ ∈ (restrictAllDoms d T (Dj ∘ φ)).solutionSet d ∧ σ v₁ ∈ Ds y₀ ∧ σ v₂ ∈ Ds y₀}
    have hX : ((IdemAlg.wnuAlg m w hw_idem).pow T.numVars).IsSubalg X_set
      | _, ⟨rfl⟩, us, hu =>
        ⟨(isSubalg_solutionSet_wnu hw_idem (hpolyDj hw_idem hpolyI hsub_j)).op_mem
            (IdemAlg.wnuOp m) us fun k => (hu k).1,
          (hsub_s y₀).2.2.op_mem (IdemAlg.wnuOp m)
            (fun k => ⟨us k v₁, hDs1c.2.1 y₀ (hu k).2.1⟩) fun k => (hu k).2.1,
          (hsub_s y₀).2.2.op_mem (IdemAlg.wnuOp m)
            (fun k => ⟨us k v₂, hDs1c.2.1 y₀ (hu k).2.2⟩) fun k => (hu k).2.2⟩
    let S : Set X_set := {x | ∀ v : Fin T.numVars, x.val v ∈ Dj' (φ v)}
    have hS : hX.subtypeAlg.IsBinAbsorbing S ∨ hX.subtypeAlg.IsCentralSubalg S :=
      hC_j.elim
        (fun h => Or.inl (isBinAbsorbing_preimage_arcClosure hw_idem hwfI hpolyI hDj1c hsub_j
          hC_jsub h (X := hX.subtypeAlg) φ (fun v x => x.val v)
          (fun v x => (hdomDj v).subset (x.property.1.1 v)) fun _ _ => rfl))
        (fun h => Or.inr (isCentralSubalg_preimage_arcClosure hw_idem hwfI hpolyI hDj1c hsub_j
          hC_jsub h (X := hX.subtypeAlg) φ (fun v x => x.val v)
          (fun v x => (hdomDj v).subset (x.property.1.1 v)) fun _ _ => rfl))
    have hcovS (u : Fin T.numVars) (hu : φ u = y₀) (c : {a : I.domSet d y₀.val // a.val ∈ Ds y₀}) :
        ∃ x ∈ S, x.val u = c.val.val := by
      obtain ⟨σ, hσ, hσu⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfTs h1cTs hlocTs
        (hacycTs hacyc)).2.1 u c.val.val ((hdomTs u).symm.subset (hu.symm ▸ c.property))
      obtain ⟨hσT, hσD⟩ := hpullTs σ hσ
      exact ⟨⟨σ, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
          ⟨hσT, fun v => hDj'_sub _ (hDs_sub _ (hσD v))⟩, hv₁ ▸ hσD v₁, hv₂ ▸ hσD v₂⟩,
        fun v => hDs_sub _ (hσD v), hσu⟩
    obtain ⟨σ₀, hσ₀, hσ₀1, hσ₀2⟩ := hprev
    let x₀ : X_set := ⟨σ₀, hσ₀, hstep_s.2.1.subset hσ₀1, hstep_s.2.1.subset hσ₀2⟩
    let p₁ (x : X_set) : {a : I.domSet d y₀.val // a.val ∈ Ds y₀} :=
      ⟨⟨x.val v₁, hDs1c.2.1 y₀ x.property.2.1⟩, x.property.2.1⟩
    let p₂ (x : X_set) : {a : I.domSet d y₀.val // a.val ∈ Ds y₀} :=
      ⟨⟨x.val v₂, hDs1c.2.1 y₀ x.property.2.2⟩, x.property.2.2⟩
  · obtain ⟨x, hxS, hx1, hx2⟩ := IdemAlg.step_central_pair
      (A := (hsub_s y₀).2.2.subtypeAlg) (X := hX.subtypeAlg) p₁ p₂
      (fun {n} g _ => match n, g with | _, ⟨rfl⟩ => rfl)
      (fun {n} g _ => match n, g with | _, ⟨rfl⟩ => rfl) hCent
      (hS.elim Or.inl fun hSc => Or.inr (IdemAlg.common_ternary hSc hCent))
      (fun c _ => let ⟨x, hxS, hxu⟩ := hcovS v₁ hv₁ c; ⟨x, hxS, Subtype.ext (Subtype.ext hxu)⟩)
      (fun c _ => let ⟨x, hxS, hxu⟩ := hcovS v₂ hv₂ c; ⟨x, hxS, Subtype.ext (Subtype.ext hxu)⟩)
      ⟨x₀, hσ₀1, hσ₀2⟩
    exact ⟨x.val, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullDj x.val x.property.1).1, hxS⟩, hx1, hx2⟩
  · have hgood := IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete ht_y₀ (hBC y₀).1 (hBC y₀).2
      hθ hθne hθPC
    have hq_iff (p : {a : I.domSet d y₀.val // a.val ∈ Ds y₀}) :
        Quotient.mk hθ.setoid p = Quotient.mk hθ.setoid a₀ ↔ p.val.val ∈ C :=
      ⟨fun h => (Set.ext_iff.mp hCeq p).mpr (Quotient.exact h.symm),
       fun h => (Quotient.sound ((Set.ext_iff.mp hCeq p).mp h)).symm⟩
    have hcovQ (u : Fin T.numVars) (hu : φ u = y₀) (p : X_set → _)
        (hp : ∀ x, (p x).val.val = x.val u) (q : Quotient hθ.setoid) :
        ∃ x ∈ S, Quotient.mk hθ.setoid (p x) = q :=
      let ⟨b, hb⟩ := Quotient.exists_rep q
      let ⟨x, hxS, hxu⟩ := hcovS u hu b
      ⟨x, hxS, hb ▸ congrArg (Quotient.mk hθ.setoid) (Subtype.ext (Subtype.ext ((hp x).trans hxu)))⟩
    obtain ⟨x, hxS, hx1, hx2⟩ := IdemAlg.step_pc_pair hgood
      (fun x => Quotient.mk hθ.setoid (p₁ x)) (fun x => Quotient.mk hθ.setoid (p₂ x))
      (fun u => (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) (p₁ ∘ u)).symm)
      (fun u => (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) (p₂ ∘ u)).symm) hS
      (hcovQ v₁ hv₁ p₁ fun _ => rfl) (hcovQ v₂ hv₂ p₂ fun _ => rfl)
      ⟨x₀, (hq_iff (p₁ x₀)).mpr hσ₀1, (hq_iff (p₂ x₀)).mpr hσ₀2⟩
    exact ⟨x.val, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullDj x.val x.property.1).1, hxS⟩, (hq_iff (p₁ x)).mp hx1, (hq_iff (p₂ x)).mp hx2⟩

/-- PC-congruence branch of `pc_blocking_endpoint_step`: given a blocking acyclic covering
`(T, φ, u₀)` for all values removed from `D_i y₀` by `arcConsistentClosure` of `update D_i y_i C_i`,
pinning the `y_i`-variables of two copies of `T` to the PC congruence class `C_i = [a₀]_{θ}`
preserves the onto-or-constant property of `π : X_i → Q`. -/
theorem pc_blocking_endpoint_step_pc {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d) (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    {Di Di1 : Fin I.numVars → Set (Fin d)}
    (hDi : IsOneConsistentFamily d I Di) (hDi1 : IsOneConsistentFamily d I Di1)
    (hsub_i : IsSubalgFamily I w hw_idem hpolyI Di) (hanti : ∀ x, Di1 x ⊆ Di x)
    {y_i y₀ : Fin I.numVars} {C_i : Set (Fin d)}
    (hBAF : (hsub_i y_i).2.2.subtypeAlg.IsBinAbsFree)
    (hCF : (hsub_i y_i).2.2.subtypeAlg.IsCentralFree)
    {θ : SetRel {a : I.domSet d y_i.val // a.val ∈ Di y_i}
                {a : I.domSet d y_i.val // a.val ∈ Di y_i}}
    (hθ : (hsub_i y_i).2.2.subtypeAlg.IsCong θ) (hθne : θ ≠ Set.univ)
    (hθPC : hθ.quotAlg.IsPolynomiallyComplete)
    (a₀ : {a : I.domSet d y_i.val // a.val ∈ Di y_i})
    (hCeq : ({a : {a : I.domSet d y_i.val // a.val ∈ Di y_i} | a.val.val ∈ C_i}) =
      {b | (a₀, b) ∈ θ})
    (hD_succ : Di1 = arcConsistentClosure d I (Function.update Di y_i C_i))
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars} {u₀ : Fin T.numVars}
    (hwfT : T.WellFormed d) (hacycT : T.incidenceGraph.IsAcyclic) (hcovT : T.IsCovering d I φ)
    (hφu₀ : φ u₀ = y₀)
    (hblk : ∀ σ ∈ T.solutionSet d, (∀ v, σ v ∈ Function.update Di y_i C_i (φ v)) →
      σ u₀ ∈ Di1 y₀)
    {γ : Type*} {Y : IdemAlg (IdemAlg.wnuSig m) γ}
    (e_b : Bool → γ → Fin d)
    (he_b : ∀ b (u : Fin m → γ), e_b b (Y.op (IdemAlg.wnuOp m) u) = w (e_b b ∘ u))
    {α : Type} {Q : IdemAlg (IdemAlg.wnuSig m) α} (hQ : IdemAlg.IsGoodPC Q)
    (π : γ → α)
    (hπ : ∀ u : Fin m → γ, π (Y.op (IdemAlg.wnuOp m) u) = Q.op (IdemAlg.wnuOp m) (π ∘ u))
    (hcov : ∀ b a, a ∈ Di y₀ → ∃ y : γ, e_b b y = a ∧ e_b (!b) y ∈ Di y₀)
    (hsurj : π '' {y : γ | ∀ b : Bool, e_b b y ∈ Di y₀} = Set.univ) :
    π '' {y : γ | ∀ b : Bool, e_b b y ∈ Di1 y₀} = Set.univ ∨
    (π '' {y : γ | ∀ b : Bool, e_b b y ∈ Di1 y₀}).Subsingleton := by
  classical
  obtain ⟨hwfT', hdomT', _, h1cT', hlocT', hacycT', hpull', hpolyT'⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcovT hDi
  obtain ⟨hwfT'', hdomT'', _, h1cT'', hlocT'', hacycT'', hpull'', _⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcovT hDi1
  have hT'ext := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfT' h1cT' hlocT'
    (hacycT' hacycT)).2.1
  have hT''ext := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfT'' h1cT'' hlocT''
    (hacycT'' hacycT)).2.1
  let Z : Set (γ × (Bool → Fin T.numVars → Fin d)) :=
    {z | (∀ b, e_b b z.1 ∈ Di y₀) ∧ ∀ b,
      z.2 b ∈ (restrictAllDoms d T (Di ∘ φ)).solutionSet d ∧ z.2 b u₀ = e_b b z.1}
  have hZsub : (Y.prod (IdemAlg.pi fun _ : Bool =>
      (IdemAlg.wnuAlg m w hw_idem).pow T.numVars)).IsSubalg Z
    | _, ⟨rfl⟩, u, hu => ⟨fun b => he_b b _ ▸ (hsub_i y₀).2.2.op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨e_b b (u k).1, hDi.2.1 y₀ ((hu k).1 b)⟩) (fun k => (hu k).1 b),
      fun b => ⟨(isSubalg_solutionSet_wnu hw_idem (hpolyT' hw_idem hpolyI hsub_i)).op_mem
          (IdemAlg.wnuOp m) (fun k => (u k).2 b) (fun k => ((hu k).2 b).1),
        (congrArg w (funext fun k => ((hu k).2 b).2)).trans (he_b b _).symm⟩⟩
  let idx : Fin (Nat.card (Bool × {v : Fin T.numVars // φ v = y_i})) ≃
      Bool × {v : Fin T.numVars // φ v = y_i} := (Finite.equivFin _).symm
  let toAy {σ} (hσ : σ ∈ (restrictAllDoms d T (Di ∘ φ)).solutionSet d)
      (v : {v : Fin T.numVars // φ v = y_i}) : {a : I.domSet d y_i.val // a.val ∈ Di y_i} :=
    have hm : σ v.val ∈ Di y_i := by
      have h := (hpull' σ hσ).2 v.val
      rwa [v.property] at h
    ⟨⟨σ v.val, hDi.2.1 y_i hm⟩, hm⟩
  let ρ k (z : Z) : Quotient hθ.setoid :=
    Quotient.mk hθ.setoid (toAy (z.property.2 (idx k).1).1 (idx k).2)
  have hρ_surj k : Set.range (ρ k) = Set.univ := Set.eq_univ_of_forall fun q => by
    obtain ⟨bval, rfl⟩ := Quotient.exists_rep q
    obtain ⟨σ, hσ, hσv⟩ := hT'ext (idx k).2.val bval.val.val
      ((hdomT' (idx k).2.val).symm.subset ((idx k).2.property.symm ▸ bval.property))
    have hu₀ : σ u₀ ∈ Di y₀ := hφu₀ ▸ (hpull' σ hσ).2 u₀
    obtain ⟨y, hye, hyo⟩ := hcov (idx k).1 (σ u₀) hu₀
    have hyXi (c : Bool) : e_b c y ∈ Di y₀ :=
      if hc : c = (idx k).1 then hc ▸ hye.symm ▸ hu₀ else (Bool.eq_not_iff.mpr hc).symm ▸ hyo
    obtain ⟨σ', hσ', hσ'u⟩ := hT'ext u₀ (e_b (!(idx k).1) y)
      ((hdomT' u₀).symm.subset (hφu₀.symm ▸ hyXi (!(idx k).1)))
    let f : Bool → Fin T.numVars → Fin d := fun c => if c = (idx k).1 then σ else σ'
    refine ⟨⟨(y, f), hyXi, fun c => ?_⟩,
      congrArg (Quotient.mk hθ.setoid) (Subtype.ext (Subtype.ext <|
        (congrFun (ite_eq_left rfl : f (idx k).1 = σ) _).trans hσv))⟩
    by_cases hc : c = (idx k).1
    · subst hc
      have heq : f (idx k).1 = σ := ite_eq_left rfl
      exact show f (idx k).1 ∈ _ ∧ _ from ⟨heq.symm ▸ hσ, (congrFun heq u₀).trans hye.symm⟩
    · have heq : f c = σ' := ite_eq_right hc
      exact show f c ∈ _ ∧ _ from
        ⟨heq.symm ▸ hσ', (congrFun heq u₀).trans ((Bool.eq_not_iff.mpr hc).symm ▸ hσ'u)⟩
  have hpin_eq : (fun z : Z => π z.val.1) '' {z : Z | ∀ k, ρ k z = Quotient.mk hθ.setoid a₀} =
      π '' {y : γ | ∀ b : Bool, e_b b y ∈ Di1 y₀} := Set.ext fun _ =>
    ⟨fun ⟨z, hz, h⟩ => ⟨z.val.1, fun b => (z.property.2 b).2 ▸
        hblk _ (hpull' _ (z.property.2 b).1).1 fun v => if hv : φ v = y_i then by
          have hrel := Quotient.exact (by
            simpa only [ρ, Equiv.apply_symm_apply] using (hz (idx.symm (b, ⟨v, hv⟩))).symm)
          rw [hv, Function.update_self]
          exact (Set.ext_iff.mp hCeq _).mpr hrel
        else by
          rw [Function.update_of_ne hv]
          exact (hpull' _ (z.property.2 b).1).2 v, h⟩,
      fun ⟨y, hy, h⟩ => by
        choose σ hσ hσu using fun b : Bool =>
          hT''ext u₀ (e_b b y) ((hdomT'' u₀).symm.subset (hφu₀.symm ▸ hy b))
        refine ⟨⟨(y, σ), fun b => hanti y₀ (hy b), fun b =>
          ⟨(mem_restrictAllDoms_solutionSet_iff hwfT).mpr
            ⟨(hpull'' _ (hσ b)).1, fun v => hanti _ ((hpull'' _ (hσ b)).2 v)⟩, hσu b⟩⟩,
          fun k => ?_, h⟩
        have hm := arcRound_iter_subset (Function.update Di y_i C_i) _ (φ (idx k).2.val)
          (hD_succ ▸ (hpull'' _ (hσ (idx k).1)).2 (idx k).2.val)
        rw [(idx k).2.property, Function.update_self] at hm
        exact (Quotient.sound ((Set.ext_iff.mp hCeq _).mp hm)).symm⟩
  rw [← hpin_eq]
  exact IdemAlg.pc_restrict_range (X := hZsub.subtypeAlg) hQ
    (fun _ => IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete
      ((htI y_i).subtype (hsub_i y_i).2.2) hBAF hCF hθ hθne hθPC)
    (fun z : Z => π z.val.1) (fun u => hπ fun k => (u k).val.1)
    (Or.inl <| Set.eq_univ_of_forall fun a => by
      obtain ⟨y, hy, rfl⟩ := Set.eq_univ_iff_forall.mp hsurj a
      choose σ hσ hσu using fun b : Bool =>
        hT'ext u₀ (e_b b y) ((hdomT' u₀).symm.subset (hφu₀.symm ▸ hy b))
      exact ⟨⟨(y, σ), hy, fun b => ⟨hσ b, hσu b⟩⟩, rfl⟩)
    ρ (fun k u => (hθ.quotAlg_op_mk (IdemAlg.wnuOp m)
      (fun j => toAy ((u j).property.2 (idx k).1).1 (idx k).2)).symm)
    (fun k => Or.inl (hρ_surj k)) (fun _ => Quotient.mk hθ.setoid a₀)

/-- Inner endpoint-restriction step `i → i + 1` inside a PC step `j` of
`strategy_solution_inter_pair`: restricting the endpoint pair `(e₁, e₂)` of a finite `wnuSig m`
subalgebra `Y` from `D i y₀ ×ˢ D i y₀` to `D (i + 1) y₀ ×ˢ D (i + 1) y₀` preserves the
onto-or-constant property of any homomorphism `π : X_i → Q` into an `IsGoodPC` algebra `Q`. -/
theorem pc_blocking_endpoint_step {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    {y₀ : Fin I.numVars} (i : Fin s)
    {γ : Type*} [Finite γ] {Y : IdemAlg (IdemAlg.wnuSig m) γ}
    (e₁ e₂ : γ → Fin d)
    (he₁ : ∀ u : Fin m → γ, e₁ (Y.op (IdemAlg.wnuOp m) u) = w (e₁ ∘ u))
    (he₂ : ∀ u : Fin m → γ, e₂ (Y.op (IdemAlg.wnuOp m) u) = w (e₂ ∘ u))
    {α : Type} {Q : IdemAlg (IdemAlg.wnuSig m) α} (hQ : IdemAlg.IsGoodPC Q)
    (π : γ → α)
    (hπ : ∀ u : Fin m → γ, π (Y.op (IdemAlg.wnuOp m) u) = Q.op (IdemAlg.wnuOp m) (π ∘ u))
    (hcov₁ : ∀ a ∈ D i.castSucc y₀, ∃ y : γ, e₁ y = a ∧ e₂ y ∈ D i.castSucc y₀)
    (hcov₂ : ∀ a ∈ D i.castSucc y₀, ∃ y : γ, e₁ y ∈ D i.castSucc y₀ ∧ e₂ y = a)
    (hrc : π '' {y : γ | e₁ y ∈ D i.castSucc y₀ ∧ e₂ y ∈ D i.castSucc y₀} = Set.univ ∨
      (π '' {y : γ | e₁ y ∈ D i.castSucc y₀ ∧ e₂ y ∈ D i.castSucc y₀}).Subsingleton) :
    π '' {y : γ | e₁ y ∈ D i.succ y₀ ∧ e₂ y ∈ D i.succ y₀} = Set.univ ∨
    (π '' {y : γ | e₁ y ∈ D i.succ y₀ ∧ e₂ y ∈ D i.succ y₀}).Subsingleton := by
  classical
  have hanti : ∀ x, D i.succ x ⊆ D i.castSucc x :=
    isNonlinearStrategy_antitone hstrat (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val))
  let Xi : Set γ := {y | e₁ y ∈ D i.castSucc y₀ ∧ e₂ y ∈ D i.castSucc y₀}
  have hsubX : {y : γ | e₁ y ∈ D i.succ y₀ ∧ e₂ y ∈ D i.succ y₀} ⊆ Xi :=
    fun _ hy => ⟨hanti y₀ hy.1, hanti y₀ hy.2⟩
  refine hrc.elim (fun hsurj => ?_) (fun hss => Or.inr (hss.anti (Set.image_mono hsubX)))
  have hDi := hstrat.2.1 i.castSucc
  have hsub_i := hstrat.2.2.choose i.castSucc
  obtain ⟨y_i, C_i, hstep, hD_succ⟩ := hstrat.2.2.choose_spec i
  let e_b (b : Bool) : γ → Fin d := if b then e₂ else e₁
  have he_b (b : Bool) (u : Fin m → γ) : e_b b (Y.op (IdemAlg.wnuOp m) u) = w (e_b b ∘ u) :=
    Bool.casesOn b (he₁ u) (he₂ u)
  have hXi_sub : Y.IsSubalg Xi := by
    rintro n ⟨hn⟩ u hu
    subst n
    exact ⟨he₁ u ▸ (hsub_i y₀).2.2.op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨e₁ (u k), hDi.2.1 y₀ (hu k).1⟩) (fun k => (hu k).1),
      he₂ u ▸ (hsub_i y₀).2.2.op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨e₂ (u k), hDi.2.1 y₀ (hu k).2⟩) (fun k => (hu k).2)⟩
  have hπ_hom : ∀ {n} (g : (IdemAlg.wnuSig m).toLanguage.Functions n) (u : Fin n → Xi),
      π (hXi_sub.subtypeAlg.op g u).val = Q.op g (fun k => π (u k).val)
    | _, ⟨rfl⟩, u => hπ fun k => (u k).val
  have hrange_Xi : Set.range (fun y : Xi => π y.val) = Set.univ :=
    Set.eq_univ_of_forall fun a =>
      let ⟨y, hy, h⟩ := Set.eq_univ_iff_forall.mp hsurj a
      ⟨⟨y, hy⟩, h⟩
  have himg_eq : (fun y : Xi => π y.val) '' {y : Xi | ∀ b, e_b b y.val ∈ D i.succ y₀} =
      π '' {y : γ | e₁ y ∈ D i.succ y₀ ∧ e₂ y ∈ D i.succ y₀} := Set.ext fun _ =>
    ⟨fun ⟨y, hy, h⟩ => ⟨y.val, ⟨hy false, hy true⟩, h⟩,
     fun ⟨y, hy, h⟩ => ⟨⟨y, hsubX hy⟩, fun b => Bool.casesOn b hy.1 hy.2, h⟩⟩
  rcases hstep.2.2 with hBA | ⟨_, hCent⟩ | ⟨hBC, θ, hθ, hθne, hθPC, a₀, hCeq⟩
  · rw [← himg_eq, hD_succ]
    exact IdemAlg.pc_range_after_binary hQ.2.2.2.1 (fun y : Xi => π y.val) hπ_hom (Or.inl hrange_Xi)
      (isBinAbsorbing_preimage_arcClosure hw_idem hwfI hpolyI hDi hsub_i hstep.2.1.subset hBA
        (X := hXi_sub.subtypeAlg) (fun _ : Bool => y₀) (fun b y => e_b b y.val)
        (fun b y => Bool.casesOn b y.property.1 y.property.2) fun b u => he_b b fun k => (u k).val)
  · rw [← himg_eq, hD_succ]
    exact IdemAlg.pc_range_after_center hQ.2.2.2.2.1 (fun y : Xi => π y.val) hπ_hom
      (Or.inl hrange_Xi) (isCentralSubalg_preimage_arcClosure hw_idem hwfI hpolyI hDi hsub_i
        hstep.2.1.subset hCent (X := hXi_sub.subtypeAlg) (fun _ : Bool => y₀)
        (fun b y => e_b b y.val) (fun b y => Bool.casesOn b y.property.1 y.property.2)
        fun b u => he_b b fun k => (u k).val)
  · let bad : Finset (Fin d) :=
      Finset.univ.filter fun a => a ∈ I.domSet d y₀.val ∧ a ∉ D i.succ y₀
    obtain ⟨T, φ, u₀, hwfT, _, hacycT, _, hcovT, hφu₀, hblk⟩ :=
      exists_acyclicCovering_blocking_finset hwfI
        (isLocallyNonempty_of_isOneConsistentFamily hwfI hDi) h1cI
        (Function.update (D i.castSucc) y_i C_i) y₀ bad
        fun _ ha => ⟨(Finset.mem_filter.mp ha).2.1, hD_succ ▸ (Finset.mem_filter.mp ha).2.2⟩
    have hXi_eq (F : Fin I.numVars → Set (Fin d)) :
        {y : γ | ∀ b, e_b b y ∈ F y₀} = {y : γ | e₁ y ∈ F y₀ ∧ e₂ y ∈ F y₀} :=
      Set.ext fun _ => ⟨fun h => ⟨h false, h true⟩, fun h b => Bool.casesOn b h.1 h.2⟩
    rw [← hXi_eq (D i.succ)]
    exact pc_blocking_endpoint_step_pc hw_idem hwfI h1cI hpolyI htI hDi (hstrat.2.1 i.succ) hsub_i
      hanti (hBC y_i).1 (hBC y_i).2 hθ hθne hθPC a₀ hCeq hD_succ hwfT hacycT hcovT hφu₀
      (fun σ hσ hσU => by_contra fun hnot => hblk (σ u₀) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hφu₀ ▸ (hcovT.1 u₀).subset (hσ.1 u₀), hnot⟩) σ hσ hσU rfl)
      e_b he_b hQ π hπ
      (fun b a ha => Bool.casesOn b (hcov₁ a ha)
        (let ⟨y, h1, h2⟩ := hcov₂ a ha
         ⟨y, h2, h1⟩))
      ((hXi_eq (D i.castSucc)).symm ▸ hsurj)

/-- Iterating `pc_blocking_endpoint_step` from step `j` to `Fin.last s` preserves the
onto-or-constant property of a homomorphism `π : Y → Q` into an `IsGoodPC` algebra `Q`. -/
theorem strategy_pc_pin_onto_or_const {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    {y₀ : Fin I.numVars} (j : Fin s)
    {γ : Type*} [Finite γ] {Y : IdemAlg (IdemAlg.wnuSig m) γ}
    (e₁ e₂ : γ → Fin d)
    (he₁ : ∀ u : Fin m → γ, e₁ (Y.op (IdemAlg.wnuOp m) u) = w (e₁ ∘ u))
    (he₂ : ∀ u : Fin m → γ, e₂ (Y.op (IdemAlg.wnuOp m) u) = w (e₂ ∘ u))
    {α : Type} {Q : IdemAlg (IdemAlg.wnuSig m) α} (hQ : IdemAlg.IsGoodPC Q)
    (π : γ → α)
    (hπ : ∀ u : Fin m → γ, π (Y.op (IdemAlg.wnuOp m) u) = Q.op (IdemAlg.wnuOp m) (π ∘ u))
    (hcov : ∀ i : Fin s, j ≤ i →
      (∀ a ∈ D i.castSucc y₀, ∃ y : γ, e₁ y = a ∧ e₂ y ∈ D i.castSucc y₀) ∧
      (∀ a ∈ D i.castSucc y₀, ∃ y : γ, e₁ y ∈ D i.castSucc y₀ ∧ e₂ y = a))
    (hbase : π '' {y : γ | e₁ y ∈ D j.castSucc y₀ ∧ e₂ y ∈ D j.castSucc y₀} = Set.univ ∨
      (π '' {y : γ | e₁ y ∈ D j.castSucc y₀ ∧ e₂ y ∈ D j.castSucc y₀}).Subsingleton) :
    π '' {y : γ | e₁ y ∈ D (Fin.last s) y₀ ∧ e₂ y ∈ D (Fin.last s) y₀} = Set.univ ∨
    (π '' {y : γ | e₁ y ∈ D (Fin.last s) y₀ ∧ e₂ y ∈ D (Fin.last s) y₀}).Subsingleton := by
  have hstep : ∀ k (hk : j.val + k ≤ s),
      let idx : Fin (s + 1) := ⟨j.val + k, Nat.lt_succ_of_le hk⟩
      π '' {y : γ | e₁ y ∈ D idx y₀ ∧ e₂ y ∈ D idx y₀} = Set.univ ∨
      (π '' {y : γ | e₁ y ∈ D idx y₀ ∧ e₂ y ∈ D idx y₀}).Subsingleton := fun k => by
    induction k with
    | zero => exact fun _ => hbase
    | succ k ih =>
      intro hk
      let i : Fin s := ⟨j.val + k, by omega⟩
      have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_add_right j.val k)
      exact pc_blocking_endpoint_step hw_idem hwfI h1cI hpolyI htI hstrat i e₁ e₂ he₁ he₂
        hQ π hπ (hcov i hji).1 (hcov i hji).2 (ih (by omega))
  have hlast : (⟨j.val + (s - j.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (s + 1)) = Fin.last s :=
    Fin.ext (by dsimp only [Fin.val_last]; omega)
  exact hlast ▸ hstep (s - j.val) (by omega)

/-- Algebraic pair-pinning step for `strategy_step_pc`: given a finite `wnuSig m` algebra `X`,
onto-or-constant homomorphisms `ρ : Fin r → X → Q` into an `IsGoodPC` algebra `Q`, two
homomorphisms `p₁, p₂ : X → A` surjective onto `A` on the common fiber `{x | ∀ k, ρ k x = q}`,
and a witness `x₀` placing `(p₁ x₀, p₂ x₀) ∈ C × C` for a central or proper PC congruence class
`C ⊆ A`, there exists `x : γ` on the common fiber with `p₁ x ∈ C ∧ p₂ x ∈ C`. -/
theorem central_or_pc_pair_meets_pc_pins {m r : ℕ} [NeZero m]
    {γ : Type*} [Finite γ] {α β : Type} [Finite β]
    {X : IdemAlg (IdemAlg.wnuSig m) γ} {A : IdemAlg (IdemAlg.wnuSig m) β}
    {Q : IdemAlg (IdemAlg.wnuSig m) α} (hQ : IdemAlg.IsGoodPC Q)
    (p₁ p₂ : γ → β)
    (hp₁ : ∀ u : Fin m → γ, p₁ (X.op (IdemAlg.wnuOp m) u) = A.op (IdemAlg.wnuOp m) (p₁ ∘ u))
    (hp₂ : ∀ u : Fin m → γ, p₂ (X.op (IdemAlg.wnuOp m) u) = A.op (IdemAlg.wnuOp m) (p₂ ∘ u))
    (ρ : Fin r → γ → α)
    (hρ : ∀ k (u : Fin m → γ), ρ k (X.op (IdemAlg.wnuOp m) u) = Q.op (IdemAlg.wnuOp m) (ρ k ∘ u))
    (hρ_rc : ∀ k, Set.range (ρ k) = Set.univ ∨ (Set.range (ρ k)).Subsingleton)
    (q : α)
    (hcov₁ : ∀ b : β, ∃ x : γ, (∀ k, ρ k x = q) ∧ p₁ x = b)
    (hcov₂ : ∀ b : β, ∃ x : γ, (∀ k, ρ k x = q) ∧ p₂ x = b)
    {C : Set β}
    (hC : A.IsCentralSubalg C ∨
      (A.IsBinAbsFree ∧ A.IsCentralFree ∧ A.HasTaylorTerm ∧
        ∃ (θ : SetRel β β) (hθ : A.IsCong θ),
          θ ≠ Set.univ ∧ hθ.quotAlg.IsPolynomiallyComplete ∧ ∃ a₀, C = {b | (a₀, b) ∈ θ}))
    (hx₀ : ∃ x : γ, p₁ x ∈ C ∧ p₂ x ∈ C) :
    ∃ x : γ, (∀ k, ρ k x = q) ∧ p₁ x ∈ C ∧ p₂ x ∈ C := by
  obtain ⟨x₀, hx₀1, hx₀2⟩ := hx₀
  have : Nonempty γ := ⟨x₀⟩
  rcases hC with hCent | ⟨hBAF, hCF, htA, θ, hθ, hθne, hθPC, a₀, hCeq⟩
  · have hC1 : X.IsCentralSubalg (p₁ ⁻¹' C) :=
      hCent.preimage p₁ (by rintro n ⟨hn⟩ u; subst n; exact hp₁ u)
    have hC2 : X.IsCentralSubalg (p₂ ⁻¹' C) :=
      hCent.preimage p₂ (by rintro n ⟨hn⟩ u; subst n; exact hp₂ u)
    obtain ⟨xf, hxf, _⟩ := hcov₁ (p₁ x₀)
    obtain ⟨x, ⟨hx1, hx2⟩, hxq⟩ := IdemAlg.central_meets_pc_pins (X := X) (fun _ => hQ) ρ hρ hρ_rc
      (fun _ => q) ⟨xf, hxf⟩ (IdemAlg.central_inter hC1 hC2) ⟨x₀, hx₀1, hx₀2⟩
    exact ⟨x, hxq, hx1, hx2⟩
  · have hgood := IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete htA hBAF hCF hθ hθne hθPC
    have hq_iff (b : β) : Quotient.mk hθ.setoid b = Quotient.mk hθ.setoid a₀ ↔ b ∈ C := by
      have hm : b ∈ C ↔ (a₀, b) ∈ θ := Set.ext_iff.mp hCeq b
      exact ⟨fun h => hm.mpr (Quotient.exact h.symm), fun h => (Quotient.sound (hm.mp h)).symm⟩
    let τ : Fin (r + 2) → Type := Fin.cases (Quotient hθ.setoid)
      (Fin.cases (Quotient hθ.setoid) fun _ => α)
    let B : ∀ i, IdemAlg (IdemAlg.wnuSig m) (τ i) := Fin.cases hθ.quotAlg
      (Fin.cases hθ.quotAlg fun _ => Q)
    let πs : ∀ i, γ → τ i := Fin.cases (fun x => Quotient.mk hθ.setoid (p₁ x))
      (Fin.cases (fun x => Quotient.mk hθ.setoid (p₂ x)) ρ)
    let tgt : ∀ i, τ i := Fin.cases (Quotient.mk hθ.setoid a₀)
      (Fin.cases (Quotient.mk hθ.setoid a₀) fun _ => q)
    let hsurj (p : γ → β) (hcovp : ∀ b, ∃ x, (∀ k, ρ k x = q) ∧ p x = b) :
        Set.range (fun x => Quotient.mk hθ.setoid (p x)) = Set.univ :=
      Set.eq_univ_of_forall fun z =>
        let ⟨b, hb⟩ := Quotient.exists_rep z
        let ⟨x, _, hpx⟩ := hcovp b
        ⟨x, hb ▸ congrArg (Quotient.mk hθ.setoid) hpx⟩
    obtain ⟨xf₁, hxf₁, hxf₁p⟩ := hcov₁ a₀
    obtain ⟨xf₂, hxf₂, hxf₂p⟩ := hcov₂ a₀
    obtain ⟨x, hx⟩ := IdemAlg.pc_pairwise_hom (X := X) (B := B)
      (Fin.cases hgood (Fin.cases hgood fun _ => hQ)) πs
      (Fin.cases (fun u => (congrArg (Quotient.mk hθ.setoid) (hp₁ u)).trans
          (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) (p₁ ∘ u)).symm)
        (Fin.cases (fun u => (congrArg (Quotient.mk hθ.setoid) (hp₂ u)).trans
          (hθ.quotAlg_op_mk (IdemAlg.wnuOp m) (p₂ ∘ u)).symm) hρ))
      (Fin.cases (Or.inl (hsurj p₁ hcov₁)) (Fin.cases (Or.inl (hsurj p₂ hcov₂)) hρ_rc)) tgt
      (Fin.cases
        (Fin.cases ⟨x₀, (hq_iff _).mpr hx₀1, (hq_iff _).mpr hx₀1⟩
          (Fin.cases ⟨x₀, (hq_iff _).mpr hx₀1, (hq_iff _).mpr hx₀2⟩
            fun k => ⟨xf₁, congrArg (Quotient.mk hθ.setoid) hxf₁p, hxf₁ k⟩))
        (Fin.cases
          (Fin.cases ⟨x₀, (hq_iff _).mpr hx₀2, (hq_iff _).mpr hx₀1⟩
            (Fin.cases ⟨x₀, (hq_iff _).mpr hx₀2, (hq_iff _).mpr hx₀2⟩
              fun k => ⟨xf₂, congrArg (Quotient.mk hθ.setoid) hxf₂p, hxf₂ k⟩))
          fun k₁ => Fin.cases ⟨xf₁, hxf₁ k₁, congrArg (Quotient.mk hθ.setoid) hxf₁p⟩
            (Fin.cases ⟨xf₂, hxf₂ k₁, congrArg (Quotient.mk hθ.setoid) hxf₂p⟩
              fun k₂ => ⟨xf₁, hxf₁ k₁, hxf₁ k₂⟩)))
    exact ⟨x, fun k => hx k.succ.succ, (hq_iff _).mp (hx 0), (hq_iff _).mp (hx 1)⟩

/-- Single-step glued blocking-covering algebra for a PC congruence step
`Dj' = arcConsistentClosure d I (Function.update Dj y_j C_j)`: constructs a finite `wnuSig m`
algebra `Y` with solution projection `sol : γ → (Fin T.numVars → Fin d)` into
`restrictAllDoms d T (Dj ∘ φ)` and finitely many surjective pins `π : Fin r → Y → hθ_j.quotAlg`
whose common `[a_j]`-fiber projects onto `restrictAllDoms d T (Dj' ∘ φ)`. -/
theorem exists_pc_blocking_glue_alg {d m : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d) (hpolyI : I.HasPolymorphism d w)
    {Dj Dj' : Fin I.numVars → Set (Fin d)}
    (hDj1c : IsOneConsistentFamily d I Dj) (hDj'1c : IsOneConsistentFamily d I Dj')
    (hsub_j : IsSubalgFamily I w hw_idem hpolyI Dj) (hanti : ∀ x, Dj' x ⊆ Dj x)
    {y_j : Fin I.numVars} {C_j : Set (Fin d)}
    {θ_j : SetRel {a : I.domSet d y_j.val // a.val ∈ Dj y_j}
                  {a : I.domSet d y_j.val // a.val ∈ Dj y_j}}
    (hθ_j : (hsub_j y_j).2.2.subtypeAlg.IsCong θ_j)
    (a_j : {a : I.domSet d y_j.val // a.val ∈ Dj y_j})
    (hC_jeq : ({a : {a : I.domSet d y_j.val // a.val ∈ Dj y_j} | a.val.val ∈ C_j}) =
      {b | (a_j, b) ∈ θ_j})
    (hDj_succ : Dj' = arcConsistentClosure d I (Function.update Dj y_j C_j))
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic) (hcov : T.IsCovering d I φ) :
    ∃ (γ : Type) (_ : Finite γ) (Y : IdemAlg (IdemAlg.wnuSig m) γ)
      (sol : γ → Fin T.numVars → Fin d) (r : ℕ) (π : Fin r → γ → Quotient hθ_j.setoid),
      (∀ y, sol y ∈ (restrictAllDoms d T (Dj ∘ φ)).solutionSet d) ∧
      (∀ (u : Fin m → γ) v, sol (Y.op (IdemAlg.wnuOp m) u) v = w fun k => sol (u k) v) ∧
      (∀ k (u : Fin m → γ),
        π k (Y.op (IdemAlg.wnuOp m) u) = hθ_j.quotAlg.op (IdemAlg.wnuOp m) (π k ∘ u)) ∧
      (∀ k, Function.Surjective (π k)) ∧
      (∀ y, (∀ k, π k y = Quotient.mk hθ_j.setoid a_j) →
        sol y ∈ (restrictAllDoms d T (Dj' ∘ φ)).solutionSet d) ∧
      (∀ σ ∈ (restrictAllDoms d T (Dj' ∘ φ)).solutionSet d,
        ∃ y : γ, sol y = σ ∧ ∀ k, π k y = Quotient.mk hθ_j.setoid a_j) ∧
      (∀ σ ∈ (restrictAllDoms d T (Dj ∘ φ)).solutionSet d, ∃ y : γ, sol y = σ) := by
  classical
  obtain ⟨hwfTj, hdomTj, _, h1cTj, hlocTj, hacycTj, hpullTj, hpolyTj⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDj1c
  obtain ⟨_, _, _, _, _, _, hpullTj', _⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDj'1c
  choose B ψ rv hwfB _ hacycB _ hcovB hψr hblk using fun v : Fin T.numVars =>
    exists_acyclicCovering_blocking_finset hwfI
      (isLocallyNonempty_of_isOneConsistentFamily hwfI hDj1c) h1cI
      (Function.update Dj y_j C_j) (φ v)
      (Finset.univ.filter fun a => a ∈ I.domSet d (φ v).val ∧ a ∉ Dj' (φ v))
      fun _ ha => ⟨(Finset.mem_filter.mp ha).2.1, hDj_succ ▸ (Finset.mem_filter.mp ha).2.2⟩
  have hB' v := restrictAllDoms_covering_spec (hwfB v) hwfI h1cI (hcovB v) hDj1c
  have hB'' v := restrictAllDoms_covering_spec (hwfB v) hwfI h1cI (hcovB v) hDj'1c
  have hB'ext v := (MultiSortedCSP.acyclic_is1Consistent_spec d _
    (hB' v).1 (hB' v).2.2.2.1 (hB' v).2.2.2.2.1 ((hB' v).2.2.2.2.2.1 (hacycB v))).2.1
  have hB''ext v := (MultiSortedCSP.acyclic_is1Consistent_spec d _
    (hB'' v).1 (hB'' v).2.2.2.1 (hB'' v).2.2.2.2.1 ((hB'' v).2.2.2.2.2.1 (hacycB v))).2.1
  let Y_set : Set ((Fin T.numVars → Fin d) × (∀ v, Fin (B v).numVars → Fin d)) :=
    {p | p.1 ∈ (restrictAllDoms d T (Dj ∘ φ)).solutionSet d ∧
      ∀ v, p.2 v ∈ (restrictAllDoms d (B v) (Dj ∘ ψ v)).solutionSet d ∧ p.2 v (rv v) = p.1 v}
  have hY_sub : (((IdemAlg.wnuAlg m w hw_idem).pow T.numVars).prod
      (IdemAlg.pi fun v => (IdemAlg.wnuAlg m w hw_idem).pow (B v).numVars)).IsSubalg Y_set
    | _, ⟨rfl⟩, u, hu => ⟨(isSubalg_solutionSet_wnu hw_idem (hpolyTj hw_idem hpolyI hsub_j)).op_mem
        (IdemAlg.wnuOp m) (fun k => (u k).1) fun k => (hu k).1,
      fun v => ⟨(isSubalg_solutionSet_wnu hw_idem
          ((hB' v).2.2.2.2.2.2.2 hw_idem hpolyI hsub_j)).op_mem
          (IdemAlg.wnuOp m) (fun k => (u k).2 v) fun k => ((hu k).2 v).1,
        congrArg w (funext fun k => ((hu k).2 v).2)⟩⟩
  let ι := Σ v : Fin T.numVars, {u : Fin (B v).numVars // ψ v u = y_j}
  let idx : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let toAj (y : Y_set) (p : ι) : {a : I.domSet d y_j.val // a.val ∈ Dj y_j} :=
    have hm : y.val.2 p.1 p.2.val ∈ Dj y_j := by
      have h := ((hB' p.1).2.2.2.2.2.2.1 _ (y.property.2 p.1).1).2 p.2.val
      rwa [p.2.property] at h
    ⟨⟨y.val.2 p.1 p.2.val, hDj1c.2.1 y_j hm⟩, hm⟩
  let π (k : Fin (Nat.card ι)) (y : Y_set) := Quotient.mk hθ_j.setoid (toAj y (idx k))
  refine ⟨Y_set, inferInstance, hY_sub.subtypeAlg, fun y => y.val.1, Nat.card ι, π,
    fun y => y.property.1, fun _ _ => rfl,
    fun k u => (hθ_j.quotAlg_op_mk (IdemAlg.wnuOp m) fun l => toAj (u l) (idx k)).symm,
    fun k q => ?_, fun y hy_pin => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    let p := idx k
    obtain ⟨τ₀, hτ₀, hτ₀u⟩ := hB'ext p.1 p.2.val b.val.val
      (((hB' p.1).2.1 p.2.val).symm.subset (p.2.property.symm ▸ b.property))
    obtain ⟨σ, hσ, hσv⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfTj h1cTj hlocTj
      (hacycTj hacyc)).2.1 p.1 (τ₀ (rv p.1))
      ((hdomTj p.1).symm.subset (hψr p.1 ▸ ((hB' p.1).2.2.2.2.2.2.1 _ hτ₀).2 (rv p.1)))
    choose τ_all hτ_all hτ_r using fun v => hB'ext v (rv v) (σ v)
      (((hB' v).2.1 (rv v)).symm.subset ((hψr v).symm ▸ (hdomTj v).subset (hσ.1 v)))
    let τ_fn : ∀ v, Fin (B v).numVars → Fin d :=
      fun v => if h : v = p.1 then h ▸ τ₀ else τ_all v
    refine ⟨⟨(σ, τ_fn), hσ, fun v => ?_⟩,
      congrArg (Quotient.mk hθ_j.setoid) (Subtype.ext (Subtype.ext <|
        (congrFun (dite_eq_left rfl : τ_fn p.1 = τ₀) _).trans hτ₀u))⟩
    by_cases hv : v = p.1
    · subst hv
      have heq : τ_fn p.1 = τ₀ := dite_eq_left rfl
      exact show τ_fn p.1 ∈ _ ∧ _ from ⟨heq.symm ▸ hτ₀, (congrFun heq (rv p.1)).trans hσv.symm⟩
    · have heq : τ_fn v = τ_all v := dite_eq_right hv
      exact show τ_fn v ∈ _ ∧ _ from ⟨heq.symm ▸ hτ_all v, (congrFun heq (rv v)).trans (hτ_r v)⟩
  · refine (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullTj _ y.property.1).1, fun v => by_contra fun hnot => ?_⟩
    refine hblk v (y.val.1 v) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hDj1c.2.1 (φ v) ((hpullTj _ y.property.1).2 v), hnot⟩)
      (y.val.2 v) ((hB' v).2.2.2.2.2.2.1 _ (y.property.2 v).1).1 (fun w => ?_) (y.property.2 v).2
    by_cases hw : ψ v w = y_j
    · have hrel := Quotient.exact (by
        simpa only [π, Equiv.apply_symm_apply] using (hy_pin (idx.symm ⟨v, ⟨w, hw⟩⟩)).symm)
      rw [hw, Function.update_self]
      exact (Set.ext_iff.mp hC_jeq _).mpr hrel
    · rw [Function.update_of_ne hw]
      exact ((hB' v).2.2.2.2.2.2.1 _ (y.property.2 v).1).2 w
  · choose τ hτ hτr using fun v => hB''ext v (rv v) (σ v)
      (((hB'' v).2.1 (rv v)).symm.subset ((hψr v).symm ▸ (hpullTj' σ hσ).2 v))
    refine ⟨⟨(σ, τ), (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
        ⟨(hpullTj' σ hσ).1, fun v => hanti _ ((hpullTj' σ hσ).2 v)⟩,
      fun v => ⟨(mem_restrictAllDoms_solutionSet_iff (hwfB v)).mpr
        ⟨((hB'' v).2.2.2.2.2.2.1 _ (hτ v)).1,
          fun w => hanti _ (((hB'' v).2.2.2.2.2.2.1 _ (hτ v)).2 w)⟩, hτr v⟩⟩, rfl, fun k => ?_⟩
    have hm := arcRound_iter_subset (Function.update Dj y_j C_j) _ (ψ (idx k).1 (idx k).2.val)
      (hDj_succ ▸ ((hB'' (idx k).1).2.2.2.2.2.2.1 _ (hτ (idx k).1)).2 (idx k).2.val)
    rw [(idx k).2.property, Function.update_self] at hm
    exact (Quotient.sound ((Set.ext_iff.mp hC_jeq _).mp hm)).symm
  · choose τ hτ hτr using fun v => hB'ext v (rv v) (σ v)
      (((hB' v).2.1 (rv v)).symm.subset ((hψr v).symm ▸ (hdomTj v).subset (hσ.1 v)))
    exact ⟨⟨(σ, τ), hσ, fun v => ⟨hτ v, hτr v⟩⟩, rfl⟩

/-- Glued blocking-covering pin system restricted to endpoints `(v₁, v₂) ∈ Ds y₀ × Ds y₀`:
iterates `strategy_pc_pin_onto_or_const` from `j` to `Fin.last s` on the algebra from
`exists_pc_blocking_glue_alg`. -/
theorem exists_pc_blocking_pin_system {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    (j : Fin s) (hsub_j : IsSubalgFamily I w hw_idem hpolyI (D j.castSucc))
    {y_j y₀ : Fin I.numVars} {C_j : Set (Fin d)}
    (hBAF_j : (hsub_j y_j).2.2.subtypeAlg.IsBinAbsFree)
    (hCF_j : (hsub_j y_j).2.2.subtypeAlg.IsCentralFree)
    {θ_j : SetRel {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j}
                  {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j}}
    (hθ_j : (hsub_j y_j).2.2.subtypeAlg.IsCong θ_j)
    (hθ_jne : θ_j ≠ Set.univ) (hθ_jPC : hθ_j.quotAlg.IsPolynomiallyComplete)
    (a_j : {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j})
    (hC_jeq : ({a : {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j} | a.val.val ∈ C_j}) =
      {b | (a_j, b) ∈ θ_j})
    (hDj_succ : D j.succ = arcConsistentClosure d I (Function.update (D j.castSucc) y_j C_j))
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic) (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hv₁ : φ v₁ = y₀) (hv₂ : φ v₂ = y₀) :
    ∃ (γ : Type) (_ : Finite γ) (X : IdemAlg (IdemAlg.wnuSig m) γ)
      (sol : γ → Fin T.numVars → Fin d) (r : ℕ) (ρ : Fin r → γ → Quotient hθ_j.setoid),
      (∀ x, sol x v₁ ∈ D (Fin.last s) y₀ ∧ sol x v₂ ∈ D (Fin.last s) y₀) ∧
      (∀ (u : Fin m → γ) v, sol (X.op (IdemAlg.wnuOp m) u) v = w fun k => sol (u k) v) ∧
      (∀ k (u : Fin m → γ),
        ρ k (X.op (IdemAlg.wnuOp m) u) = hθ_j.quotAlg.op (IdemAlg.wnuOp m) (ρ k ∘ u)) ∧
      (∀ k, Set.range (ρ k) = Set.univ ∨ (Set.range (ρ k)).Subsingleton) ∧
      (∀ x, (∀ k, ρ k x = Quotient.mk hθ_j.setoid a_j) →
        sol x ∈ (restrictAllDoms d T (D j.succ ∘ φ)).solutionSet d) ∧
      (∀ u : Fin T.numVars, φ u = y₀ → ∀ a ∈ D (Fin.last s) y₀,
        ∃ x : γ, (∀ k, ρ k x = Quotient.mk hθ_j.setoid a_j) ∧ sol x u = a) ∧
      (∀ σ ∈ (restrictAllDoms d T (D j.castSucc ∘ φ)).solutionSet d,
        σ v₁ ∈ D (Fin.last s) y₀ → σ v₂ ∈ D (Fin.last s) y₀ → ∃ x : γ, sol x = σ) := by
  have hDs1c := hstrat.2.1 (Fin.last s)
  obtain ⟨_, hdomDj, _, _, _, _, _, _⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov (hstrat.2.1 j.castSucc)
  obtain ⟨hwfTs, hdomTs, _, h1cTs, hlocTs, hacycTs, hpullTs, _⟩ :=
    restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDs1c
  obtain ⟨γ₀, _, Y, sol, r, π, hsol_mem, hsol_hom, hπ_hom, hπ_surj, hpin_sol, hlift_j', hlift_j⟩ :=
    exists_pc_blocking_glue_alg hw_idem hwfI h1cI hpolyI (hstrat.2.1 j.castSucc)
      (hstrat.2.1 j.succ) hsub_j
      (isNonlinearStrategy_antitone hstrat (Fin.le_iff_val_le_val.mpr (Nat.le_succ j.val)))
      hθ_j a_j hC_jeq hDj_succ hwfT hacyc hcov
  let X_s : Set γ₀ := {y | sol y v₁ ∈ D (Fin.last s) y₀ ∧ sol y v₂ ∈ D (Fin.last s) y₀}
  have hXs_sub : Y.IsSubalg X_s := by
    rintro n ⟨hn⟩ u hu
    subst n
    exact ⟨hsol_hom u v₁ ▸ (hsub_s y₀).2.2.op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨sol (u k) v₁, hDs1c.2.1 y₀ (hu k).1⟩) fun k => (hu k).1,
      hsol_hom u v₂ ▸ (hsub_s y₀).2.2.op_mem (IdemAlg.wnuOp m)
        (fun k => ⟨sol (u k) v₂, hDs1c.2.1 y₀ (hu k).2⟩) fun k => (hu k).2⟩
  have hcov_i (i : Fin s) (hji : j ≤ i) (u : Fin T.numVars) (hu : φ u = y₀) {a : Fin d}
      (ha : a ∈ D i.castSucc y₀) : ∃ y : γ₀, sol y u = a ∧ sol y v₁ ∈ D i.castSucc y₀ ∧
        sol y v₂ ∈ D i.castSucc y₀ := by
    obtain ⟨hwfTi, hdomTi, _, h1cTi, hlocTi, hacycTi, hpullTi, _⟩ :=
      restrictAllDoms_covering_spec hwfT hwfI h1cI hcov (hstrat.2.1 i.castSucc)
    obtain ⟨σ, hσ, hσu⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfTi h1cTi hlocTi
      (hacycTi hacyc)).2.1 u a ((hdomTi u).symm.subset (hu.symm ▸ ha))
    obtain ⟨y, hy⟩ := hlift_j σ <| (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullTi σ hσ).1, fun v =>
        isNonlinearStrategy_antitone hstrat (Fin.castSucc_le_castSucc_iff.mpr hji) _
          ((hpullTi σ hσ).2 v)⟩
    exact ⟨y, hy ▸ hσu, hy ▸ hv₁ ▸ (hpullTi σ hσ).2 v₁, hy ▸ hv₂ ▸ (hpullTi σ hσ).2 v₂⟩
  refine ⟨X_s, inferInstance, hXs_sub.subtypeAlg, fun x => sol x.val, r, fun k x => π k x.val,
    fun x => x.property, fun u v => hsol_hom (fun k => (u k).val) v,
    fun k u => hπ_hom k fun l => (u l).val, fun k => ?_,
    fun x hx => hpin_sol x.val hx, fun u hu a ha => ?_, fun σ hσ h1 h2 => ?_⟩
  · rw [show Set.range (fun x : X_s => π k x.val) = π k '' X_s from
      Set.ext fun _ => ⟨fun ⟨x, h⟩ => ⟨x.val, x.property, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩]
    refine strategy_pc_pin_onto_or_const hw_idem hwfI h1cI hpolyI htI hstrat j (Y := Y)
      (fun y => sol y v₁) (fun y => sol y v₂) (fun u => hsol_hom u v₁) (fun u => hsol_hom u v₂)
      (IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete
        ((htI y_j).subtype (hsub_j y_j).2.2) hBAF_j hCF_j hθ_j hθ_jne hθ_jPC)
      (π k) (hπ_hom k)
      (fun i hji => ⟨fun a ha =>
          let ⟨y, h1, _, h2⟩ := hcov_i i hji v₁ hv₁ ha
          ⟨y, h1, h2⟩,
        fun a ha =>
          let ⟨y, h2, h1, _⟩ := hcov_i i hji v₂ hv₂ ha
          ⟨y, h1, h2⟩⟩)
      (Or.inl <| Set.eq_univ_of_forall fun q =>
        let ⟨y, hy⟩ := hπ_surj k q
        ⟨y, ⟨hv₁ ▸ (hdomDj v₁).subset ((hsol_mem y).1 v₁),
          hv₂ ▸ (hdomDj v₂).subset ((hsol_mem y).1 v₂)⟩, hy⟩)
  · obtain ⟨σ, hσ, hσu⟩ := (MultiSortedCSP.acyclic_is1Consistent_spec d _ hwfTs h1cTs hlocTs
      (hacycTs hacyc)).2.1 u a ((hdomTs u).symm.subset (hu.symm ▸ ha))
    obtain ⟨y, hy, hyp⟩ := hlift_j' σ <| (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullTs σ hσ).1, fun v =>
        isNonlinearStrategy_antitone hstrat (Fin.le_last j.succ) _ ((hpullTs σ hσ).2 v)⟩
    exact ⟨⟨y, hy ▸ hv₁ ▸ (hpullTs σ hσ).2 v₁, hy ▸ hv₂ ▸ (hpullTs σ hσ).2 v₂⟩, hyp, hy ▸ hσu⟩
  · obtain ⟨y, hy⟩ := hlift_j σ hσ
    exact ⟨⟨y, hy ▸ h1, hy ▸ h2⟩, hy⟩

/-- Step `j → j + 1` of `strategy_solution_inter_pair` when step `j` is a proper PC congruence
class reduction and the terminal reduction `C ⊂ D_s y₀` is a prioritized nonlinear reduction. -/
public theorem strategy_step_pc {d m s : ℕ} [NeZero m]
    {I : MultiSortedCSP} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hwfI : I.WellFormed d) (h1cI : I.Is1Consistent d)
    (hpolyI : I.HasPolymorphism d w)
    (htI : ∀ x : Fin I.numVars, (I.domWNUAlg d w hw_idem hpolyI x).HasTaylorTerm)
    {D : Fin (s + 1) → Fin I.numVars → Set (Fin d)}
    (hstrat : IsNonlinearStrategy hw_idem hpolyI s D)
    (hsub_s : IsSubalgFamily I w hw_idem hpolyI (D (Fin.last s)))
    {y₀ : Fin I.numVars} {C : Set (Fin d)}
    (hstep_s : IsNonlinearReductionStep hw_idem hpolyI (D (Fin.last s)) hsub_s y₀ C)
    (j : Fin s) (hsub_j : IsSubalgFamily I w hw_idem hpolyI (D j.castSucc))
    {y_j : Fin I.numVars} {C_j : Set (Fin d)}
    (hBAF_j : (hsub_j y_j).2.2.subtypeAlg.IsBinAbsFree)
    (hCF_j : (hsub_j y_j).2.2.subtypeAlg.IsCentralFree)
    {θ_j : SetRel {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j}
                  {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j}}
    (hθ_j : (hsub_j y_j).2.2.subtypeAlg.IsCong θ_j)
    (hθ_jne : θ_j ≠ Set.univ) (hθ_jPC : hθ_j.quotAlg.IsPolynomiallyComplete)
    (a_j : {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j})
    (hC_jeq : ({a : {a : I.domSet d y_j.val // a.val ∈ D j.castSucc y_j} | a.val.val ∈ C_j}) =
      {b | (a_j, b) ∈ θ_j})
    (hDj_succ : D j.succ = arcConsistentClosure d I (Function.update (D j.castSucc) y_j C_j))
    {T : MultiSortedCSP} {φ : Fin T.numVars → Fin I.numVars}
    (hwfT : T.WellFormed d) (hacyc : T.incidenceGraph.IsAcyclic) (hcov : T.IsCovering d I φ)
    (v₁ v₂ : Fin T.numVars) (hv₁ : φ v₁ = y₀) (hv₂ : φ v₂ = y₀)
    (hprev : ∃ σ ∈ (restrictAllDoms d T (D j.castSucc ∘ φ)).solutionSet d,
      σ v₁ ∈ C ∧ σ v₂ ∈ C) :
    ∃ σ ∈ (restrictAllDoms d T (D j.succ ∘ φ)).solutionSet d,
      σ v₁ ∈ C ∧ σ v₂ ∈ C := by
  have hDs1c := hstrat.2.1 (Fin.last s)
  rcases hstep_s.2.2 with hBA | hRest
  · obtain ⟨_, _, _, _, _, _, hpullTs, _⟩ :=
      restrictAllDoms_covering_spec hwfT hwfI h1cI hcov hDs1c
    obtain ⟨σ, hσ, hσ1, hσ2⟩ := exists_solution_pair_of_isBinAbsorbing hw_idem hwfI h1cI hpolyI
      hDs1c hsub_s hstep_s.1 hstep_s.2.1.subset hBA hwfT hacyc hcov v₁ v₂ hv₁ hv₂
    exact ⟨σ, (mem_restrictAllDoms_solutionSet_iff hwfT).mpr
      ⟨(hpullTs σ hσ).1, fun v =>
        isNonlinearStrategy_antitone hstrat (Fin.le_last j.succ) _ ((hpullTs σ hσ).2 v)⟩,
      hσ1, hσ2⟩
  obtain ⟨γ, _, X, sol, r, ρ, hmem, hsol_hom, hρ_hom, hρ_rc, hpin_sol, hfib, hlift⟩ :=
    exists_pc_blocking_pin_system hw_idem hwfI h1cI hpolyI htI hstrat hsub_s j hsub_j
      hBAF_j hCF_j hθ_j hθ_jne hθ_jPC a_j hC_jeq hDj_succ hwfT hacyc hcov v₁ v₂ hv₁ hv₂
  obtain ⟨σ₀, hσ₀, hσ₀1, hσ₀2⟩ := hprev
  obtain ⟨x₀, hx₀⟩ := hlift σ₀ hσ₀ (hstep_s.2.1.subset hσ₀1) (hstep_s.2.1.subset hσ₀2)
  let p₁ (x : γ) : {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀} :=
    ⟨⟨sol x v₁, hDs1c.2.1 y₀ (hmem x).1⟩, (hmem x).1⟩
  let p₂ (x : γ) : {a : I.domSet d y₀.val // a.val ∈ D (Fin.last s) y₀} :=
    ⟨⟨sol x v₂, hDs1c.2.1 y₀ (hmem x).2⟩, (hmem x).2⟩
  obtain ⟨x, hx_pin, hx1, hx2⟩ := central_or_pc_pair_meets_pc_pins (X := X)
    (A := (hsub_s y₀).2.2.subtypeAlg)
    (IdemAlg.isGoodPC_quotAlg_of_isPolynomiallyComplete
      ((htI y_j).subtype (hsub_j y_j).2.2) hBAF_j hCF_j hθ_j hθ_jne hθ_jPC)
    p₁ p₂ (fun u => Subtype.ext (Subtype.ext (hsol_hom u v₁)))
    (fun u => Subtype.ext (Subtype.ext (hsol_hom u v₂)))
    ρ hρ_hom hρ_rc (Quotient.mk hθ_j.setoid a_j)
    (fun b =>
      let ⟨x, hp, hv⟩ := hfib v₁ hv₁ b.val.val b.property
      ⟨x, hp, Subtype.ext (Subtype.ext hv)⟩)
    (fun b =>
      let ⟨x, hp, hv⟩ := hfib v₂ hv₂ b.val.val b.property
      ⟨x, hp, Subtype.ext (Subtype.ext hv)⟩)
    (hRest.elim (fun h => Or.inl h.2) fun ⟨hBC, θ, hθ, hθne, hθPC, a₀, hCeq⟩ =>
      Or.inr ⟨(hBC y₀).1, (hBC y₀).2, (htI y₀).subtype (hsub_s y₀).2.2,
        θ, hθ, hθne, hθPC, a₀, hCeq⟩)
    ⟨x₀, ((congrFun hx₀ v₁).symm ▸ hσ₀1 : sol x₀ v₁ ∈ C),
      ((congrFun hx₀ v₂).symm ▸ hσ₀2 : sol x₀ v₂ ∈ C)⟩
  exact ⟨sol x, hpin_sol x hx_pin, hx1, hx2⟩

end Cslib.Complexity.FinCSP
