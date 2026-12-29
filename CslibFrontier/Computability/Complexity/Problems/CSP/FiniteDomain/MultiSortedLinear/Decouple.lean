/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.DomainAlg
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSortedLinear.Defs
public import CslibFrontier.Logics.Polymorphism.PCLinear

import CslibFrontier.Logics.Polymorphism.PCLinear.HomCollapse

/-!
# Decoupling polynomially complete and prime-linear variables under cycle-consistency

This submodule proves that in a cycle-consistent multi-sorted CSP `I` with scope-bounded
constraints, an idempotent WNU polymorphism `w`, and a prime-linear WNU quotient `q` where every
variable is classified as subsingleton, `IsGoodPC`, or bijective prime-linear, every quotient
solution `y ∈ q.quotientSolutionSet d I` lifts to a full solution `σ ∈ I.solutionSet d` with
`q.projectAssignment d I σ = y`, and independently allows pinning any single `IsGoodPC` variable
`x₀` to any value `a₀ ∈ I.domSet d x₀.val` (`lift_quotientSolution_with_pc_pin`).

The proof combines two orthogonal ingredients:
1. **Cycle-consistent bijection-path transport** (`exists_bijectionTransport_assignment` from
   `CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.MultiSorted`): selects a
   domain assignment respecting all bijective constraint paths while optionally pinning `(x₀, a₀)`.
2. **Constraintwise PC/linear decoupling** (`constraint_decomp_holds`): applies
   `subdirect_pc_primeLinear_decomp` and `subsingleton_isGoodPC_parts` from
   `CslibFrontier.Logics.Polymorphism.PCLinear` to each constraint `c ∈ I.constraints` to verify
   that matching `y` on bijective prime-linear variables and respecting bijective `IsGoodPC`
   constraint steps satisfies every constraint.

## Main results

* `Cslib.Complexity.FinCSP.lift_quotientSolution_with_pc_pin`: lifts any quotient solution
  `y ∈ q.quotientSolutionSet d I` to a full solution of `I` with optional independent pinning of
  any `IsGoodPC` variable.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic.Polymorphism Cslib.Logic.Polymorphism.IdemAlg

/-! ### Internal decoupling DAG lemmas -/

/-- A prime-linear bijective variable in a WNU quotient carries a prime linear WNU domain algebra.
-/
private theorem domWNUAlg_isPrimeLinearWNU {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hq : q.IsWNUQuotient d I w) {x : Fin I.numVars}
    (hp : (q.moduli.getD x.val 0).Prime)
    (hbij : Function.Bijective (fun a : I.domSet d x.val => q.eval x.val a.val.val)) :
    (I.domWNUAlg d w hw_idem hq.2.2.1 x).IsPrimeLinearWNU :=
  ⟨hq.2.1, q.moduli.getD x.val 0, hp,
    Equiv.ofBijective (fun a : I.domSet d x.val => q.eval x.val a.val.val) hbij,
    fun a => hq.2.2.2.2 x.val x.isLt hp (fun k => (a k).val) fun k => (a k).property⟩

/-- Applying `subdirect_pc_primeLinear_decomp` constraint-by-constraint: any domain assignment `σ`
whose projection equals `y ∈ q.quotientSolutionSet d I` and that respects all single-step
`IsGoodPC` bijection edges satisfies every constraint of `I`. -/
private theorem constraint_decomp_holds {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hscope : ∀ c ∈ I.constraints, ∀ x ∈ c.scope, x < I.numVars) (hcc : I.IsCycleConsistent d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hq : q.IsWNUQuotient d I w)
    (hclass : ∀ x : Fin I.numVars,
      Subsingleton (I.domSet d x.val) ∨
      IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x) ∨
      ((q.moduli.getD x.val 0).Prime ∧
        Function.Bijective (fun a : I.domSet d x.val => q.eval x.val a.val.val)))
    {y : MultiPrimeAssignment q.linearModuli} (hy : y ∈ q.quotientSolutionSet d I)
    {σ : Fin I.numVars → Fin d}
    (hdom : ∀ x : Fin I.numVars, σ x ∈ I.domSet d x.val)
    (hproj : q.projectAssignment d I σ = y)
    (hbij : ∀ (u v : Fin I.numVars) (s : PathStep) (e : I.domSet d u.val ≃ I.domSet d v.val),
      IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 u) →
      IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 v) →
      IsBijectionPath d I u.val v.val [s] e →
      (⟨σ v, hdom v⟩ : I.domSet d v.val) = e ⟨σ u, hdom u⟩) :
    σ ∈ I.solutionSet d := by
  refine ⟨hdom, fun c hc => ?_⟩
  have hscope_c (i : Fin c.scope.length) : c.scope[i.val] < I.numVars :=
    hscope c hc _ (List.getElem_mem i.isLt)
  let var (i : Fin c.scope.length) : Fin I.numVars := ⟨c.scope[i.val], hscope_c i⟩
  let A (i : Fin c.scope.length) := I.domWNUAlg d w hw_idem hq.2.2.1 (var i)
  let R : Set (∀ i : Fin c.scope.length, I.domSet d (var i).val) :=
    {t | (fun i => (t i).val) ∈ c.relSet d}
  have hclassA (i : Fin c.scope.length) :
      ((A i).IsPolynomiallyComplete ∧ (A i).IsBinAbsFree ∧
        (A i).IsCentralFree ∧ (A i).HasTaylorTerm) ∨ (A i).IsPrimeLinearWNU := by
    rcases hclass (var i) with _ | hpc | ⟨hp, hbij_q⟩
    · exact Or.inl (subsingleton_isGoodPC_parts (A i))
    · exact Or.inl hpc.2.2
    · exact Or.inr (domWNUAlg_isPrimeLinearWNU hw_idem hq hp hbij_q)
  have hR : (IdemAlg.pi A).IsSubalg R := by
    rintro _ ⟨rfl⟩ x hx; exact hq.2.2.1.2 c hc (fun k i => (x k i).val) hx
  have hsubR (i : Fin c.scope.length) (a : I.domSet d (var i).val) : ∃ t ∈ R, t i = a :=
    let ⟨t, ht, hti⟩ := hcc.1.2 c hc i a.val a.property
    ⟨fun j => ⟨t j, hq.2.2.2.1 c hc t ht j⟩, ht, Subtype.ext hti⟩
  obtain ⟨hmemR, hpair_or_equiv⟩ := subdirect_pc_primeLinear_decomp A hclassA hR hsubR
  refine ⟨hscope_c, (hmemR fun i => ⟨σ (var i), hdom (var i)⟩).mpr ⟨fun i j hi hj => ?_, ?_⟩⟩
  · rcases hpair_or_equiv i j hi hj with hfull | ⟨e, _, heR⟩
    · exact hfull ⟨σ (var i), hdom (var i)⟩ ⟨σ (var j), hdom (var j)⟩
    · obtain ⟨u, huR, hui⟩ := hsubR i ⟨σ (var i), hdom (var i)⟩
      rcases hclass (var i) with _ | hpc_i | ⟨hp_i, hbij_i⟩
      · obtain ⟨v, hvR, hvj⟩ := hsubR j ⟨σ (var j), hdom (var j)⟩
        exact ⟨v, hvR, Subsingleton.elim _ _, hvj⟩
      · rcases hclass (var j) with _ | hpc_j | ⟨hp_j, hbij_j⟩
        · exact ⟨u, huR, hui, Subsingleton.elim _ _⟩
        · have hbp : IsBijectionPath d I (var i).val (var j).val [⟨c, i.val, j.val⟩] e := by
            refine ⟨⟨(var j).val, ⟨hc, ⟨i.isLt, rfl⟩, ⟨j.isLt, rfl⟩⟩, rfl⟩, fun a b => ?_⟩
            simp only [pathRel, Set.mem_ofPred_eq, exists_eq_right, stepRel]
            refine ⟨fun ⟨_, _, t, ht, hta, htb⟩ => Subtype.ext ?_, fun hba => ?_⟩
            · exact htb.symm.trans <| congrArg Subtype.val <|
                (heR (fun r => ⟨t r, hq.2.2.2.1 c hc t ht r⟩) ht).trans
                  (congrArg e (Subtype.ext hta))
            · obtain ⟨t, htR, hti⟩ := hsubR i a
              exact ⟨i.isLt, j.isLt, fun r => (t r).val, htR, congrArg Subtype.val hti,
                congrArg Subtype.val ((heR t htR).trans (by rw [hti, hba]))⟩
          exact ⟨u, huR, hui, (heR u huR).trans <|
            by rw [hui, hbij (var i) (var j) ⟨c, i.val, j.val⟩ e hpc_i hpc_j hbp]⟩
        · exact ((domWNUAlg_isPrimeLinearWNU hw_idem hq hp_j hbij_j).not_isPolynomiallyComplete
            hj).elim
      · exact ((domWNUAlg_isPrimeLinearWNU hw_idem hq hp_i hbij_i).not_isPolynomiallyComplete
          hi).elim
  · obtain ⟨tv, htv, htv_eq⟩ := hy.2 c hc
    refine ⟨fun i => ⟨tv i, hq.2.2.2.1 c hc tv htv i⟩, htv, fun i hi => ?_⟩
    rcases hclass (var i) with _ | hpc_i | ⟨hp_i, hbij_i⟩
    · exact Subsingleton.elim _ _
    · exact (hi.not_isPolynomiallyComplete hpc_i.2.2.1).elim
    · exact hbij_i.1 <|
        ((q.forall_linearCoord_eq_iff y hp_i.ne_zero).1 (htv_eq i)).trans
          ((q.forall_linearCoord_eq_iff y hp_i.ne_zero).1
            fun k hk => (q.projectAssignment_eq_eval σ (var i) k hk).trans (congrFun hproj k)).symm

/-! ### Cross-module public API -/

public section

/-- Unified lifting lemma for `pc_linear_decouple_spec`: lifts any `y ∈ q.quotientSolutionSet d I`
to a full solution `σ ∈ I.solutionSet d` projecting to `y`, with optional independent pinning of
any single `IsGoodPC` variable `x₀` to `a₀ ∈ I.domSet d x₀.val`. -/
theorem lift_quotientSolution_with_pc_pin {d m : ℕ} [NeZero m] {I : MultiSortedCSP}
    {q : LinearQuotientMap} {w : (Fin m → Fin d) → Fin d}
    (hscope : ∀ c ∈ I.constraints, ∀ x ∈ c.scope, x < I.numVars) (hcc : I.IsCycleConsistent d)
    (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hq : q.IsWNUQuotient d I w)
    (hclass : ∀ x : Fin I.numVars,
      Subsingleton (I.domSet d x.val) ∨
      IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x) ∨
      ((q.moduli.getD x.val 0).Prime ∧
        Function.Bijective (fun a : I.domSet d x.val => q.eval x.val a.val.val)))
    {y : MultiPrimeAssignment q.linearModuli} (hy : y ∈ q.quotientSolutionSet d I)
    (pin : Option (Σ x : Fin I.numVars,
      {a : Fin d // a ∈ I.domSet d x.val ∧ IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x)})) :
    ∃ σ ∈ I.solutionSet d, q.projectAssignment d I σ = y ∧
      ∀ x₀ a₀ ha₀ hpc₀, pin = some ⟨x₀, ⟨a₀, ha₀, hpc₀⟩⟩ → σ x₀ = a₀ := by
  classical
  have hne (x : Fin I.numVars) : (I.domSet d x.val).Nonempty :=
    ⟨(hy.1 x).choose, (hy.1 x).choose_spec.1⟩
  let pin' : Option (Σ x : Fin I.numVars, I.domSet d x.val) :=
    pin.map fun s => ⟨s.fst, ⟨s.snd.val, s.snd.property.1⟩⟩
  obtain ⟨τ, hτ_pin, hτ_bij⟩ := exists_bijectionTransport_assignment hcc hne pin'
  let σ (x : Fin I.numVars) : Fin d :=
    if IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x) then (τ x).val else (hy.1 x).choose
  have hdom (x : Fin I.numVars) : σ x ∈ I.domSet d x.val := by
    dsimp only [σ]; split_ifs <;> [exact (τ x).property; exact (hy.1 x).choose_spec.1]
  have hσ_eq_τ (x : Fin I.numVars) (hpc : IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x)) :
      (⟨σ x, hdom x⟩ : I.domSet d x.val) = τ x := Subtype.ext (ite_eq_left hpc)
  have hproj : q.projectAssignment d I σ = y := funext fun k => by
    obtain ⟨hx_mod, hmod_ne⟩ := (q.linearVars_spec.2.1 _).1 (q.getD_linearVars_mem k)
    let x : Fin I.numVars := ⟨q.linearVars.getD k.val 0, hq.1.1 ▸ hx_mod⟩
    rw [← q.projectAssignment_eq_eval σ x k rfl]
    by_cases hpc : IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 x)
    · have hp : (q.moduli.getD x.val 0).Prime := (hq.1.2 x.val x.isLt).resolve_left hmod_ne
      have heval := eq_of_hom_sum_of_isPolynomiallyComplete hpc.2.2.1
        (fun a : I.domSet d x.val => q.eval x.val a.val.val)
        (fun a => hq.2.2.2.2 x.val x.isLt hp (fun r => (a r).val) fun r => (a r).property)
        ⟨σ x, hdom x⟩ ⟨(hy.1 x).choose, (hy.1 x).choose_spec.1⟩
      exact (congrArg (fun z : ZMod _ => (z.val : ZMod q.linearModuli[k])) heval).trans
        ((hy.1 x).choose_spec.2 k rfl)
    · rw [show σ x = (hy.1 x).choose from ite_eq_right hpc]
      exact (hy.1 x).choose_spec.2 k rfl
  have hbij (u v : Fin I.numVars) (s : PathStep) (e : I.domSet d u.val ≃ I.domSet d v.val)
      (hpc_u : IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 u))
      (hpc_v : IsGoodPC (I.domWNUAlg d w hw_idem hq.2.2.1 v))
      (hbp : IsBijectionPath d I u.val v.val [s] e) :
      (⟨σ v, hdom v⟩ : I.domSet d v.val) = e ⟨σ u, hdom u⟩ := by
    rw [hσ_eq_τ v hpc_v, hσ_eq_τ u hpc_u]
    exact hτ_bij u v [s] e hbp
  refine ⟨σ, constraint_decomp_holds hscope hcc hw_idem hq hclass hy hdom hproj hbij, hproj,
    fun x₀ a₀ ha₀ hpc₀ hpin => ?_⟩
  have hτ_eq := hτ_pin x₀ ⟨a₀, ha₀⟩ (by simp only [pin', hpin, Option.map_some])
  simpa only [σ, hpc₀, ↓reduceIte] using congrArg Subtype.val hτ_eq

end

end Cslib.Complexity.FinCSP
