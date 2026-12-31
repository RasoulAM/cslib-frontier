/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Covering
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.DomainAlg
public import CslibFrontier.Logics.Polymorphism.Absorption

import CslibFrontier.Foundations.Data.List.OfFnGetD

/-!
# Path-tail coverings, self-index step pruning, and absorption propagation for multi-sorted CSPs

This module provides the path-level covering and absorption infrastructure used by
`CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible`:

1. **Trivial self-index step pruning** (`MultiSortedCSP.filter_nontrivPos_spec`): filtering out
   steps with `s.srcPos = s.dstPos` preserves `IsPath` and enlarges `pathRel d`.
2. **Term-absorption propagation** (`MultiSortedCSP.isAbsorbingInBy_pathRel_image`): under
   1-consistency and an idempotent polymorphism `w`, `t`-absorption on `J.domWNUAlg … x₀`
   propagates forward along `pathRel d p` to `J.domWNUAlg … y`.
3. **Non-vacuous path-tail coverings** (`MultiSortedCSP.exists_pathTailCovering`): given a valid
   closed path `q` at `x₀` with `∀ s ∈ q, s.srcPos ≠ s.dstPos` whose `pathRel d q` covers
   `J.domSet d x₀.val` from `B`, constructs a well-formed covering instance `J'` with covering
   morphism `φ : Fin J'.numVars → Fin J.numVars`, base embedding covering `J.IsCovering d J' incl`,
   fresh spine `v : Fin (q.length + 1) → Fin J'.numVars` from `root = v 0` to `incl x₀`, lifted
   path `q'` matching `stepRel` and `pathRel`, solution pullback along `incl`, and solution lifting
   into `σ' root ∈ B`.

Background algebraic definitions follow [Barto and Kozik][BartoKozik2012] and
[Barto, Krokhin, and Willard][BartoKrokhinWillard2017].

## Main results

* `Cslib.Complexity.FinCSP.MultiSortedCSP.filter_nontrivPos_spec`: pruning `srcPos = dstPos` steps
  preserves `IsPath` and `pathRel`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.isAbsorbingInBy_pathRel_image`: forward propagation of
  `IdemAlg.IsAbsorbingInBy` along `pathRel`.
* `Cslib.Complexity.FinCSP.MultiSortedCSP.exists_pathTailCovering`: construction of the path-tail
  covering `(J', φ, incl, root, q', v)` (with base-embedding covering `J.IsCovering d J' incl`)
  from a closed path with nontrivial step positions.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012] (background algebraic foundations).
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017] (background survey on algebraic CSPs).
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.Polymorphism

/-! ### Internal path-relation and absorption helpers -/

/-- The binary relation induced by `pathRel d p` on variable subdomains is a subalgebra of the
product of the induced domain `wnuSig m`-algebras. -/
theorem isSubalg_pathRel_domWNUAlg {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (hpoly : J.HasPolymorphism d w)
    {x₀ y : Fin J.numVars} {p : List PathStep} (hp : J.IsPath x₀.val y.val p) :
    ((J.domWNUAlg d w hw_idem hpoly x₀).prod (J.domWNUAlg d w hw_idem hpoly y)).IsSubalg
      {q : J.domSet d x₀.val × J.domSet d y.val | (q.1.val, q.2.val) ∈ pathRel d p} := by
  rintro _ ⟨rfl⟩ x hx
  exact isPolymorphism_pathRel hpoly.2 hp (fun k => fun | 0 => (x k).1.val | 1 => (x k).2.val) hx

/-! ### Internal path-tail covering construction -/

/-- Tagged finite vertex set for the path-tail covering of `J` along `q`: base copy of `J`,
`q.length` fresh spine vertices, and fresh off-spine scope-position vertices per step. -/
abbrev PathTailVertex (J : MultiSortedCSP) (q : List PathStep) : Type :=
  Fin J.numVars ⊕ Fin q.length ⊕ (Σ k : Fin q.length, Fin q[k.val].constraint.scope.length)

/-- Canonical `Equiv` enumerating `PathTailVertex J q` as `Fin N`. -/
noncomputable def pathTailEquiv (J : MultiSortedCSP) (q : List PathStep) :
    PathTailVertex J q ≃ Fin (Fintype.card (PathTailVertex J q)) :=
  Fintype.equivFin (PathTailVertex J q)

/-- Base embedding `incl : Fin J.numVars → Fin N` into the path-tail covering vertex set. -/
noncomputable def pathTailIncl (J : MultiSortedCSP) (q : List PathStep) :
    Fin J.numVars → Fin (Fintype.card (PathTailVertex J q)) :=
  fun x => pathTailEquiv J q (.inl x)

/-- Spine vertex map `v : Fin (q.length + 1) → Fin N`: fresh vertices for `k < q.length`, ending
at `incl x₀` for `k = q.length`. -/
noncomputable def pathTailV (J : MultiSortedCSP) (x₀ : Fin J.numVars) (q : List PathStep) :
    Fin (q.length + 1) → Fin (Fintype.card (PathTailVertex J q)) :=
  fun i =>
    if h : i.val < q.length then
      pathTailEquiv J q (.inr (.inl ⟨i.val, h⟩))
    else
      pathTailIncl J q x₀

/-- Covering projection `φ : Fin N → Fin J.numVars` mapping base vertices identically, spine
vertex `k` to `u k.castSucc`, and off-spine vertex `(k, r)` to `q[k].constraint.scope[r]`. -/
noncomputable def pathTailPhi (J : MultiSortedCSP) (q : List PathStep)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars) :
    Fin (Fintype.card (PathTailVertex J q)) → Fin J.numVars :=
  fun z =>
    match (pathTailEquiv J q).symm z with
    | .inl x => x
    | .inr (.inl k) => u k.castSucc
    | .inr (.inr ⟨k, r⟩) =>
      ⟨q[k.val].constraint.scope[r.val],
        hscope q[k.val] (List.getElem_mem k.isLt) _ (List.getElem_mem r.isLt)⟩

/-- Reindexed base constraint of `J` embedded into `PathTailVertex J q` via `pathTailIncl`. -/
noncomputable def pathTailBaseConstraint (J : MultiSortedCSP) (q : List PathStep)
    (c : MultiConstraint) (hc : ∀ v ∈ c.scope, v < J.numVars) : MultiConstraint :=
  { scope := List.ofFn fun i : Fin c.scope.length =>
      (pathTailIncl J q ⟨c.scope[i.val], hc _ (List.getElem_mem i.isLt)⟩).val
    tuples := c.tuples }

/-- Vertex assigned to scope position `r` of step `k` in `pathTailStepConstraint`:
`v k.castSucc` at `srcPos`, `v k.succ` at `dstPos`, and a fresh off-spine vertex elsewhere. -/
noncomputable def pathTailStepVar (J : MultiSortedCSP) (x₀ : Fin J.numVars)
    (q : List PathStep) (k : Fin q.length) (r : Fin q[k.val].constraint.scope.length) :
    Fin (Fintype.card (PathTailVertex J q)) :=
  if r.val = q[k.val].srcPos then pathTailV J x₀ q k.castSucc
  else if r.val = q[k.val].dstPos then pathTailV J x₀ q k.succ
  else pathTailEquiv J q (.inr (.inr ⟨k, r⟩))

/-- Reindexed step constraint for step `k` of `q`, placing `v k.castSucc` at `srcPos`,
`v k.succ` at `dstPos`, and fresh off-spine vertices at all other scope positions. -/
noncomputable def pathTailStepConstraint (J : MultiSortedCSP) (x₀ : Fin J.numVars)
    (q : List PathStep) (k : Fin q.length) : MultiConstraint :=
  { scope := List.ofFn fun r => (pathTailStepVar J x₀ q k r).val
    tuples := q[k.val].constraint.tuples }

/-- Full path-tail covering `MultiSortedCSP` instance for a closed path `q`. -/
noncomputable def pathTailInst (J : MultiSortedCSP) (x₀ : Fin J.numVars) (q : List PathStep)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars) : MultiSortedCSP :=
  let φ := pathTailPhi J q hscope u
  { numVars := Fintype.card (PathTailVertex J q)
    domains := List.ofFn fun z : Fin (Fintype.card (PathTailVertex J q)) =>
      J.domains.getD (φ z).val []
    constraints :=
      (J.constraints.attach.map fun ⟨c, hc⟩ =>
        pathTailBaseConstraint J q c (hJsc c hc)) ++
      List.ofFn (pathTailStepConstraint J x₀ q) }

/-- Lifted constraint path `q'` along the fresh spine of `pathTailInst`. -/
noncomputable def pathTailPath (J : MultiSortedCSP) (x₀ : Fin J.numVars) (q : List PathStep) :
    List PathStep :=
  List.ofFn fun k : Fin q.length =>
    ⟨pathTailStepConstraint J x₀ q k, q[k.val].srcPos, q[k.val].dstPos⟩

/-- Extract the intermediate spine vertices `u : Fin (q.length + 1) → Fin J.numVars` along any
valid path `q` in `J` whose constraints are scope-bounded by `J.numVars`. -/
theorem isPath_spineVars {J : MultiSortedCSP}
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    {x₀ y : Fin J.numVars} {q : List PathStep} (hq : J.IsPath x₀.val y.val q) :
    ∃ u : Fin (q.length + 1) → Fin J.numVars,
      u ⟨0, Nat.zero_lt_succ _⟩ = x₀ ∧
      u ⟨q.length, Nat.lt_succ_self _⟩ = y ∧
      ∀ k : Fin q.length, J.ValidStep q[k.val] (u k.castSucc).val (u k.succ).val := by
  induction q generalizing x₀ with
  | nil =>
    exact ⟨fun _ => x₀, rfl, Fin.ext hq, fun k => Fin.elim0 k⟩
  | cons s ps ih =>
    obtain ⟨z, hs, hps⟩ := hq
    obtain ⟨hj, hdst⟩ := hs.2.2
    have hz : z < J.numVars := hJsc s.constraint hs.1 z (hdst ▸ List.getElem_mem hj)
    obtain ⟨u', hu'0, hu'L, hu'step⟩ := ih (x₀ := ⟨z, hz⟩) hps
    refine ⟨Fin.cons x₀ u', rfl, hu'L, fun k => ?_⟩
    refine Fin.cases ?_ (fun k' => hu'step k') k
    rw [Fin.mk_zero] at hu'0
    simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      List.getElem_cons_zero, hu'0] using hs

/-- Unpack membership `(a, b) ∈ pathRel d q` into spine values `val : Fin (q.length + 1) → Fin d`
and witnessing step tuples along every step of `q`. -/
theorem exists_pathRel_tuples {d : ℕ} {q : List PathStep} {a b : Fin d}
    (hab : (a, b) ∈ pathRel d q) :
    ∃ val : Fin (q.length + 1) → Fin d,
      val ⟨0, Nat.zero_lt_succ _⟩ = a ∧
      val ⟨q.length, Nat.lt_succ_self _⟩ = b ∧
      ∀ k : Fin q.length,
        ∃ (hi : q[k.val].srcPos < q[k.val].constraint.scope.length)
          (hj : q[k.val].dstPos < q[k.val].constraint.scope.length)
          (t : Fin q[k.val].constraint.scope.length → Fin d),
          t ∈ q[k.val].constraint.relSet d ∧
          t ⟨q[k.val].srcPos, hi⟩ = val k.castSucc ∧
          t ⟨q[k.val].dstPos, hj⟩ = val k.succ := by
  induction q generalizing a with
  | nil =>
    cases hab
    exact ⟨fun _ => b, rfl, rfl, fun k => Fin.elim0 k⟩
  | cons s ps ih =>
    obtain ⟨c, ⟨hi, hj, t, ht, h1, h2⟩, hrest⟩ := hab
    obtain ⟨val', h0, hL, hsteps⟩ := ih hrest
    refine ⟨Fin.cons a val', rfl, hL, fun k => Fin.cases ?_ (fun k' => hsteps k') k⟩
    exact ⟨hi, hj, t, ht, h1, h2.trans h0.symm⟩

/-- Any chain of valid steps indexed along `v : Fin (q'.length + 1) → ℕ` forms a valid constraint
path from `v 0` to `v q'.length`. -/
theorem isPath_of_validStep_chain {J' : MultiSortedCSP} {q' : List PathStep}
    (v : Fin (q'.length + 1) → ℕ)
    (hstep : ∀ k : Fin q'.length, J'.ValidStep q'[k.val] (v k.castSucc) (v k.succ)) :
    J'.IsPath (v ⟨0, Nat.zero_lt_succ _⟩) (v ⟨q'.length, Nat.lt_succ_self _⟩) q' := by
  induction q' with
  | nil => rfl
  | cons _ _ ih =>
    exact ⟨v (Fin.succ ⟨0, Nat.zero_lt_succ _⟩), hstep ⟨0, Nat.zero_lt_succ _⟩,
      ih (fun i => v i.succ) (fun k => hstep k.succ)⟩

/-- Two paths of equal length with identical per-step `stepRel` induce identical `pathRel`. -/
theorem pathRel_eq_of_stepRel_eq {d : ℕ} {q' q : List PathStep}
    (hlen : q'.length = q.length)
    (hstep : ∀ k : Fin q.length, stepRel d (q'[k.val]'(hlen.symm ▸ k.isLt)) = stepRel d q[k.val]) :
    pathRel d q' = pathRel d q := by
  induction q generalizing q' with
  | nil =>
    cases List.eq_nil_of_length_eq_zero hlen
    rfl
  | cons s ps ih =>
    cases q' with
    | nil => cases hlen
    | cons s' ps' =>
      have hs : stepRel d s' = stepRel d s := hstep ⟨0, Nat.zero_lt_succ _⟩
      have hps : pathRel d ps' = pathRel d ps :=
        ih (Nat.succ.inj hlen) fun k => hstep k.succ
      simp only [pathRel, hs, hps]

/-- `pathTailPhi` is a left inverse to `pathTailIncl`. -/
theorem pathTailPhi_incl {J : MultiSortedCSP} {q : List PathStep}
    {hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars}
    {u : Fin (q.length + 1) → Fin J.numVars} (x : Fin J.numVars) :
    pathTailPhi J q hscope u (pathTailIncl J q x) = x := by
  simp only [pathTailPhi, pathTailIncl, Equiv.symm_apply_apply]

/-- Every vertex `z` of `pathTailInst` inherits its domain set from `pathTailPhi ... z`. -/
theorem pathTailInst_domSet {d : ℕ} {J : MultiSortedCSP} (x₀ : Fin J.numVars)
    (q : List PathStep)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars)
    (z : Fin (Fintype.card (PathTailVertex J q))) :
    (pathTailInst J x₀ q hJsc hscope u).domSet d z.val =
      J.domSet d (pathTailPhi J q hscope u z).val := by
  simp only [MultiSortedCSP.domSet, pathTailInst, List.getD_ofFn_eq_dite, z.isLt, ↓reduceDIte]

/-- Well-formedness, covering morphism, spine injectivity, and disjointness from `Set.range incl`
for `pathTailInst`. -/
theorem pathTailInst_wellFormed_and_covering {d : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (x₀ : Fin J.numVars)
    (q : List PathStep)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars)
    (hu0 : u ⟨0, Nat.zero_lt_succ _⟩ = x₀)
    (huL : u ⟨q.length, Nat.lt_succ_self _⟩ = x₀)
    (hustep : ∀ k : Fin q.length, J.ValidStep q[k.val] (u k.castSucc).val (u k.succ).val) :
    let J' := pathTailInst J x₀ q hJsc hscope u
    let φ := pathTailPhi J q hscope u
    let incl := pathTailIncl J q
    let v := pathTailV J x₀ q
    let root := v ⟨0, Nat.zero_lt_succ _⟩
    J'.WellFormed d ∧
    J'.IsCovering d J φ ∧
    (∀ x : Fin J.numVars, φ (incl x) = x) ∧
    φ root = x₀ ∧
    Function.Injective v ∧
    v ⟨0, Nat.zero_lt_succ _⟩ = root ∧
    v ⟨q.length, Nat.lt_succ_self _⟩ = incl x₀ ∧
    (∀ k : Fin q.length, ∀ x : Fin J.numVars, v k.castSucc ≠ incl x) := by
  intro J' φ incl v root
  have hφ_incl : ∀ x : Fin J.numVars, φ (incl x) = x := pathTailPhi_incl
  have hv_cast (k : Fin q.length) : v k.castSucc = pathTailEquiv J q (.inr (.inl k)) := by
    simp only [v, pathTailV, Fin.val_castSucc, k.isLt, ↓reduceDIte]
  have hv_last : v (Fin.last q.length) = incl x₀ := by
    simp only [v, pathTailV, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, incl]
  have hv_ne_incl (k : Fin q.length) (x : Fin J.numVars) : v k.castSucc ≠ incl x := fun h => by
    cases (pathTailEquiv J q).injective (hv_cast k ▸ h)
  have hφ_v (i : Fin (q.length + 1)) : φ (pathTailV J x₀ q i) = u i :=
    Fin.lastCases ((congrArg φ hv_last).trans ((hφ_incl x₀).trans huL.symm))
      (fun _ => by
        simp only [φ, pathTailPhi, pathTailV, Fin.val_castSucc, Fin.isLt, ↓reduceDIte,
          Equiv.symm_apply_apply]) i
  have hv_inj : Function.Injective v := fun i j hij => by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · rfl
    · exact absurd (hij.symm.trans hv_last) (hv_ne_incl _ x₀)
    · exact absurd (hij.trans hv_last) (hv_ne_incl _ x₀)
    · rw [hv_cast, hv_cast] at hij
      exact congrArg Fin.castSucc (Sum.inl.inj (Sum.inr.inj ((pathTailEquiv J q).injective hij)))
  have hmk_map {a b : ℕ} {z : Fin J'.numVars} (hab : a = z.val) (hb : (φ z).val = b) :
      ∃ hx : a < J'.numVars, (φ ⟨a, hx⟩).val = b :=
    ⟨hab.symm ▸ z.isLt, (congrArg (fun w => (φ w).val) (Fin.ext hab)).trans hb⟩
  have hwf_J' : J'.WellFormed d := by
    refine ⟨List.length_ofFn, fun dom hdom a ha => ?_, fun c' hc' => ?_⟩
    · obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hdom
      have hlt : (φ z).val < J.domains.length := hwf.1.symm ▸ (φ z).isLt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at ha
      exact hwf.2.1 _ (List.getElem_mem hlt) a ha
    · rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
        exact ⟨fun _ hw => (List.mem_ofFn.mp hw).elim fun _ h => h ▸ Fin.isLt _, fun t ht => by
          simpa only [pathTailBaseConstraint, List.length_ofFn] using (hwf.2.2 c hc).2 t ht⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc'
        exact ⟨fun _ hw => (List.mem_ofFn.mp hw).elim fun _ h => h ▸ Fin.isLt _, fun t ht => by
          simpa only [pathTailStepConstraint, List.length_ofFn] using
            (hwf.2.2 _ (hustep k).1).2 t ht⟩
  have hcov_J' : J'.IsCovering d J φ := by
    refine ⟨pathTailInst_domSet x₀ q hJsc hscope u, fun c' hc' => ?_⟩
    rcases List.mem_append.mp hc' with hc' | hc'
    · obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
      have hlen : c.scope.length = (pathTailBaseConstraint J q c (hJsc c hc)).scope.length :=
        List.length_ofFn.symm
      exact ⟨c, hc, hlen, fun i => hmk_map (List.getElem_ofFn i.isLt)
        (congrArg Fin.val (hφ_incl _)), fun t => mem_relSet_mk_iff hlen.symm t⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc'
      have hlen : q[k.val].constraint.scope.length =
          (pathTailStepConstraint J x₀ q k).scope.length := List.length_ofFn.symm
      refine ⟨q[k.val].constraint, (hustep k).1, hlen, fun r =>
        hmk_map (List.getElem_ofFn r.isLt) ?_, fun t => mem_relSet_mk_iff hlen.symm t⟩
      dsimp only [pathTailStepVar]
      split_ifs with h1 h2
      · simpa only [hφ_v k.castSucc, h1] using (hustep k).2.1.choose_spec.symm
      · simpa only [hφ_v k.succ, h2] using (hustep k).2.2.choose_spec.symm
      · simp only [φ, pathTailPhi, Equiv.symm_apply_apply]
  exact ⟨hwf_J', hcov_J', hφ_incl, (hφ_v ⟨0, Nat.zero_lt_succ _⟩).trans hu0,
    hv_inj, rfl, hv_last, hv_ne_incl⟩

/-- Valid-step, `stepRel`, `IsPath`, and `pathRel` specification of `pathTailPath` inside
`pathTailInst`. -/
theorem pathTailInst_path_spec {d : ℕ} {J : MultiSortedCSP}
    (x₀ : Fin J.numVars) (q : List PathStep)
    (hneq : ∀ s ∈ q, s.srcPos ≠ s.dstPos)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars)
    (hustep : ∀ k : Fin q.length, J.ValidStep q[k.val] (u k.castSucc).val (u k.succ).val) :
    let J' := pathTailInst J x₀ q hJsc hscope u
    let incl := pathTailIncl J q
    let v := pathTailV J x₀ q
    let root := v ⟨0, Nat.zero_lt_succ _⟩
    let q' := pathTailPath J x₀ q
    ∃ hq'len : q'.length = q.length,
      (∀ k : Fin q.length,
        J'.ValidStep (q'[k.val]'(hq'len.symm ▸ k.isLt)) (v k.castSucc).val (v k.succ).val ∧
        stepRel d (q'[k.val]'(hq'len.symm ▸ k.isLt)) = stepRel d q[k.val]) ∧
      J'.IsPath root.val (incl x₀).val q' ∧
      pathRel d q' = pathRel d q := by
  intro J' incl v root q'
  have hq'len : q'.length = q.length := List.length_ofFn
  have hsteps : ∀ k : Fin q.length,
      J'.ValidStep (q'[k.val]'(hq'len.symm ▸ k.isLt)) (v k.castSucc).val (v k.succ).val ∧
      stepRel d (q'[k.val]'(hq'len.symm ▸ k.isLt)) = stepRel d q[k.val] := by
    intro k
    have hget : q'[k.val]'(hq'len.symm ▸ k.isLt) =
        ⟨pathTailStepConstraint J x₀ q k, q[k.val].srcPos, q[k.val].dstPos⟩ :=
      List.getElem_ofFn (hq'len.symm ▸ k.isLt)
    have hlen : (pathTailStepConstraint J x₀ q k).scope.length =
        q[k.val].constraint.scope.length :=
      List.length_ofFn
    have hrel (t : Fin q[k.val].constraint.scope.length → Fin d) :
        t ∈ q[k.val].constraint.relSet d ↔
          (fun r : Fin (pathTailStepConstraint J x₀ q k).scope.length => t (r.cast hlen)) ∈
            (pathTailStepConstraint J x₀ q k).relSet d :=
      mem_relSet_mk_iff hlen.symm t
    rw [hget]
    obtain ⟨_, ⟨hi, _⟩, ⟨hj, _⟩⟩ := hustep k
    have hsrc_ne_dst : q[k.val].dstPos ≠ q[k.val].srcPos :=
      (hneq q[k.val] (List.getElem_mem k.isLt)).symm
    refine ⟨⟨List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩),
        ⟨hlen.symm ▸ hi, ?_⟩, ⟨hlen.symm ▸ hj, ?_⟩⟩, ?_⟩
    · simp only [pathTailStepConstraint, pathTailStepVar, List.getElem_ofFn, ↓reduceIte, v]
    · simp only [pathTailStepConstraint, pathTailStepVar, List.getElem_ofFn, hsrc_ne_dst,
        ↓reduceIte, v]
    · ext p
      constructor
      · rintro ⟨_, _, t', ht', h1, h2⟩
        exact ⟨hi, hj, fun r => t' (r.cast hlen.symm), (hrel _).mpr ht', h1, h2⟩
      · rintro ⟨_, _, t, ht, h1, h2⟩
        exact ⟨hlen.symm ▸ hi, hlen.symm ▸ hj, fun r => t (r.cast hlen),
          (hrel t).mp ht, h1, h2⟩
  have hpath : J'.IsPath root.val (incl x₀).val q' := by
    have hp := isPath_of_validStep_chain (J' := J') (q' := q')
      (fun i => (v ⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ (hq'len ▸ i.isLt))⟩).val)
      (fun k => (hsteps ⟨k.val, hq'len ▸ k.isLt⟩).1)
    have hend : (v ⟨q'.length, Nat.lt_succ_of_le hq'len.le⟩).val = (incl x₀).val := by
      have hcast : (⟨q'.length, Nat.lt_succ_of_le hq'len.le⟩ : Fin (q.length + 1)) =
          ⟨q.length, Nat.lt_succ_self _⟩ := Fin.ext hq'len
      rw [hcast]
      simp only [v, pathTailV, Nat.lt_irrefl, ↓reduceDIte, incl]
    rw [hend] at hp
    exact hp
  exact ⟨hq'len, hsteps, hpath, pathRel_eq_of_stepRel_eq hq'len fun k => (hsteps k).2⟩

/-- Solution pullback along `pathTailIncl` and solution lifting into `σ' root ∈ B` for
`pathTailInst`. -/
theorem pathTailInst_solution_lift {d : ℕ} {J : MultiSortedCSP}
    (hdom_tup : ∀ c ∈ J.constraints, ∀ t ∈ c.relSet d,
      ∀ i : Fin c.scope.length, t i ∈ J.domSet d c.scope[i.val])
    (x₀ : Fin J.numVars) (q : List PathStep)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars)
    (hustep : ∀ k : Fin q.length, J.ValidStep q[k.val] (u k.castSucc).val (u k.succ).val)
    {B : Set (Fin d)}
    (hcovB : ∀ b ∈ J.domSet d x₀.val, ∃ a ∈ B, (a, b) ∈ pathRel d q) :
    let J' := pathTailInst J x₀ q hJsc hscope u
    let incl := pathTailIncl J q
    let root := pathTailV J x₀ q ⟨0, Nat.zero_lt_succ _⟩
    (∀ σ ∈ J'.solutionSet d, (σ ∘ incl) ∈ J.solutionSet d) ∧
    (∀ σ ∈ J.solutionSet d, ∃ σ' ∈ J'.solutionSet d,
      σ' ∘ incl = σ ∧ σ' root ∈ B) := by
  let J' := pathTailInst J x₀ q hJsc hscope u
  have hdom := pathTailInst_domSet (d := d) x₀ q hJsc hscope u
  have hofFn {c : MultiConstraint} {f : Fin c.scope.length → Fin J'.numVars}
      {τ : Fin J'.numVars → Fin d} {t : Fin c.scope.length → Fin d} (heq : ∀ i, τ (f i) = t i)
      (hsc : ∀ i : Fin (List.ofFn fun j => (f j).val).length,
        (List.ofFn fun j => (f j).val)[i.val] < J'.numVars) :
      (fun i => τ ⟨(List.ofFn fun j => (f j).val)[i.val], hsc i⟩) ∈
        (⟨List.ofFn fun j => (f j).val, c.tuples⟩ : MultiConstraint).relSet d ↔ t ∈ c.relSet d :=
    ((funext fun i : Fin (List.ofFn fun j => (f j).val).length =>
      (congrArg τ (Fin.ext (List.getElem_ofFn i.isLt))).trans (heq _)) :
      (fun i => τ ⟨(List.ofFn fun j => (f j).val)[i.val], hsc i⟩) =
        fun i => t (i.cast List.length_ofFn)) ▸
      (mem_relSet_mk_iff List.length_ofFn.symm t).symm
  refine ⟨fun σ hσ => ⟨fun x => ?_, fun c hc => ?_⟩, fun σ hσ => ?_⟩
  · have hx := hσ.1 (pathTailIncl J q x)
    rwa [hdom, pathTailPhi_incl] at hx
  · obtain ⟨hsc', ht'⟩ := hσ.2 (pathTailBaseConstraint J q c (hJsc c hc))
      (List.mem_append_left _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩))
    exact ⟨fun i => hJsc c hc _ (List.getElem_mem i.isLt),
      (hofFn (τ := σ) (fun _ => rfl) hsc').mp ht'⟩
  · obtain ⟨a, haB, hab⟩ := hcovB (σ x₀) (hσ.1 x₀)
    obtain ⟨val, hval0, hvalL, hsteps⟩ := exists_pathRel_tuples hab
    choose hi hj tup htup hsrc hdst using hsteps
    let σ' : Fin J'.numVars → Fin d := fun z =>
      match (pathTailEquiv J q).symm z with
      | .inl x => σ x
      | .inr (.inl k) => val k.castSucc
      | .inr (.inr ⟨k, r⟩) => tup k r
    have hσ'_incl (x : Fin J.numVars) : σ' (pathTailIncl J q x) = σ x := by
      simp only [σ', pathTailIncl, Equiv.symm_apply_apply]
    have hσ'_v (j : Fin (q.length + 1)) : σ' (pathTailV J x₀ q j) = val j :=
      Fin.lastCases
        (by simp only [pathTailV, Nat.lt_irrefl, ↓reduceDIte, hσ'_incl, Fin.last, hvalL])
        (fun k => by
          simp only [σ', pathTailV, Fin.val_castSucc, k.isLt, ↓reduceDIte, Equiv.symm_apply_apply])
        j
    refine ⟨σ', ⟨fun z => ?_, fun c' hc' => ?_⟩, funext hσ'_incl,
      (hσ'_v ⟨0, Nat.zero_lt_succ _⟩).trans hval0 ▸ haB⟩
    · rw [hdom z]
      rcases hz : (pathTailEquiv J q).symm z with x | k | ⟨k, r⟩
      · simpa only [σ', pathTailPhi, hz] using hσ.1 x
      · have hmem := hdom_tup _ (hustep k).1 _ (htup k) ⟨q[k.val].srcPos, hi k⟩
        rw [hsrc k, (hustep k).2.1.choose_spec] at hmem
        simpa only [σ', pathTailPhi, hz] using hmem
      · simpa only [σ', pathTailPhi, hz] using hdom_tup _ (hustep k).1 _ (htup k) r
    · rcases List.mem_append.mp hc' with hcBase | hcStep
      · obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hcBase
        obtain ⟨hsc, ht⟩ := hσ.2 c hc
        exact ⟨fun i => (List.getElem_ofFn i.isLt).trans_lt (Fin.isLt _),
          (hofFn (fun i => hσ'_incl ⟨c.scope[i.val], hsc i⟩) _).mpr ht⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hcStep
        refine ⟨fun i => (List.getElem_ofFn i.isLt).trans_lt (Fin.isLt _),
          (hofFn (f := pathTailStepVar J x₀ q k) (fun r => ?_) _).mpr (htup k)⟩
        dsimp only [pathTailStepVar]
        split_ifs with h1 h2
        · exact (hσ'_v _).trans ((hsrc k).symm.trans (congrArg (tup k) (Fin.ext h1.symm)))
        · exact (hσ'_v _).trans ((hdst k).symm.trans (congrArg (tup k) (Fin.ext h2.symm)))
        · simp only [σ', Equiv.symm_apply_apply]

/-- The base embedding `pathTailIncl J q` is a covering morphism from `J` into `pathTailInst`. -/
theorem pathTailInst_incl_isCovering {d : ℕ} {J : MultiSortedCSP} (x₀ : Fin J.numVars)
    (q : List PathStep)
    (hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars)
    (hscope : ∀ s ∈ q, ∀ v ∈ s.constraint.scope, v < J.numVars)
    (u : Fin (q.length + 1) → Fin J.numVars) :
    J.IsCovering d (pathTailInst J x₀ q hJsc hscope u) (pathTailIncl J q) := by
  refine ⟨fun x => ((pathTailInst_domSet x₀ q hJsc hscope u _).trans
    (congrArg (fun v => J.domSet d v.val) (pathTailPhi_incl x))).symm, fun c hc => ?_⟩
  refine ⟨pathTailBaseConstraint J q c (hJsc c hc),
    List.mem_append_left _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩),
    List.length_ofFn,
    fun i => ⟨hJsc c hc _ (List.getElem_mem i.isLt),
      by simp only [pathTailBaseConstraint, List.getElem_ofFn]⟩,
    fun t => mem_relSet_mk_iff List.length_ofFn.symm t⟩

/-! ### Public cross-module path-covering API -/

public section

/-- Filtering out trivial self-index steps (`s.srcPos = s.dstPos`) from a valid constraint path
preserves path validity and retains every pair in `pathRel d p`. -/
theorem MultiSortedCSP.filter_nontrivPos_spec {d : ℕ} {J : MultiSortedCSP}
    {x y : ℕ} {p : List PathStep} (hp : J.IsPath x y p) :
    let q := p.filter (fun s => decide (s.srcPos ≠ s.dstPos))
    J.IsPath x y q ∧
    (∀ s ∈ q, s.srcPos ≠ s.dstPos) ∧
    pathRel d p ⊆ pathRel d q := by
  induction p generalizing x with
  | nil =>
    exact ⟨hp, (fun _ h => nomatch h), Set.Subset.rfl⟩
  | cons s ps ih =>
    rcases hp with ⟨z, hs, hps⟩
    obtain ⟨hqpath, hqne, hqsub⟩ := ih hps
    by_cases h : s.srcPos = s.dstPos
    · simp only [List.filter_cons, ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      have hxz : x = z := by
        rcases hs with ⟨_, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩
        simp only [h] at hsrc
        exact hsrc.symm.trans hdst
      refine ⟨hxz ▸ hqpath, hqne, ?_⟩
      rintro ⟨a, b⟩ ⟨c, ⟨hi, hj, t, _, h1, h2⟩, hcb⟩
      simp only [h] at h1
      exact hqsub ((h1.symm.trans h2) ▸ hcb)
    · simp only [List.filter_cons, ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte]
      refine ⟨⟨z, hs, hqpath⟩, ?_, ?_⟩
      · intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact h
        · exact hqne s' hs'
      · rintro ⟨a, b⟩ ⟨c, hac, hcb⟩
        exact ⟨c, hac, hqsub hcb⟩

/-- Under 1-consistency and an idempotent `m`-ary polymorphism `w`, `t`-absorption on
`J.domWNUAlg d w hw_idem hpoly x₀` propagates forward along any valid path `p` from `x₀` to `y`
onto the `pathRel d p`-image of `B`. -/
theorem MultiSortedCSP.isAbsorbingInBy_pathRel_image
    {d m : ℕ} [NeZero m] {J : MultiSortedCSP}
    {w : (Fin m → Fin d) → Fin d} (hw_idem : ∀ a : Fin d, w (fun _ => a) = a)
    (h1c : J.Is1Consistent d) (hpoly : J.HasPolymorphism d w)
    {x₀ y : Fin J.numVars} {p : List PathStep} (hp : J.IsPath x₀.val y.val p)
    {B : Set (Fin d)} {k : ℕ} {t : (IdemAlg.wnuSig m).toLanguage.Term (Fin k)}
    (hBabs : (J.domWNUAlg d w hw_idem hpoly x₀).IsAbsorbingInBy t
      {a : J.domSet d x₀.val | a.val ∈ B} Set.univ) :
    (J.domWNUAlg d w hw_idem hpoly y).IsAbsorbingInBy t
      {b : J.domSet d y.val | ∃ a ∈ B, (a, b.val) ∈ pathRel d p} Set.univ := by
  let R : SetRel (J.domSet d x₀.val) (J.domSet d y.val) :=
    {q | (q.1.val, q.2.val) ∈ pathRel d p}
  have hR : ((J.domWNUAlg d w hw_idem hpoly x₀).prod
      (J.domWNUAlg d w hw_idem hpoly y)).IsSubalg R :=
    isSubalg_pathRel_domWNUAlg hw_idem hpoly hp
  have hdom : ∀ {b : J.domSet d y.val} {a : Fin d},
      (a, b.val) ∈ pathRel d p → a ∈ J.domSet d x₀.val := fun {b _} hab =>
    mem_domSet_of_mem_pathRel h1c hp.reverse b.property (mem_pathRel_reverse_iff.mpr hab)
  have hR2 : ∀ b : J.domSet d y.val, ∃ a : J.domSet d x₀.val, (a, b) ∈ R := fun b =>
    let ⟨a, ha⟩ := exists_mem_pathRel_of_is1Consistent h1c hp.reverse b.property
    let hab : (a, b.val) ∈ pathRel d p := mem_pathRel_reverse_iff.mp ha
    ⟨⟨a, hdom hab⟩, hab⟩
  have hset : {b : J.domSet d y.val | ∃ c ∈ {a : J.domSet d x₀.val | a.val ∈ B}, (c, b) ∈ R} =
      {b : J.domSet d y.val | ∃ a ∈ B, (a, b.val) ∈ pathRel d p} :=
    Set.ext fun _ => ⟨fun ⟨c, hcB, hcb⟩ => ⟨c.val, hcB, hcb⟩,
      fun ⟨a, haB, hab⟩ => ⟨⟨a, hdom hab⟩, haB, hab⟩⟩
  exact hset ▸ hBabs.image_right hR hR2

/-- Construct a well-formed path-tail covering `(J', φ, incl, root, q', v)` of `J` from any valid
closed path `q` at `x₀` with `∀ s ∈ q, s.srcPos ≠ s.dstPos` whose `pathRel d q` covers
`J.domSet d x₀.val` from `B`, attaching a fresh spine `v` disjoint from `Set.range incl` on all
steps of `q`, ending at `incl x₀`, and exposing the forward embedding `J.IsCovering d J' incl`. -/
theorem MultiSortedCSP.exists_pathTailCovering
    {d : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d)
    (hdom_tup : ∀ c ∈ J.constraints, ∀ t ∈ c.relSet d,
      ∀ i : Fin c.scope.length, t i ∈ J.domSet d c.scope[i.val])
    (x₀ : Fin J.numVars)
    (q : List PathStep) (hq : J.IsPath x₀.val x₀.val q)
    (hneq : ∀ s ∈ q, s.srcPos ≠ s.dstPos)
    {B : Set (Fin d)}
    (hcovB : ∀ b ∈ J.domSet d x₀.val, ∃ a ∈ B, (a, b) ∈ pathRel d q) :
    ∃ (J' : MultiSortedCSP) (φ : Fin J'.numVars → Fin J.numVars)
      (incl : Fin J.numVars → Fin J'.numVars) (root : Fin J'.numVars)
      (q' : List PathStep) (hq'len : q'.length = q.length)
      (v : Fin (q.length + 1) → Fin J'.numVars),
      J'.WellFormed d ∧
      J'.IsCovering d J φ ∧
      J.IsCovering d J' incl ∧
      (∀ x : Fin J.numVars, φ (incl x) = x) ∧
      φ root = x₀ ∧
      Function.Injective v ∧
      v ⟨0, Nat.zero_lt_succ _⟩ = root ∧
      v ⟨q.length, Nat.lt_succ_self _⟩ = incl x₀ ∧
      (∀ k : Fin q.length,
        J'.ValidStep (q'[k.val]'(hq'len.symm ▸ k.isLt)) (v k.castSucc).val (v k.succ).val ∧
        stepRel d (q'[k.val]'(hq'len.symm ▸ k.isLt)) = stepRel d q[k.val] ∧
        (∀ x : Fin J.numVars, v k.castSucc ≠ incl x)) ∧
      J'.IsPath root.val (incl x₀).val q' ∧
      pathRel d q' = pathRel d q ∧
      (∀ σ ∈ J'.solutionSet d, (σ ∘ incl) ∈ J.solutionSet d) ∧
      (∀ σ ∈ J.solutionSet d, ∃ σ' ∈ J'.solutionSet d,
        σ' ∘ incl = σ ∧ σ' root ∈ B) := by
  have hJsc : ∀ c ∈ J.constraints, ∀ v ∈ c.scope, v < J.numVars :=
    fun c hc => (hwf.2.2 c hc).1
  obtain ⟨u, hu0, huL, hustep⟩ := isPath_spineVars hJsc hq
  have hscope : ∀ t ∈ q, ∀ v ∈ t.constraint.scope, v < J.numVars := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact hJsc _ (hustep ⟨i, hi⟩).1
  obtain ⟨hwf', hcov, hφ_incl, hφ_root, hv_inj, hv0, hvL, hv_ne_incl⟩ :=
    pathTailInst_wellFormed_and_covering hwf x₀ q hJsc hscope u hu0 huL hustep
  obtain ⟨hq'len, hsteps, hpath, hpathRel⟩ :=
    pathTailInst_path_spec x₀ q hneq hJsc hscope u hustep
  obtain ⟨hpull, hlift⟩ :=
    pathTailInst_solution_lift hdom_tup x₀ q hJsc hscope u hustep hcovB
  exact ⟨pathTailInst J x₀ q hJsc hscope u,
    pathTailPhi J q hscope u,
    pathTailIncl J q,
    pathTailV J x₀ q ⟨0, Nat.zero_lt_succ _⟩,
    pathTailPath J x₀ q,
    hq'len,
    pathTailV J x₀ q,
    hwf', hcov, pathTailInst_incl_isCovering x₀ q hJsc hscope u,
    hφ_incl, hφ_root, hv_inj, hv0, hvL,
    fun k => ⟨(hsteps k).1, (hsteps k).2, hv_ne_incl k⟩,
    hpath, hpathRel, hpull, hlift⟩

end

end Cslib.Complexity.FinCSP
