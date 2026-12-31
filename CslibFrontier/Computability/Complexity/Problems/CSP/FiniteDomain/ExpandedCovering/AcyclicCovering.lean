/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Covering

import CslibFrontier.Foundations.Data.List.OfFnGetD
import Mathlib.Data.List.GetD

/-!
# Acyclic Tree-Unrolling Coverings of Rooted Path Families

This internal support module constructs an acyclic covering `MultiSortedCSP` realizing any finite
family of valid constraint paths `ps : Fin r → List PathStep` starting at a common root variable
`x₀ : Fin J.numVars`:

* Starting from a single root variable `0` mapped to `x₀` with no constraints (`TreeCovering.root`),
  each path step (`TreeCovering.addStep`) prepends a fresh copy of `s.constraint` with identical
  tuple table and reserves `s.constraint.scope.length` new variables starting at the old count `n`:
  `s.srcPos` maps to the current vertex `cur < n`, and every `i ≠ s.srcPos` maps to `n + i`
  (leaving `n + s.srcPos` as an isolated variable carrying `J`'s nonempty domain at `s.srcPos` so
  `isLocallyNonempty = true` is preserved).
* Ranking variable `x` by odd `2 * x.val + 1` and constraint `k` (inserted at old variable count
  `alloc k`) by even `2 * alloc k` forces every vertex of `incidenceGraph` to admit at most one
  lower-ranked neighbor, yielding `incidenceGraph.IsAcyclic` (`TreeCovering.isAcyclic`).

## Main definitions

No public definitions; `TreeCovering` is module-internal.

## Main results

* `Cslib.Complexity.FinCSP.exists_acyclic_covering_of_paths_core`: constructs a well-formed,
  locally nonempty, acyclic covering `(T, φ)` of `J` realizing a finite family of paths from `x₀`
  with exact `pathRel` equality (without requiring 1-consistency).

## References

* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

namespace Cslib.Complexity.FinCSP

/-- Incremental rooted tree-covering state tracking disjoint allocated variable blocks
`[alloc k, alloc k + width k)` and the unique parent variable `parent k < alloc k` of each
prepended constraint `k`. -/
structure TreeCovering (d : ℕ) (J : MultiSortedCSP) where
  numVars : ℕ
  constraints : List MultiConstraint
  phi : Fin numVars → Fin J.numVars
  alloc : Fin constraints.length → ℕ
  parent : Fin constraints.length → ℕ
  width : Fin constraints.length → ℕ
  cwf : ∀ c ∈ constraints, c.WellFormed d numVars
  cloc : ∀ c ∈ constraints, (!c.tuples.isEmpty) = true
  ccov : ∀ c ∈ constraints, ∃ c' ∈ J.constraints, ∃ hlen : c'.scope.length = c.scope.length,
    (∀ i : Fin c.scope.length, ∃ hx : c.scope[i.val] < numVars,
      (phi ⟨c.scope[i.val], hx⟩).val = c'.scope[i.val]'(hlen.symm ▸ i.isLt)) ∧
    (∀ t : Fin c.scope.length → Fin d,
      t ∈ c.relSet d ↔ (fun i : Fin c'.scope.length => t (i.cast hlen)) ∈ c'.relSet d)
  parent_lt : ∀ k, parent k < alloc k
  block_le : ∀ k, alloc k + width k ≤ numVars
  alloc_disjoint : ∀ j k : Fin constraints.length, j ≠ k →
    alloc j + width j ≤ alloc k ∨ alloc k + width k ≤ alloc j
  scope_mem : ∀ (k : Fin constraints.length) (x : ℕ),
    x ∈ constraints[k.val].scope →
      x = parent k ∨ (alloc k ≤ x ∧ x < alloc k + width k)

/-- The `MultiSortedCSP` realized by a `TreeCovering`, pulling every variable's domain list back
from `J` along `tc.phi`. -/
def TreeCovering.inst {d : ℕ} {J : MultiSortedCSP} (tc : TreeCovering d J) : MultiSortedCSP :=
  ⟨tc.numVars, List.ofFn fun y : Fin tc.numVars => J.domains.getD (tc.phi y).val [], tc.constraints⟩

/-- Valid paths are preserved verbatim when constraints are only added. -/
theorem isPath_mono_constraints {I I' : MultiSortedCSP}
    (hsub : ∀ c ∈ I.constraints, c ∈ I'.constraints) {x y : ℕ} {p : List PathStep}
    (hp : I.IsPath x y p) : I'.IsPath x y p := by
  induction p generalizing x with
  | nil => exact hp
  | cons s ps ih =>
    obtain ⟨z, ⟨hc, h1, h2⟩, hps⟩ := hp
    exact ⟨z, ⟨hsub s.constraint hc, h1, h2⟩, ih hps⟩

/-- The bipartite incidence graph of any `TreeCovering` is acyclic: ranking variable `x` as
`2 * x.val + 1` and constraint `k` as `2 * alloc k`, no vertex admits two distinct neighbors of
weakly smaller rank. -/
theorem TreeCovering.isAcyclic {d : ℕ} {J : MultiSortedCSP} (tc : TreeCovering d J) :
    tc.inst.incidenceGraph.IsAcyclic := by
  classical
  let G := tc.inst.incidenceGraph
  let rk : Fin tc.inst.numVars ⊕ Fin tc.inst.constraints.length → ℕ :=
    fun | .inl x => 2 * x.val + 1 | .inr k => 2 * tc.alloc k
  intro v c hc
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image rk
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hm' : m ∈ c.support := List.mem_toFinset.mp hm
  let c' := c.rotate m hm'
  have hc' : c'.IsCycle := hc.rotate hm'
  have huniq : ∀ u₁ u₂, G.Adj m u₁ → u₁ ∈ c'.support → G.Adj m u₂ → u₂ ∈ c'.support →
      u₁ = u₂ := by
    intro u₁ u₂ ha₁ hs₁ ha₂ hs₂
    have hr₁ := hmax u₁ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm').mp hs₁))
    have hr₂ := hmax u₂ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm').mp hs₂))
    cases m with
    | inr k =>
      cases u₁ with
      | inr _ => exact ha₁.elim
      | inl x₁ =>
        cases u₂ with
        | inr _ => exact ha₂.elim
        | inl x₂ =>
          have h1 := (tc.scope_mem k x₁.val ha₁).resolve_right (by dsimp only [rk] at hr₁; omega)
          have h2 := (tc.scope_mem k x₂.val ha₂).resolve_right (by dsimp only [rk] at hr₂; omega)
          exact congrArg Sum.inl (Fin.ext (h1.trans h2.symm))
    | inl x =>
      cases u₁ with
      | inl _ => exact ha₁.elim
      | inr k₁ =>
        cases u₂ with
        | inl _ => exact ha₂.elim
        | inr k₂ =>
          have h1 := (tc.scope_mem k₁ x.val ha₁).resolve_left
            (by have := tc.parent_lt k₁; dsimp only [rk] at hr₁; omega)
          have h2 := (tc.scope_mem k₂ x.val ha₂).resolve_left
            (by have := tc.parent_lt k₂; dsimp only [rk] at hr₂; omega)
          by_contra hne
          have hkne : k₁ ≠ k₂ := fun h => hne (congrArg Sum.inr h)
          rcases tc.alloc_disjoint k₁ k₂ hkne with hd | hd <;> omega
  exact hc'.snd_ne_penultimate
    (huniq _ _ (c'.adj_snd hc'.not_nil) (c'.getVert_mem_support 1)
      (c'.adj_penultimate hc'.not_nil).symm (c'.getVert_mem_support _))

/-- Single-vertex rooted `TreeCovering` mapping variable `0` to `x₀` with no constraints. -/
def TreeCovering.root {d : ℕ} {J : MultiSortedCSP} (x₀ : Fin J.numVars) : TreeCovering d J :=
  { numVars := 1
    constraints := []
    phi := fun _ => x₀
    alloc := Fin.elim0
    parent := Fin.elim0
    width := Fin.elim0
    cwf := fun _ hc => nomatch hc
    cloc := fun _ hc => nomatch hc
    ccov := fun _ hc => nomatch hc
    parent_lt := fun k => Fin.elim0 k
    block_le := fun k => Fin.elim0 k
    alloc_disjoint := fun j _ _ => Fin.elim0 j
    scope_mem := fun k _ _ => Fin.elim0 k }

/-- Extend a `TreeCovering` by one valid step `s` starting at `cur`, prepending a fresh copy of
`s.constraint` and allocating `s.constraint.scope.length` new variables `[n, n + a)`. -/
theorem TreeCovering.addStep {d : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (tc : TreeCovering d J) (cur : Fin tc.numVars)
    (s : PathStep) (z : Fin J.numVars) (hs : J.ValidStep s (tc.phi cur).val z.val) :
    ∃ (tc' : TreeCovering d J) (hle : tc.numVars ≤ tc'.numVars)
      (cur' : Fin tc'.numVars) (s' : PathStep),
      (∀ c ∈ tc.constraints, c ∈ tc'.constraints) ∧
      (∀ u : Fin tc.numVars, tc'.phi (u.castLE hle) = tc.phi u) ∧
      tc'.phi cur' = z ∧
      tc'.inst.ValidStep s' cur.val cur'.val ∧
      stepRel d s' = stepRel d s := by
  rcases hs with ⟨hc, ⟨hi, hsrc⟩, ⟨hj, hdst⟩⟩
  let c := s.constraint
  let n := tc.numVars
  let a := c.scope.length
  let hle := Nat.le_add_right n a
  let slotVar : Fin a → Fin (n + a) := fun i =>
    if i.val = s.srcPos then ⟨cur.val, Nat.lt_of_lt_of_le cur.isLt hle⟩
    else ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩
  let c' : MultiConstraint := ⟨List.ofFn fun i : Fin a => (slotVar i).val, c.tuples⟩
  have hclen : c'.scope.length = a := List.length_ofFn
  let phi' : Fin (n + a) → Fin J.numVars := fun y =>
    if hy : y.val < n then tc.phi ⟨y.val, hy⟩
    else ⟨c.scope[y.val - n]'(by omega), (hwf.2.2 c hc).1 _ (List.getElem_mem _)⟩
  have hphi_old (u : Fin n) : phi' (u.castLE hle) = tc.phi u := by
    simp only [phi', Fin.val_castLE, u.isLt, ↓reduceDIte, Fin.eta]
  have hphi_slot (i : Fin a) : (phi' (slotVar i)).val = c.scope[i.val] := by
    dsimp only [slotVar]
    split_ifs with his
    · exact (congrArg Fin.val (hphi_old cur)).trans (by simp only [c, ← hsrc, his])
    · simp only [phi', show ¬ n + i.val < n by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true] at hloc
  refine ⟨⟨n + a, c' :: tc.constraints, phi', Fin.cons n tc.alloc, Fin.cons cur.val tc.parent,
      Fin.cons a tc.width,
      List.forall_mem_cons.mpr
        ⟨⟨fun _ hx => (List.mem_ofFn.mp hx).elim fun _ h => h ▸ Fin.isLt _,
          fun t ht => ⟨((hwf.2.2 c hc).2 t ht).1.trans hclen.symm, ((hwf.2.2 c hc).2 t ht).2⟩⟩,
         fun c₀ h => ⟨fun _ hx => Nat.lt_of_lt_of_le ((tc.cwf c₀ h).1 _ hx) hle, (tc.cwf c₀ h).2⟩⟩,
      List.forall_mem_cons.mpr ⟨hloc.2 c hc, tc.cloc⟩,
      List.forall_mem_cons.mpr
        ⟨⟨c, hc, hclen.symm, fun i =>
            let hget : c'.scope[i.val] = (slotVar (i.cast hclen)).val := List.getElem_ofFn i.isLt
            ⟨hget ▸ (slotVar _).isLt,
              (congrArg (fun w => (phi' w).val) (Fin.ext hget)).trans (hphi_slot _)⟩,
          mem_relSet_mk_iff hclen⟩,
         fun c₀ h => let ⟨c₁, hc₁, hlen, hmap, hrel⟩ := tc.ccov c₀ h
          ⟨c₁, hc₁, hlen, fun i => let ⟨hx, hφx⟩ := hmap i
            ⟨Nat.lt_of_lt_of_le hx hle, (congrArg Fin.val (hphi_old ⟨_, hx⟩)).trans hφx⟩, hrel⟩⟩,
      Fin.cases cur.isLt tc.parent_lt,
      Fin.cases le_rfl fun k => (tc.block_le k).trans hle,
      Fin.cases (Fin.cases (fun h => (h rfl).elim) fun k _ => Or.inr (tc.block_le k))
        fun j => Fin.cases (fun _ => Or.inl (tc.block_le j)) fun k h =>
          tc.alloc_disjoint j k fun he => h (congrArg Fin.succ he),
      Fin.cases (fun x hx => by
          obtain ⟨i, hi_eq⟩ := List.mem_ofFn.mp hx
          dsimp only [slotVar] at hi_eq
          split_ifs at hi_eq
          · exact Or.inl hi_eq.symm
          · exact Or.inr ⟨hi_eq ▸ Nat.le_add_right n _, hi_eq ▸ Nat.add_lt_add_left i.isLt n⟩)
        tc.scope_mem⟩,
    hle, slotVar ⟨s.dstPos, hj⟩, ⟨c', s.srcPos, s.dstPos⟩,
    fun _ => List.mem_cons_of_mem c', hphi_old, Fin.ext ((hphi_slot ⟨s.dstPos, hj⟩).trans hdst),
    ⟨List.mem_cons_self,
      ⟨hclen.symm ▸ hi, by simp only [c', slotVar, List.getElem_ofFn, ↓reduceIte]⟩,
      ⟨hclen.symm ▸ hj, List.getElem_ofFn _⟩⟩,
    Set.ext fun _ =>
      ⟨fun ⟨_, _, t', ht', h1, h2⟩ => ⟨hi, hj, _, (mem_relSet_mk_iff hclen t').mp ht', h1, h2⟩,
       fun ⟨_, _, t, ht, h1, h2⟩ =>
        ⟨hclen.symm ▸ hi, hclen.symm ▸ hj, _, (mem_relSet_mk_iff hclen.symm t).mp ht, h1, h2⟩⟩⟩

/-- Extend a `TreeCovering` along an entire valid path `p` starting at `cur`, preserving all
existing variable labels and constraint paths while realizing `p` with equal `pathRel`. -/
theorem TreeCovering.addPath {d : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (tc : TreeCovering d J) (cur : Fin tc.numVars) (y : Fin J.numVars)
    (p : List PathStep) (hp : J.IsPath (tc.phi cur).val y.val p) :
    ∃ (tc' : TreeCovering d J) (hle : tc.numVars ≤ tc'.numVars)
      (v : Fin tc'.numVars) (p' : List PathStep),
      (∀ c ∈ tc.constraints, c ∈ tc'.constraints) ∧
      (∀ u : Fin tc.numVars, tc'.phi (u.castLE hle) = tc.phi u) ∧
      tc'.phi v = y ∧
      tc'.inst.IsPath cur.val v.val p' ∧
      pathRel d p' = pathRel d p := by
  induction p generalizing tc cur with
  | nil =>
    exact ⟨tc, le_rfl, cur, [], fun _ h => h, fun _ => rfl, Fin.ext hp, rfl, rfl⟩
  | cons s ps ih =>
    obtain ⟨z, hs, hps⟩ := hp
    have hz : z < J.numVars := hs.2.2.choose_spec ▸
      (hwf.2.2 s.constraint hs.1).1 _ (List.getElem_mem hs.2.2.choose)
    obtain ⟨tc₁, hle₁, cur₁, s', hsub₁, hphi₁, hcur₁, hs', hrel_s⟩ :=
      tc.addStep hwf hloc cur s ⟨z, hz⟩ hs
    obtain ⟨tc₂, hle₂, v, ps', hsub₂, hphi₂, hv, hps', hrel_ps⟩ :=
      ih tc₁ cur₁ (hcur₁.symm ▸ hps)
    refine ⟨tc₂, hle₁.trans hle₂, v, s' :: ps', fun c hc => hsub₂ c (hsub₁ c hc),
      fun u => (hphi₂ (u.castLE hle₁)).trans (hphi₁ u), hv,
      ⟨cur₁.val, ⟨hsub₂ _ hs'.1, hs'.2⟩, hps'⟩, by simp only [pathRel, hrel_s, hrel_ps]⟩

/-! ### Public cross-module acyclic covering builder -/

public section

/-- Given a well-formed, locally nonempty `MultiSortedCSP` `J` and a finite family of valid paths
`ps : Fin r → List PathStep` starting at `x₀`, constructs a well-formed, locally nonempty covering
`(T, φ)` of `J` with acyclic incidence graph lifting every `ps i` from a shared root `u₀` over
`x₀` with identical `pathRel`. -/
theorem exists_acyclic_covering_of_paths_core {d r : ℕ} {J : MultiSortedCSP}
    (hwf : J.WellFormed d) (hloc : J.isLocallyNonempty = true)
    (x₀ : Fin J.numVars) (ys : Fin r → Fin J.numVars)
    (ps : Fin r → List PathStep)
    (hps : ∀ i : Fin r, J.IsPath x₀.val (ys i).val (ps i)) :
    ∃ (T : MultiSortedCSP) (φ : Fin T.numVars → Fin J.numVars)
      (u₀ : Fin T.numVars) (vs : Fin r → Fin T.numVars)
      (ps' : Fin r → List PathStep),
      T.WellFormed d ∧
      T.isLocallyNonempty = true ∧
      T.incidenceGraph.IsAcyclic ∧
      T.IsCovering d J φ ∧
      φ u₀ = x₀ ∧
      (∀ i : Fin r, φ (vs i) = ys i) ∧
      (∀ i : Fin r, T.IsPath u₀.val (vs i).val (ps' i)) ∧
      (∀ i : Fin r, pathRel d (ps' i) = pathRel d (ps i)) := by
  have hbuild : ∀ (k : ℕ) (ys : Fin k → Fin J.numVars) (ps : Fin k → List PathStep),
      (∀ i : Fin k, J.IsPath x₀.val (ys i).val (ps i)) →
      ∃ (tc : TreeCovering d J) (u₀ : Fin tc.numVars) (vs : Fin k → Fin tc.numVars)
        (ps' : Fin k → List PathStep),
        tc.phi u₀ = x₀ ∧
        (∀ i : Fin k, tc.phi (vs i) = ys i) ∧
        (∀ i : Fin k, tc.inst.IsPath u₀.val (vs i).val (ps' i)) ∧
        (∀ i : Fin k, pathRel d (ps' i) = pathRel d (ps i)) := by
    intro k
    induction k with
    | zero =>
      intro ys ps _
      exact ⟨TreeCovering.root x₀, ⟨0, Nat.zero_lt_one⟩, Fin.elim0, Fin.elim0,
        rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro ys ps hps
      obtain ⟨tc, u₀, vs₀, ps₀', hu₀, hvs₀, hpaths₀, hrels₀⟩ :=
        ih (fun i => ys i.castSucc) (fun i => ps i.castSucc) (fun i => hps i.castSucc)
      obtain ⟨tc', hle, vL, pL', hsub, hphi, hvL, hpL', hrelL⟩ :=
        tc.addPath hwf hloc u₀ (ys (Fin.last k)) (ps (Fin.last k)) (hu₀.symm ▸ hps (Fin.last k))
      refine ⟨tc', u₀.castLE hle, Fin.snoc (fun i => (vs₀ i).castLE hle) vL,
        Fin.snoc ps₀' pL', (hphi u₀).trans hu₀, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, hvL]
        · simp only [Fin.snoc_castSucc, hphi, hvs₀]
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last, Fin.val_castLE] using hpL'
        · simpa only [Fin.snoc_castSucc, Fin.val_castLE] using
            isPath_mono_constraints hsub (hpaths₀ j)
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, hrelL]
        · simp only [Fin.snoc_castSucc, hrels₀]
  obtain ⟨tc, u₀, vs, ps', hu₀, hvs, hpaths, hrels⟩ := hbuild r ys ps hps
  have hdom_mem {dom} (hd : dom ∈ tc.inst.domains) : dom ∈ J.domains := by
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hd
    have hy : (tc.phi y).val < J.domains.length := hwf.1.symm ▸ (tc.phi y).isLt
    exact List.getD_eq_getElem _ _ hy ▸ List.getElem_mem hy
  simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true] at hloc
  exact ⟨tc.inst, tc.phi, u₀, vs, ps', ⟨List.length_ofFn, fun _ hd => hwf.2.1 _ (hdom_mem hd),
      tc.cwf⟩,
    by simp only [MultiSortedCSP.isLocallyNonempty, Bool.and_eq_true, List.all_eq_true]
       exact ⟨fun _ hd => hloc.1 _ (hdom_mem hd), tc.cloc⟩,
    tc.isAcyclic,
    ⟨fun (y : Fin tc.numVars) => by
        simp only [MultiSortedCSP.domSet, TreeCovering.inst, List.getD_ofFn_eq_dite, y.isLt,
          ↓reduceDIte], tc.ccov⟩,
    hu₀, hvs, hpaths, hrels⟩

end

end Cslib.Complexity.FinCSP
