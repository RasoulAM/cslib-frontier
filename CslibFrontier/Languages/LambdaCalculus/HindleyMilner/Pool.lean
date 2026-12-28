/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Signature
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fresh instances in equal-sized slots

An invocation can reserve a fixed capacity for each reference before it
knows which descriptors will be live. The unused suffix of a slot contains
only unconstrained leaves. Extending an assignment to the suffix requires no
new type constants, since the root already has a type.

## Main results

* `Signature.pad_admits_iff` permits exactly the same root assignments.
* `Pool.uniform_admits_iff` gives independent instantiations at all slots.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

universe u v

/-- A table of type descriptors and a list of distinguished result vertices. -/
structure Pool where
  /-- Total number of rows. -/
  size : ℕ
  /-- One result vertex per call. -/
  roots : List (Fin size)
  /-- One descriptor per row. -/
  edges : Arrows size

variable {Base : Type u} {X : Type v} {c b : ℕ}

/-- The roots must have the prescribed types under the same valuation. -/
@[expose] def Pool.Admits (p : Pool) (ts : List (Mono Base X)) : Prop :=
  ∃ τ, p.edges.Holds τ ∧ p.roots.map τ = ts

namespace Signature

/-- Add inert leaves on the right to reach the given capacity. -/
@[expose] def pad (s : Signature) (fits : s.size ≤ b) : Signature where
  size := b
  root := s.root.castLE fits
  edges i := if h : i.val < s.size then
    (s.edges ⟨i.val, h⟩).map (Prod.map (Fin.castLE fits) (Fin.castLE fits))
    else none

theorem pad_edges {s : Signature} (fits : s.size ≤ b) (i : Fin s.size) :
    (s.pad fits).edges (i.castLE fits) =
      (s.edges i).map (Prod.map (Fin.castLE fits) (Fin.castLE fits)) := by
  simp only [pad, Fin.val_castLE, dite_eq_left i.isLt]

private theorem pad_reachable_castLE {s : Signature} (fits : s.size ≤ b) {i : Fin s.size}
    (hi : s.Reachable i) : (s.pad fits).Reachable (i.castLE fits) :=
  hi.map (Fin.castLE fits) rfl fun _ _ _ h => by rw [pad_edges, h]; rfl

private theorem pad_reachable_inv {s : Signature} (fits : s.size ≤ b) {x : Fin (s.pad fits).size}
    (hx : (s.pad fits).Reachable x) : ∃ hi : x.val < s.size, s.Reachable ⟨x.val, hi⟩ := by
  induction hx with
  | root => exact ⟨s.root.isLt, .root⟩
  | @child i j k c _ edge choice ih =>
    obtain ⟨hi, hreach⟩ := ih
    change (s.pad fits).edges (Fin.castLE fits ⟨i.val, hi⟩) = some (j, k) at edge
    rw [pad_edges] at edge
    obtain ⟨⟨y, z⟩, hedge, hpair⟩ := Option.map_eq_some_iff.mp edge
    cases hpair
    rcases choice with rfl | rfl
    · exact ⟨y.isLt, .child hreach hedge (.inl rfl)⟩
    · exact ⟨z.isLt, .child hreach hedge (.inr rfl)⟩

/-- Padding adds only inert leaves and therefore preserves liveness. -/
theorem pad_live {s : Signature} (fits : s.size ≤ b) (live : s.Live) : (s.pad fits).Live := by
  intro x hx
  by_cases hlt : x.val < s.size
  · let i : Fin s.size := ⟨x.val, hlt⟩
    have hne : s.edges i ≠ none := by
      intro hnone
      apply hx
      change (s.pad fits).edges (i.castLE fits) = none
      rw [pad_edges, hnone]
      rfl
    exact pad_reachable_castLE fits (live i hne)
  · simp [pad, hlt] at hx

theorem pad_admits_iff {s : Signature} (fits : s.size ≤ b) {a : Mono Base X} :
    (s.pad fits).Admits a ↔ s.Admits a := by
  constructor
  · rintro ⟨τ, ok, val⟩
    refine ⟨τ ∘ Fin.castLE fits, fun i hi j k h => ?_, val⟩
    exact ok _ (pad_reachable_castLE fits hi) _ _ (by rw [pad_edges, h]; rfl)
  · rintro ⟨τ, ok, root⟩
    let σ (i : Fin b) := if h : i.val < s.size then τ ⟨i.val, h⟩ else a
    have eq (i : Fin s.size) : σ (i.castLE fits) = τ i := dite_eq_left i.isLt
    refine ⟨σ, ?_, (eq _).trans root⟩
    intro i hi j k h
    obtain ⟨hlt, hreach⟩ := pad_reachable_inv fits hi
    let x : Fin s.size := ⟨i.val, hlt⟩
    change (s.pad fits).edges (x.castLE fits) = some (j, k) at h
    rw [pad_edges] at h
    obtain ⟨⟨y, z⟩, edge, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    change σ (x.castLE fits) = .arrow (σ (y.castLE fits)) (σ (z.castLE fits))
    rw [eq, eq, eq, ok x hreach y z edge]

end Signature

namespace Pool

/-- Concatenate equal-capacity copies with a numerical address for each one. -/
@[expose] def uniform (root : Fin c → Fin b) (edges : Fin c → Arrows b) : Pool where
  size := c * b
  roots := List.ofFn fun j => finProdFinEquiv (j, root j)
  edges i :=
    let p := (finProdFinEquiv (m := c) (n := b)).symm i
    let f := fun k => finProdFinEquiv (p.1, k)
    (edges p.1 p.2).map (Prod.map f f)

variable {root : Fin c → Fin b} {edges : Fin c → Arrows b}

theorem uniform_edges (j : Fin c) (i : Fin b) :
    (uniform root edges).edges (finProdFinEquiv (j, i)) =
      (edges j i).map (Prod.map (fun k => finProdFinEquiv (j, k))
        (fun k => finProdFinEquiv (j, k))) := by
  simp only [uniform, Equiv.symm_apply_apply]

/-- Assemble one valuation per use and retain the value at every address. -/
theorem uniform_extend {τ : Fin c → Fin b → Mono Base X}
    (typed : ∀ j, (edges j).Holds (τ j)) (root : Fin c → Fin b) :
    ∃ σ : Fin (c * b) → Mono Base X,
      (uniform root edges).edges.Holds σ ∧
      ∀ j i, σ (finProdFinEquiv (j, i)) = τ j i := by
  let σ := Function.uncurry τ ∘ (finProdFinEquiv (m := c) (n := b)).symm
  have eq (j : Fin c) (i : Fin b) : σ (finProdFinEquiv (j, i)) = τ j i := by simp [σ]
  refine ⟨σ, ?_, eq⟩
  intro i x y h
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [uniform_edges] at h
  obtain ⟨⟨a, d⟩, edge, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  simp only [eq]
  exact typed j _ _ _ edge

theorem uniform_admits_iff {ts : List (Mono Base X)}
    (live : ∀ j, (⟨b, root j, edges j⟩ : Signature).Live) :
    (uniform root edges).Admits ts ↔
      List.Forall₂ Signature.Admits (List.ofFn fun j => ⟨b, root j, edges j⟩) ts := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn]
  constructor
  · rintro ⟨τ, valid, rfl⟩
    change Fin (c * b) → Mono Base X at τ
    simp only [uniform, List.map_ofFn, List.length_ofFn, List.getElem_ofFn, true_and]
    intro j hj _
    refine ⟨fun i => τ (finProdFinEquiv (⟨j, hj⟩, i)), fun i _ x y h => ?_, rfl⟩
    change edges ⟨j, hj⟩ i = some (x, y) at h
    exact valid _ _ _ (by rw [uniform_edges, h]; rfl)
  · rintro ⟨rfl, ok⟩
    have okAll (j : Fin ts.length) :
        ∃ τ, (edges j).Holds τ ∧ τ (root j) = ts[j.val] :=
      (live j).admits_iff.mp (ok j j.isLt j.isLt)
    choose τ typed atRoot using okAll
    obtain ⟨σ, good, eq⟩ := uniform_extend typed root
    refine ⟨σ, good, ?_⟩
    simp only [uniform, List.map_ofFn]
    exact (congrArg List.ofFn (funext fun j => (eq j _).trans (atRoot j))).trans
      (List.ofFn_get ts)

end Pool

end Cslib.LambdaCalculus.HindleyMilner
