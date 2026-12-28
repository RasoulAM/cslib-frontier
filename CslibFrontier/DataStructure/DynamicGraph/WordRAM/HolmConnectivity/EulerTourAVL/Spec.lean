/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.Chain

/-!
# Dynamic Undirected Connectivity Specification

Handle-addressed fully dynamic undirected multigraph specification for the Word-RAM formalization
of Holm, de Lichtenberg, and Thorup's deterministic dynamic connectivity algorithm
[HolmDeLichtenbergThorup2001] (set in the context of the `Ω(log n)` cell-probe lower bound for
dynamic connectivity in [PatrascuDemaine2006]).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ConnectivityState`,
  `ConnectivityState.empty`: handle-addressed dynamic undirected multigraph state excluding
  self-loops.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.ConnectivityOp`, `ConnectivityOp.Result`,
  `connectivityValid`: dynamic operations (`insertEdge`, `deleteEdge`, `connected`), result types,
  and admissibility preconditions.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.AdjRel`, `ReachRel`, `adjBool`, `reachIter`,
  `reachBool`: relational and computable BFS undirected reachability.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.connectivityStep`, `connectivitySpec`,
  `holmSpace`: canonical `StateTransitionSpec` and `O(mCap + n log n)` arena space footprint.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.reachBool_eq_true_iff`: computable `n`-step
  BFS reachability `reachBool` matches `ReachRel`.

## Implementation notes

`reachBool` expands the visited frontier `n` times over `Fin n`. Soundness and completeness
(`reachBool_eq_true_iff`) pass through an internal length-bounded walk predicate `BoundedWalk`
and extract a duplicate-free adjacency chain via `exists_nodup_chain_of_reach`, whose length is
bounded by `Fintype.card (Fin n) = n`.

## References

* [J. Holm, K. de Lichtenberg, and M. Thorup, *Poly-Logarithmic Deterministic Fully-Dynamic
  Algorithms for Connectivity, Minimum Spanning Tree, 2-Edge, and Biconnectivity*, J. ACM
  48(4):723–760, 2001][HolmDeLichtenbergThorup2001]
* [M. Pătraşcu and E. D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe Model*,
  SIAM J. Comput. 35(4):932–963, 2006][PatrascuDemaine2006]
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.DataStructure

/-- Abstract state of a handle-addressed dynamic undirected multigraph on `Fin n` with handle
capacity `mCap`. Self-loops are excluded at insertion (`u ≠ v`). -/
structure ConnectivityState (n mCap : ℕ) where
  /-- Active edge endpoints indexed by edge handle. -/
  edges : Fin mCap → Option (Fin n × Fin n)
  /-- Active edges have distinct endpoints. -/
  irrefl : ∀ eid p, edges eid = some p → p.fst ≠ p.snd

/-- Empty `n`-vertex dynamic graph with all `mCap` edge handles free. -/
@[expose] def ConnectivityState.empty (n mCap : ℕ) : ConnectivityState n mCap where
  edges _ := none
  irrefl _ _ h := nomatch h

/-- Operations of handle-addressed fully dynamic connectivity. -/
inductive ConnectivityOp (n mCap : ℕ) where
  /-- Insert an undirected edge `{u, v}` (`u ≠ v`) at free handle `eid`. -/
  | insertEdge (eid : Fin mCap) (u v : Fin n)
  /-- Delete the active edge at handle `eid`. -/
  | deleteEdge (eid : Fin mCap)
  /-- Test undirected reachability between `u` and `v`. -/
  | connected (u v : Fin n)
  deriving DecidableEq, Repr

section SpecDefs

variable {n mCap : ℕ}

/-- Operation result types (`PUnit` for updates, `Bool` reachability answer for `connected`). -/
abbrev ConnectivityOp.Result : ConnectivityOp n mCap → Type
  | .insertEdge _ _ _ => PUnit
  | .deleteEdge _ => PUnit
  | .connected _ _ => Bool

instance (o : ConnectivityOp n mCap) : Inhabited o.Result :=
  match o with
  | .insertEdge _ _ _ => ⟨PUnit.unit⟩
  | .deleteEdge _ => ⟨PUnit.unit⟩
  | .connected _ _ => ⟨false⟩

/-- Admissibility precondition on `ConnectivityOp`. -/
@[expose] def connectivityValid (s : ConnectivityState n mCap) : ConnectivityOp n mCap → Prop
  | .insertEdge eid u v => (s.edges eid).isNone ∧ u ≠ v
  | .deleteEdge eid => (s.edges eid).isSome
  | .connected _ _ => True

/-- Single-step undirected adjacency relation of `s`. -/
@[expose] def AdjRel (s : ConnectivityState n mCap) (a b : Fin n) : Prop :=
  ∃ eid, s.edges eid = some (a, b) ∨ s.edges eid = some (b, a)

/-- Undirected reachability relation of `s`. -/
@[expose] def ReachRel (s : ConnectivityState n mCap) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (AdjRel s) u v

/-- Computable single-step undirected adjacency check on `ConnectivityState n mCap`. -/
@[expose] def adjBool (s : ConnectivityState n mCap) (a b : Fin n) : Bool :=
  (List.finRange mCap).any fun eid =>
    s.edges eid == some (a, b) || s.edges eid == some (b, a)

/-- Iterate one BFS frontier expansion `k` times on `Fin n → Bool`. -/
@[expose] def reachIter (s : ConnectivityState n mCap) :
    ℕ → (Fin n → Bool) → (Fin n → Bool)
  | 0, vis => vis
  | k + 1, vis =>
      reachIter s k fun b => vis b || (List.finRange n).any fun a => vis a && adjBool s a b

/-- Computable undirected reachability on `ConnectivityState n mCap`. -/
@[expose] def reachBool (s : ConnectivityState n mCap) (u v : Fin n) : Bool :=
  reachIter s n (fun x => x == u) v

private theorem adjBool_eq_true_iff (s : ConnectivityState n mCap) (a b : Fin n) :
    adjBool s a b = true ↔ AdjRel s a b := by
  simp only [adjBool, AdjRel, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, beq_iff_eq]

private def BoundedWalk (s : ConnectivityState n mCap) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => BoundedWalk s k u v ∨ ∃ w, BoundedWalk s k u w ∧ AdjRel s w v

private theorem boundedWalk_head {s : ConnectivityState n mCap}
    {k : ℕ} {a w v : Fin n} (hadj : AdjRel s a w) (hwalk : BoundedWalk s k w v) :
    BoundedWalk s (k + 1) a v := by
  induction k generalizing v with
  | zero => exact Or.inr ⟨a, rfl, hwalk ▸ hadj⟩
  | succ _ ihm => exact hwalk.elim (Or.inl ∘ ihm) fun ⟨x, hx, hxv⟩ => Or.inr ⟨x, ihm hx, hxv⟩

private theorem boundedWalk_split_head {s : ConnectivityState n mCap}
    {m : ℕ} {x y : Fin n} (h : BoundedWalk s (m + 1) x y) :
    BoundedWalk s m x y ∨ ∃ z, AdjRel s x z ∧ BoundedWalk s m z y := by
  induction m generalizing y with
  | zero =>
    rcases h with rfl | ⟨_, rfl, hadj⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hadj, rfl⟩
  | succ _ ihm =>
    refine h.elim (fun h => (ihm h).elim (Or.inl ∘ Or.inl) ?_) fun ⟨w, hw, hwy⟩ =>
      (ihm hw).elim (fun h1 => Or.inl (Or.inr ⟨w, h1, hwy⟩)) ?_
    · exact fun ⟨z, hxz, hzy⟩ => Or.inr ⟨z, hxz, Or.inl hzy⟩
    · exact fun ⟨z, hxz, hzw⟩ => Or.inr ⟨z, hxz, Or.inr ⟨w, hzw, hwy⟩⟩

private theorem reachIter_eq_true_iff (s : ConnectivityState n mCap)
    (k : ℕ) (vis : Fin n → Bool) (v : Fin n) :
    reachIter s k vis v = true ↔ ∃ w, vis w = true ∧ BoundedWalk s k w v := by
  induction k generalizing vis with
  | zero => exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨_, hw, h⟩ => h ▸ hw⟩
  | succ k ih =>
    simp only [reachIter, ih, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, adjBool_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw | ⟨a, ha, hadj⟩, hwalk⟩
      · exact ⟨w, hw, Or.inl hwalk⟩
      · exact ⟨a, ha, boundedWalk_head hadj hwalk⟩
    · rintro ⟨a, ha, hwalk⟩
      exact (boundedWalk_split_head hwalk).elim (fun h0 => ⟨a, Or.inl ha, h0⟩)
        fun ⟨z, haz, hzv⟩ => ⟨z, Or.inr ⟨a, ha, haz⟩, hzv⟩

private theorem boundedWalk_to_reach {s : ConnectivityState n mCap}
    {k : ℕ} {u v : Fin n} (h : BoundedWalk s k u v) : ReachRel s u v := by
  induction k generalizing v with
  | zero => exact h ▸ .refl
  | succ _ ih => exact h.elim ih fun ⟨_, hw, hwv⟩ => (ih hw).tail hwv

private theorem boundedWalk_mono {s : ConnectivityState n mCap}
    {k m : ℕ} {u v : Fin n} (hkm : k ≤ m) (h : BoundedWalk s k u v) :
    BoundedWalk s m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem boundedWalk_of_list {s : ConnectivityState n mCap} :
    ∀ (l : List (Fin n)) {u v : Fin n}, l.IsChain (AdjRel s) →
      l.head? = some u → l.getLast? = some v → BoundedWalk s (l.length - 1) u v
  | [], _, _, _, hhead, _ => nomatch hhead
  | [_], _, _, _, hhead, hlast => (Option.some.inj hhead).symm.trans (Option.some.inj hlast)
  | _ :: b :: r, _, _, hchain, hhead, hlast =>
    Option.some.inj hhead ▸ boundedWalk_head (List.isChain_cons_cons.mp hchain).1
      (boundedWalk_of_list (b :: r) (List.isChain_cons_cons.mp hchain).2 rfl hlast)

private theorem exists_nodup_chain_of_reach {s : ConnectivityState n mCap}
    {u v : Fin n} (h : ReachRel s u v) :
    ∃ l : List (Fin n), l.Nodup ∧ l.IsChain (AdjRel s) ∧
      l.head? = some u ∧ l.getLast? = some v := by
  induction h with
  | refl => exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail _ c _ hbc ih =>
    obtain ⟨l, hnd, hch, hhd, hlt⟩ := ih
    -- Either shortcut a cycle at `c` or append `c` as a fresh endpoint.
    by_cases hc : c ∈ l
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      rw [show l₁ ++ c :: l₂ = (l₁ ++ [c]) ++ l₂ by simp] at hnd hch hhd
      refine ⟨l₁ ++ [c], (List.nodup_append.mp hnd).1, (List.isChain_append.mp hch).1, ?_, by simp⟩
      rwa [List.head?_append_of_ne_nil _ (by simp)] at hhd
    · have hne : l ≠ [] := fun hl => by simp [hl] at hhd
      refine ⟨l ++ [c], List.nodup_append.mpr ⟨hnd, List.nodup_singleton c,
          fun x hx _ hy hxy => hc (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩,
        List.isChain_append.mpr ⟨hch, List.isChain_singleton c, fun y hy z hz => ?_⟩,
        by rwa [List.head?_append_of_ne_nil _ hne], by simp⟩
      rw [List.getLast?_eq_some_getLast hne] at hlt hy
      simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy hz hlt
      rw [← hy, hlt, ← hz]
      exact hbc

/-- Computable `reachBool s u v` holds iff `u` and `v` are connected by an undirected walk in `s`.
-/
theorem reachBool_eq_true_iff (s : ConnectivityState n mCap) (u v : Fin n) :
    reachBool s u v = true ↔ ReachRel s u v := by
  rw [reachBool, reachIter_eq_true_iff]
  refine ⟨fun ⟨_, hw, hwalk⟩ => boundedWalk_to_reach (beq_iff_eq.mp hw ▸ hwalk), fun h => ?_⟩
  obtain ⟨l, hnd, hch, hhd, hlt⟩ := exists_nodup_chain_of_reach h
  have hlen : l.length ≤ n := hnd.length_le_card.trans_eq (Fintype.card_fin n)
  exact ⟨u, beq_self_eq_true u, boundedWalk_mono (by omega) (boundedWalk_of_list l hch hhd hlt)⟩

/-- Deterministic step function for `connectivitySpec`. -/
@[expose] def connectivityStep (s : ConnectivityState n mCap) :
    (o : ConnectivityOp n mCap) → ConnectivityState n mCap × o.Result
  | .insertEdge eid u v =>
      if huv : u ≠ v then
        ({ edges := Function.update s.edges eid (some (u, v))
           irrefl := fun e' p hp => by
             by_cases h : e' = eid
             · subst h
               simp only [Function.update_self, Option.some.injEq] at hp
               exact hp ▸ huv
             · rw [Function.update_of_ne h] at hp
               exact s.irrefl e' p hp }, PUnit.unit)
      else (s, PUnit.unit)
  | .deleteEdge eid =>
      ({ edges := Function.update s.edges eid none
         irrefl := fun e' p hp => by
           by_cases h : e' = eid
           · subst h
             simp only [Function.update_self, reduceCtorEq] at hp
           · rw [Function.update_of_ne h] at hp
             exact s.irrefl e' p hp }, PUnit.unit)
  | .connected u v => (s, reachBool s u v)

end SpecDefs

/-- Canonical `StateTransitionSpec` for fully dynamic graph connectivity. -/
abbrev connectivitySpec (n mCap : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := ConnectivityState n mCap)
    (Op := ConnectivityOp n mCap)
    (Result := ConnectivityOp.Result)
    connectivityStep connectivityValid

/-- Exact arena footprint `O(mCap + n log n)` words: `(L + 1)` array-backed AVL Euler-tour forests
plus a shared `2 * n`-word tree-edge slot pool and a `10 * mCap`-word edge table inside
`28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32` words. -/
@[expose] def holmSpace (n mCap : ℕ) : ℕ :=
  28 * n * (Nat.log 2 n + 1) + 10 * mCap + 32

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
