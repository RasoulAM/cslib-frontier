/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.Synchronous
public import Mathlib.Data.Fintype.Basic

/-!
# Self-stabilizing shortest paths with registers

A network has the nodes `Fin n`, a source and natural weights on its edges. Every node has one
register with values in a type `R`. In each synchronous round a node reads its own register and
those of its neighbours and writes a new value. Its output is a function of its register and its
inputs, and should become the distance from the source.

The register size is the cardinality of `R`. Bounds that relate register size
and stabilization time can be stated in this model. It is the
state-reading model of [Dijkstra1974], with synchronous rounds and with identifiers.

As an example, the file gives the distance update rule with registers in `{0, …, M}`. It stabilizes
on every network with positive weights in which all distances are at most `M`.

## Main definitions

* `Cslib.Distributed.SelfStabilization.RegisterNetwork`: networks with a source and edge weights.
* `Cslib.Distributed.SelfStabilization.RegisterNetwork.IsDist`: the distance from the source.
* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm`: algorithms with registers in `R`.
* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm.lts`: the synchronous execution.
* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm.Legitimate`: the configurations with
  correct outputs now and in all later rounds.
* `Cslib.Distributed.SelfStabilization.distanceUpdate`: the distance update rule.

## Main results

* `Cslib.Distributed.SelfStabilization.RegisterAlgorithm.selfStabilizing_lts_iff`: an algorithm is
  self-stabilizing if and only if from every configuration all outputs are correct from some round
  on.
* `Cslib.Distributed.SelfStabilization.selfStabilizing_distanceUpdate`: the distance update rule is
  self-stabilizing.

## References

* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

variable {n M : ℕ} {R : Type*}

/-- An undirected network on `Fin n` with a source. The value `none` means that there is no edge.
-/
structure RegisterNetwork (n : ℕ) where
  /-- The weight of the edge between two nodes, if there is one. -/
  weight : Fin n → Fin n → Option ℕ
  /-- The source node. -/
  source : Fin n
  /-- Edges are undirected. -/
  symm : ∀ u v, weight u v = weight v u

namespace RegisterNetwork

/-- `N.Walk v k`: some walk from the source to `v` has the total weight `k`. -/
inductive Walk (N : RegisterNetwork n) : Fin n → ℕ → Prop
  /-- The empty walk at the source. -/
  | start : Walk N N.source 0
  /-- A walk to `u` followed by the edge from `u` to `v`. -/
  | step {u v : Fin n} {k a : ℕ} : Walk N u k → N.weight u v = some a → Walk N v (k + a)

/-- `N.IsDist v d`: the least total weight of a walk from the source to `v` is `d`. -/
@[expose] def IsDist (N : RegisterNetwork n) (v : Fin n) (d : ℕ) : Prop :=
  N.Walk v d ∧ ∀ k, N.Walk v k → d ≤ k

end RegisterNetwork

/-- A deterministic algorithm for nodes with registers in `R`. A node knows its identifier, whether
it is the source, and the weights of its edges. -/
structure RegisterAlgorithm (n : ℕ) (R : Type*) where
  /-- The new register from the inputs, the own register and the registers of the neighbours. -/
  step : Fin n → Bool → (Fin n → Option ℕ) → R → (Fin n → Option R) → R
  /-- The output from the inputs and the own register. -/
  output : Fin n → Bool → (Fin n → Option ℕ) → R → ℕ

namespace RegisterAlgorithm

/-- One synchronous round: all nodes read, then all nodes write. -/
@[expose] def next (A : RegisterAlgorithm n R) (N : RegisterNetwork n) (c : Fin n → R) :
    Fin n → R := fun v =>
  A.step v (decide (v = N.source)) (N.weight v) (c v) fun u => (N.weight v u).map fun _ => c u

/-- All nodes output their distance from the source. -/
@[expose] def IsCorrect (A : RegisterAlgorithm n R) (N : RegisterNetwork n) (c : Fin n → R) :
    Prop :=
  ∀ v, N.IsDist v (A.output v (decide (v = N.source)) (N.weight v) (c v))

/-- The synchronous execution of an algorithm on a network. -/
@[expose] def lts (A : RegisterAlgorithm n R) (N : RegisterNetwork n) : LTS (Fin n → R) Unit :=
  syncLTS (A.next N)

/-- The configurations with correct outputs now and in all later rounds. -/
@[expose] def Legitimate (A : RegisterAlgorithm n R) (N : RegisterNetwork n) : Set (Fin n → R) :=
  alwaysIn (A.next N) {c | A.IsCorrect N c}

/-- An algorithm is self-stabilizing on a network if and only if from every configuration all
outputs are correct from some round on. -/
theorem selfStabilizing_lts_iff {A : RegisterAlgorithm n R} {N : RegisterNetwork n} :
    SelfStabilizing (A.lts N) (A.Legitimate N) ↔
      ∀ c, ∃ T, ∀ t ≥ T, A.IsCorrect N ((A.next N)^[t] c) :=
  selfStabilizing_syncLTS_iff

end RegisterAlgorithm

/-! ### The distance update rule -/

/-- The distance update rule with registers in `{0, …, M}`. The source writes `0`. Every other node
writes the least value of `M` and `a + r` over its edges, where `a` is the weight of the edge and
`r` is the register at the other end. -/
@[expose] noncomputable def distanceUpdate (n M : ℕ) : RegisterAlgorithm n (Fin (M + 1)) where
  step _ isSource w _ r := if isSource then 0 else
    ⟨sInf (insert M {x | ∃ u a, ∃ b : Fin (M + 1), w u = some a ∧ r u = some b ∧ x = a + b}),
      Nat.lt_succ_of_le (Nat.sInf_le (Set.mem_insert_self _ _))⟩
  output _ _ _ r := r

private lemma next_source (N : RegisterNetwork n) (c : Fin n → Fin (M + 1)) :
    ((distanceUpdate n M).next N c N.source : ℕ) = 0 := by
  simp [RegisterAlgorithm.next, distanceUpdate]

private lemma next_le (N : RegisterNetwork n) (c : Fin n → Fin (M + 1)) {u v : Fin n} {a : ℕ}
    (h : N.weight v u = some a) : ((distanceUpdate n M).next N c v : ℕ) ≤ a + c u := by
  by_cases hv : v = N.source
  · rw [hv, next_source]
    exact Nat.zero_le _
  · simp only [RegisterAlgorithm.next, distanceUpdate, decide_eq_false hv, Bool.false_eq_true,
      ↓reduceIte]
    exact Nat.sInf_le (Or.inr ⟨u, a, c u, h, by simp [h], rfl⟩)

private lemma le_next (N : RegisterNetwork n) (c : Fin n → Fin (M + 1)) {v : Fin n} {m : ℕ}
    (hv : v ≠ N.source) (hm : m ≤ M) (h : ∀ u a, N.weight v u = some a → m ≤ a + c u) :
    m ≤ ((distanceUpdate n M).next N c v : ℕ) := by
  simp only [RegisterAlgorithm.next, distanceUpdate, decide_eq_false hv, Bool.false_eq_true,
    ↓reduceIte]
  refine le_csInf ⟨M, Set.mem_insert_self _ _⟩ fun x hx => ?_
  rcases hx with hx | ⟨u, a, b, hu, hb, hx⟩
  · exact hm.trans_eq hx.symm
  · simp only [hu, Option.map_some, Option.some.injEq] at hb
    rw [hx, ← hb]
    exact h u a hu

/-- After `t` rounds no register is below both `t` and the distance of its node. -/
private lemma min_le_iterate {N : RegisterNetwork n} (hw : ∀ u v a, N.weight u v = some a → 1 ≤ a)
    (hd : ∀ v, ∃ d ≤ M, N.IsDist v d) (c : Fin n → Fin (M + 1)) (t : ℕ) :
    ∀ v d, d ≤ M → N.IsDist v d → min d t ≤ (((distanceUpdate n M).next N)^[t] c v : ℕ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro v d hdM h
    rw [Function.iterate_succ_apply']
    by_cases hv : v = N.source
    · subst hv
      have := h.2 0 .start
      omega
    · refine le_next N _ hv (by omega) fun u a hu => ?_
      obtain ⟨e, heM, he⟩ := hd u
      have h1 := ih u e heM he
      have h2 := hw v u a hu
      have h3 := h.2 _ (he.1.step ((N.symm u v).trans hu))
      omega

/-- From some round on, no register is above the weight of a given walk to its node. -/
private lemma exists_iterate_le {N : RegisterNetwork n} (c : Fin n → Fin (M + 1)) {v : Fin n}
    {k : ℕ} (h : N.Walk v k) :
    ∃ T, ∀ t ≥ T, (((distanceUpdate n M).next N)^[t] c v : ℕ) ≤ k := by
  induction h with
  | start =>
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Function.iterate_succ_apply', next_source]
  | @step u v k a _ hu ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T + 1, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
    rw [Function.iterate_succ_apply']
    have h1 := next_le N (((distanceUpdate n M).next N)^[s] c) ((N.symm v u).trans hu)
    have h2 := hT s (by omega)
    omega

/-- The distance update rule with registers in `{0, …, M}` is self-stabilizing on every network with
positive weights in which all distances exist and are at most `M`. -/
theorem selfStabilizing_distanceUpdate {N : RegisterNetwork n}
    (hw : ∀ u v a, N.weight u v = some a → 1 ≤ a) (hd : ∀ v, ∃ d ≤ M, N.IsDist v d) :
    SelfStabilizing ((distanceUpdate n M).lts N) ((distanceUpdate n M).Legitimate N) := by
  rw [RegisterAlgorithm.selfStabilizing_lts_iff]
  intro c
  choose d hdM hdist using hd
  choose T hT using fun v => exists_iterate_le (M := M) c (hdist v).1
  refine ⟨Finset.univ.sup fun v => max (T v) (d v), fun t ht v => ?_⟩
  have h1 := (Finset.le_sup (f := fun v => max (T v) (d v)) (Finset.mem_univ v)).trans ht
  have h2 := hT v t ((le_max_left _ _).trans h1)
  have h3 := min_le_iterate hw (fun v => ⟨d v, hdM v, hdist v⟩) c t v (d v) (hdM v) (hdist v)
  rw [min_eq_left ((le_max_right _ _).trans h1)] at h3
  change N.IsDist v (((distanceUpdate n M).next N)^[t] c v : ℕ)
  rw [le_antisymm h2 h3]
  exact hdist v

end Cslib.Distributed.SelfStabilization
