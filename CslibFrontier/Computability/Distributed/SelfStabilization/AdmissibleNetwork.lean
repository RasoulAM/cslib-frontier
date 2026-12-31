/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.RegisterNetwork
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected register networks with bounded weights

A network with `n` nodes is admissible if its graph is connected and its weights are in `{1, …, n}`.
Then all distances exist and are at most `n * n`, so one distance update rule is self-stabilizing on
all admissible networks.

## Main definitions

* `Cslib.Distributed.SelfStabilization.RegisterNetwork.graph`: the graph without weights.
* `Cslib.Distributed.SelfStabilization.RegisterNetwork.IsAdmissible`: connected networks with
  weights in `{1, …, n}`.
* `Cslib.Distributed.SelfStabilization.RegisterNetwork.IsDecrease`: one edge weight becomes smaller.

## Main results

* `Cslib.Distributed.SelfStabilization.selfStabilizing_distanceUpdate_of_isAdmissible`: the distance
  update rule with registers in `{0, …, n * n}` is self-stabilizing on every admissible network.
-/

public section

namespace Cslib.Distributed.SelfStabilization

variable {n : ℕ}

namespace RegisterNetwork

/-- The graph of a network without its weights. -/
@[expose] def graph (N : RegisterNetwork n) : SimpleGraph (Fin n) :=
  .fromRel fun u v => (N.weight u v).isSome

/-- Connected networks with weights in `{1, …, n}`. -/
@[expose] def IsAdmissible (N : RegisterNetwork n) : Prop :=
  (∀ u v a, N.weight u v = some a → 1 ≤ a ∧ a ≤ n) ∧ N.graph.Connected

/-- `N'` is `N` with a smaller weight on one edge between two different nodes. -/
@[expose] def IsDecrease (N N' : RegisterNetwork n) : Prop :=
  N.source = N'.source ∧ ∃ u v a b, u ≠ v ∧ b < a ∧ N.weight u v = some a ∧
    N'.weight u v = some b ∧ ∀ x y, s(x, y) ≠ s(u, v) → N'.weight x y = N.weight x y

private lemma exists_walk_le {N : RegisterNetwork n} (hN : N.IsAdmissible) {u v : Fin n}
    (q : N.graph.Walk u v) {k : ℕ} (hk : N.Walk u k) : ∃ k' ≤ k + n * q.length, N.Walk v k' := by
  induction q generalizing k with
  | nil => exact ⟨k, by simp, hk⟩
  | @cons u w v h q ih =>
    rw [graph, SimpleGraph.fromRel_adj, N.symm w u, or_self] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h.2
    obtain ⟨k', hk', hw⟩ := ih (hk.step ha)
    have := (hN.1 u w a ha).2
    refine ⟨k', hk'.trans ?_, hw⟩
    rw [SimpleGraph.Walk.length_cons, mul_add_one]
    omega

/-- In an admissible network all distances exist and are at most `n * n`. -/
private lemma IsAdmissible.exists_isDist_le {N : RegisterNetwork n} (hN : N.IsAdmissible)
    (v : Fin n) : ∃ d ≤ n * n, N.IsDist v d := by
  classical
  obtain ⟨q, hq⟩ := hN.2.preconnected.exists_isPath N.source v
  obtain ⟨k, hk, hw⟩ := exists_walk_le hN q .start
  have hex : ∃ k, N.Walk v k := ⟨k, hw⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hw).trans (hk.trans ?_), Nat.find_spec hex,
    fun j hj => Nat.find_min' hex hj⟩
  rw [zero_add]
  exact Nat.mul_le_mul_left n (by simpa using hq.length_lt.le)

end RegisterNetwork

/-- The distance update rule with registers in `{0, …, n * n}` is self-stabilizing on every
admissible network. -/
theorem selfStabilizing_distanceUpdate_of_isAdmissible {N : RegisterNetwork n}
    (hN : N.IsAdmissible) :
    SelfStabilizing ((distanceUpdate n (n * n)).lts N)
      ((distanceUpdate n (n * n)).Legitimate N) :=
  selfStabilizing_distanceUpdate (fun u v a h => (hN.1 u v a h).1) hN.exists_isDist_le

end Cslib.Distributed.SelfStabilization
