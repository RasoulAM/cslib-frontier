/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import Mathlib.Data.Finset.Card

/-!
# Dijkstra's `K`-state token ring: definitions

This module defines Dijkstra's first self-stabilizing mutual-exclusion / token-circulation protocol
on a directed ring of `n` finite-state machines with `K` states per machine under a central daemon
([Dijkstra][Dijkstra1974], pp. 643–644; [Dijkstra][Dijkstra1973]), together with the original
simultaneous atomic-subset transition model (`dijkstraDistRing`), privileged-set definitions,
canonical two-plateau configurations, and singleton-step coincidence between the two models.

## Main definitions

* `Cslib.Distributed.SelfStabilization.dijkstraPrivileged`,
  `Cslib.Distributed.SelfStabilization.dijkstraNextVal`,
  `Cslib.Distributed.SelfStabilization.dijkstraStep`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistStep`: local privilege predicate, central
  single-machine update, and original simultaneous atomic-subset update for Dijkstra's `K`-state
  ring.
* `Cslib.Distributed.SelfStabilization.dijkstraRing`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing`: central-daemon ([Dijkstra][Dijkstra1974],
  pp. 643–644) and original simultaneous atomic-subset labelled transition systems.
* `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet`,
  `Cslib.Distributed.SelfStabilization.DijkstraLegitimate`,
  `Cslib.Distributed.SelfStabilization.dijkstraTokenConfig`,
  `Cslib.Distributed.SelfStabilization.DijkstraCanonicalLegitimate`: privileged set,
  unique-privilege configurations, canonical two-plateau configurations, and the canonical
  legitimate cycle.

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib

/-! ### Dijkstra's `K`-state token ring -/

/-- Machine `i` is privileged in configuration `s` iff `s 0 = s (0 - 1)` when `i = 0`, and
`s i ≠ s (i - 1)` when `i > 0` ([Dijkstra][Dijkstra1974], p. 644, "Solution with K-state
Machines"). -/
@[expose] def dijkstraPrivileged {n K : ℕ} [NeZero n] (s : Fin n → Fin K) (i : Fin n) : Prop :=
  if i.val = 0 then s i = s (i - 1) else s i ≠ s (i - 1)

instance {n K : ℕ} [NeZero n] (s : Fin n → Fin K) (i : Fin n) :
    Decidable (dijkstraPrivileged s i) :=
  inferInstanceAs (Decidable (if i.val = 0 then s i = s (i - 1) else s i ≠ s (i - 1)))

/-- Next local value of machine `i` when firing: `s 0 + 1` (`(s 0 + 1) mod K`) for bottom machine
`0`, and `s (i - 1)` for `i > 0` ([Dijkstra][Dijkstra1974], p. 644). -/
@[expose] def dijkstraNextVal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) : Fin K :=
  if i.val = 0 then s i + 1 else s (i - 1)

/-- Single-machine configuration update when machine `i` moves. -/
@[expose] def dijkstraStep {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) : Fin n → Fin K :=
  Function.update s i (dijkstraNextVal s i)

/-- Original simultaneous atomic-subset configuration update: every machine in `S` evaluates
`dijkstraNextVal` on the same pre-step configuration `s` and updates simultaneously. -/
@[expose] def dijkstraDistStep {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (S : Finset (Fin n)) : Fin n → Fin K :=
  fun j => if j ∈ S then dijkstraNextVal s j else s j

/-- Central-daemon labelled transition system for Dijkstra's `K`-state ring on `Fin n`
([Dijkstra][Dijkstra1974], pp. 643–644): each transition selects one privileged machine `i`. -/
@[expose] def dijkstraRing (n K : ℕ) [NeZero n] [NeZero K] :
    LTS (Fin n → Fin K) (Fin n) where
  Tr s i s' := dijkstraPrivileged s i ∧ s' = dijkstraStep s i

/-- Original simultaneous atomic-subset labelled transition system for Dijkstra's `K`-state ring on
`Fin n`: each transition selects a nonempty set `S` of privileged machines and updates them
atomically from the pre-step configuration `s` (distinct from [Dijkstra][Dijkstra1974], p. 643,
which excludes a distributed daemon, and from the separate read/adjust discussion in
[Dijkstra][Dijkstra1973]). -/
@[expose] def dijkstraDistRing (n K : ℕ) [NeZero n] [NeZero K] :
    LTS (Fin n → Fin K) (Finset (Fin n)) where
  Tr s S s' := S.Nonempty ∧ (∀ i ∈ S, dijkstraPrivileged s i) ∧ s' = dijkstraDistStep s S

/-- Set of privileged machines in configuration `s`. -/
@[expose] def dijkstraPrivilegedSet {n K : ℕ} [NeZero n]
    (s : Fin n → Fin K) : Finset (Fin n) :=
  Finset.univ.filter (dijkstraPrivileged s)

/-- Unique-privilege configurations of Dijkstra's token ring: configurations in which *exactly one*
machine is privileged ([Dijkstra][Dijkstra1974], p. 644).

Note: `DijkstraLegitimate n K` strictly contains `DijkstraCanonicalLegitimate n K` whenever
`n ≥ 2` and `K ≥ 3` (adding `(n - 1) * K * (K - 2)` transient non-canonical two-plateau states
unreachable from the canonical cycle, so it fails p. 643 mutual-reachability condition (4) for
`n ≥ 2, K ≥ 3`), and equals `Set.univ` at `n = 2`. -/
@[expose] def DijkstraLegitimate (n K : ℕ) [NeZero n] : Set (Fin n → Fin K) :=
  { s | (dijkstraPrivilegedSet s).card = 1 }

/-- Canonical two-plateau configuration placing the unique privilege at `p` with base value `c`. -/
@[expose] def dijkstraTokenConfig (n K : ℕ) [NeZero K]
    (p : Fin n) (c : Fin K) : Fin n → Fin K :=
  fun j => if p.val = 0 then c else if j.val < p.val then c + 1 else c

/-- Canonical legitimate configurations of Dijkstra's `K`-state token ring: the `n * K` two-plateau
configurations `dijkstraTokenConfig n K p c`. This set is a single recurrent cycle satisfying all
four legitimate-state conditions of [Dijkstra][Dijkstra1974] (p. 643), including privilege
coverage (3) and mutual reachability (4). -/
@[expose] def DijkstraCanonicalLegitimate (n K : ℕ) [NeZero K] : Set (Fin n → Fin K) :=
  { s | ∃ p c, s = dijkstraTokenConfig n K p c }

@[simp]
theorem dijkstraDistStep_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) :
    dijkstraDistStep s {i} = dijkstraStep s i := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [dijkstraDistStep, dijkstraStep]
  · simp [dijkstraDistStep, dijkstraStep, hji]

/-- A central-daemon step of machine `i` coincides with the singleton distributed-daemon step
`{i}`. -/
theorem dijkstraRing_tr_iff_distRing_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) (s' : Fin n → Fin K) :
    (dijkstraRing n K).Tr s i s' ↔ (dijkstraDistRing n K).Tr s {i} s' := by
  simp [dijkstraRing, dijkstraDistRing]

end Cslib.Distributed.SelfStabilization
