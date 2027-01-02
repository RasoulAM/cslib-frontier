/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Blocking
public import Mathlib.Data.Fin.VecNotation

/-!
# Incentives in stable matching mechanisms

A (direct) matching mechanism maps reported preference profiles to matchings. It is stable when
its output is always stable for the reported profile, and strategy-proof for the proposers
(resp. receivers) when no proposer (resp. receiver) can obtain a partner it truly prefers by
misreporting its list, whatever the others report.

Proposer-proposing deferred acceptance is a stable mechanism that is strategy-proof for the
proposers (cf. [DubinsFreedman1981]; [Roth1982], Theorem 5, p. 623), and symmetrically
receiver-proposing deferred acceptance is strategy-proof for the receivers. For the complete-list
impossibility result in `CslibFrontier.Algorithms.Lean.StableMatching.RothImpossibility`
(`MatchingMechanism.not_isStable_and_strategyProof_of_le`), this module defines a `3 × 3` witness
market `MatchingMechanism.rothInstance`. It follows the two-case argument of [Roth1982], Theorem 3
(pp. 622–623), with a different preference profile from the printed proof. It has exactly two
stable matchings: if a stable mechanism selects the first, a receiver gains by misreporting, and
if it selects the second, a proposer gains by misreporting.

## Main definitions

* `MatchingMechanism n`: maps an `Instance n` (the reported profile) to a `Matching n`.
* `MatchingMechanism.IsStable`, `MatchingMechanism.IsProposerStrategyProof`,
  `MatchingMechanism.IsReceiverStrategyProof`.
* `MatchingMechanism.deferredAcceptance`, `MatchingMechanism.receiverDeferredAcceptance`.
* `MatchingMechanism.rothInstance`: a three-by-three witness for the impossibility result.

## Main results

* `MatchingMechanism.isStable_deferredAcceptance`,
  `MatchingMechanism.isProposerStrategyProof_deferredAcceptance`,
  `MatchingMechanism.isReceiverStrategyProof_receiverDeferredAcceptance`.
* `MatchingMechanism.rothInstance_isStable_iff`, `MatchingMechanism.rothInstance_receiver_gains`,
  `MatchingMechanism.rothInstance_proposer_gains`: the witness, checked by `decide`.

## References

* [DubinsFreedman1981]
* [Roth1982], Theorems 3 and 5, pp. 622–623 (complete-list setting here).
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

/-- A direct matching mechanism: it maps a reported preference profile to a matching. There are no
payments; this is unrelated to quasilinear mechanisms with transfers. -/
abbrev MatchingMechanism (n : ℕ) := Instance n → Matching n

namespace MatchingMechanism

variable {n : ℕ}

/-- A mechanism is stable when its output is stable for the reported profile. -/
@[expose] def IsStable (M : MatchingMechanism n) : Prop := ∀ I : Instance n, I.IsStable (M I)

/-- A mechanism is strategy-proof for the proposers when, whatever the profile `I`, no proposer `p`
obtains, by reporting a list `π` instead of its list in `I`, a partner that it strictly prefers
according to its list in `I`. -/
@[expose] def IsProposerStrategyProof (M : MatchingMechanism n) : Prop :=
  ∀ (I : Instance n) (p : Fin n) (π : Equiv.Perm (Fin n)),
    I.propRank p (M I p) ≤ I.propRank p (M (I.updatePropPref p π) p)

/-- A mechanism is strategy-proof for the receivers when no receiver can obtain a strictly
preferred partner by misreporting its list. -/
@[expose] def IsReceiverStrategyProof (M : MatchingMechanism n) : Prop :=
  ∀ (I : Instance n) (r : Fin n) (π : Equiv.Perm (Fin n)),
    I.recvRank r ((M I).symm r) ≤ I.recvRank r ((M (I.updateRecvPref r π)).symm r)

/-- Proposer-proposing deferred acceptance as a mechanism. -/
@[expose] def deferredAcceptance : MatchingMechanism n := fun I => I.deferredAcceptance

/-- Receiver-proposing deferred acceptance as a mechanism. -/
@[expose] def receiverDeferredAcceptance : MatchingMechanism n :=
  fun I => I.receiverDeferredAcceptance

/-- Deferred acceptance is a stable mechanism ([GaleShapley1962]). -/
theorem isStable_deferredAcceptance : (deferredAcceptance (n := n)).IsStable := by
  intro I
  exact I.isStable_deferredAcceptance

/-- Receiver-proposing deferred acceptance is a stable mechanism. -/
theorem isStable_receiverDeferredAcceptance : (receiverDeferredAcceptance (n := n)).IsStable := by
  intro I
  exact I.isStable_receiverDeferredAcceptance

/-- For complete lists, deferred acceptance is strategy-proof for the proposers
(cf. [DubinsFreedman1981]; [Roth1982], Theorem 5, p. 623). -/
theorem isProposerStrategyProof_deferredAcceptance :
    (deferredAcceptance (n := n)).IsProposerStrategyProof :=
  fun I p π => I.propRank_deferredAcceptance_le_updatePropPref p π

/-- Receiver-proposing deferred acceptance is strategy-proof for the receivers. -/
theorem isReceiverStrategyProof_receiverDeferredAcceptance :
    (receiverDeferredAcceptance (n := n)).IsReceiverStrategyProof := by
  intro I r π
  have h := I.swap.propRank_deferredAcceptance_le_updatePropPref r π
  rwa [← Instance.swap_updateRecvPref] at h

/-! ### A `3 × 3` witness for the impossibility result -/

/-- A witness for the two-case impossibility argument of [Roth1982], Theorem 3, with a different
preference profile from the one in the paper. Three proposers and three receivers have exactly
two stable matchings, `rothProposerOptimal` and `rothReceiverOptimal`. -/
@[expose] def rothInstance : Instance 3 where
  propPref := ![permOfInjective ![2, 0, 1], permOfInjective ![0, 2, 1], permOfInjective ![2, 0, 1]]
  recvPref := ![permOfInjective ![2, 1, 0], permOfInjective ![2, 1, 0], permOfInjective ![1, 2, 0]]

/-- The proposer-optimal stable matching of `rothInstance`: `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 2`. -/
@[expose] def rothProposerOptimal : Matching 3 := permOfInjective ![1, 0, 2]

/-- The receiver-optimal stable matching of `rothInstance`: `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 0`. -/
@[expose] def rothReceiverOptimal : Matching 3 := permOfInjective ![1, 2, 0]

/-- `rothInstance` has exactly the two stable matchings `rothProposerOptimal` and
`rothReceiverOptimal`. -/
theorem rothInstance_isStable_iff (μ : Matching 3) :
    rothInstance.IsStable μ ↔ μ = rothProposerOptimal ∨ μ = rothReceiverOptimal := by
  revert μ
  decide

/-- If a stable mechanism picks `rothProposerOptimal`, receiver `0` gains by reporting `2, 0, 1`:
every stable matching of the reported market gives it a partner it truly prefers. -/
theorem rothInstance_receiver_gains {μ : Matching 3}
    (hμ : (rothInstance.updateRecvPref 0 (permOfInjective ![2, 0, 1])).IsStable μ) :
    rothInstance.recvRank 0 (μ.symm 0) < rothInstance.recvRank 0 (rothProposerOptimal.symm 0) := by
  revert μ
  decide

/-- If a stable mechanism picks `rothReceiverOptimal`, proposer `1` gains by reporting `0, 1, 2`:
every stable matching of the reported market gives it a partner it truly prefers. -/
theorem rothInstance_proposer_gains {μ : Matching 3}
    (hμ : (rothInstance.updatePropPref 1 (permOfInjective ![0, 1, 2])).IsStable μ) :
    rothInstance.propRank 1 (μ 1) < rothInstance.propRank 1 (rothReceiverOptimal 1) := by
  revert μ
  decide

end MatchingMechanism

end Cslib.Algorithms.Lean.StableMatching
