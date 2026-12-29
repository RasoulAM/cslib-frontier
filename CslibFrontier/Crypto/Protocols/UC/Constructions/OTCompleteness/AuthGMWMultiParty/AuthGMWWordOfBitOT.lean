/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordOfBitOT

import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.MultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Party Authenticated GMW over Bit OT Alone

Intermediate step of `#1212`: `authGMWWordProtocolOfBitOT` is an `n`-party strict-PPT word-port
protocol whose only ideal subroutine is 1-out-of-2 bit OT `fot Bool`, and it realizes
`fAuthGMWWord` (and abstract `fAuthGMW`). It is obtained from `authGMWWordProtocolOfHCom2OT` by
running `multiHComWordProtocolOfBitOT` on session `0` and pairwise-embedded copies of
`hComMulWordProtocolOfBitOT` on the `pairCount n` tail sessions, which replaces every remaining
ideal `fHCom2Word` session by `hCom2BitOTWordProtocol`.

The simulator `authGMWWordSlotSimOfBitOT` translates the network of `authGMWWordProtocolOfBitOT` to
that of `authGMWWordProtocolOfHCom2OT`: `hetMultiHybridSim` runs
`multiHybridSim (multiHComPairSimOfBitOT n _)` on session `0` and `embedDummySim` of
`hComMulWordSlotSimOfBitOT` on each tail session `e.succ`. Running it on top of
`authGMWWordSimOfHCom2OT` yields the straight-line simulator `authGMWWordSimOfBitOT` against
`fAuthGMWWord`. Both are fixed before, and independently of, the corruption set, the environment,
and the auxiliary-input sampler, and both are `SteadyAdversaryAdmissible`, so an outer protocol that
calls `fAuthGMWWord` can compose with them directly.

## Statistical error and call budgets

* `authGMWBitOTComErr n κ = 2 * pairCount n * (2 * max (κ + 1) (2 * κ) * 2⁻¹ ^ κ)` bounds the
  replacement of the `2 * pairCount n` ideal `fHCom2Word` sessions, one per unordered pair inside
  session `0` and one per tail session. It holds for every corruption set and every, possibly
  unbounded, environment (`advantage_authGMWWordProtocolOfBitOT_slotSim_le`).
* `authGMWOfBitOTBaseErr` adds the call-independent `authGMWOfHCom2OTBaseErr`.
* `authGMWOfBitOTErr` adds the call-indexed `authGMWOfHCom2OTErr` at
  `ucAbsorbBound q (authGMWBitOTSlotSimBudget n κ)` calls, because `q` calls of the environment and
  adversary together reach `authGMWWordProtocolOfHCom2OT` through `authGMWWordSlotSimOfBitOT`.

As in `AuthGMWWordOfHCom2OT`, string OT over bit OT is simulated exactly unless some pair has an
honest `pair0 e` and a corrupted `pair1 e`. Whenever `C` is downward closed
(`∀ i j : Fin n, i < j → j ∈ C → i ∈ C`), the bound is therefore `authGMWOfBitOTBaseErr` and needs
no call bound. For every other `C` the bound counts the calls of `absorbAdversary C A Z`.

## Model boundary and scope

Every result is an intermediate step toward `#1212`, not unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
`_of_syncBarrier` suffix marks the inherited synchronous-barrier and implicit-broadcast stand-ins:

* **Synchronous barriers and implicit broadcast (`#1212`):** inherits `authGMWHybridWord`'s
  monolithic `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers,
  direct corruption-set branching, implicit relay of the input owner's `mpGMWPairLinIn` check, and
  shared write-once public transcript (`AuthGMWHybridState.pub`), together with
  `multiHComHybridWord`'s implicit non-equivocating authenticated broadcast
  (`MultiHComHybridWordState.pub`, not an explicit broadcast subroutine) and `C.Nonempty`-gated
  synchronous abort (`MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, no-op when
  `C = ∅`). Realizing the subroutines over bit OT removes none of these.
* **Hybrid functionality and inline channels (`#1212`):** the only ideal subroutine is local
  (non-global) `fot Bool`, in nested dynamic-SID sessions beneath each unordered pair
  `(pair0 e, pair1 e)`. Both directions occur: `pair0 e → pair1 e`, and `pair1 e → pair0 e` through
  the party-swapped `(fot Bool).embedPair 1 0 _` in `hCom2BitOTWordProtocol` (no OT reversal). The
  authenticated point-to-point channels of `hComHybrid0Word` and `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists.
* **Adversaries (`#5293`):** `authGMWOfBitOTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`; `dummyAdversary` is eligible (`authGMWOfBitOTSource_eligible_dummy`).
  Pointwise bounds hold for all (possibly unbounded) adversaries.
* **Environments and uncapped target (`#10521`):** environments are unrestricted beyond strict PPT
  for downward-closed `C`, and otherwise require a polynomial call bound on
  `absorbAdversary C A Z`. The target profile `authGMWWordTarget` imposes no
  `Computational.ExecCap` bound.
* **Party count and capacity:** `n` is a fixed constant (`[NeZero n]` for ports, profiles, and
  strict-PPT theorems; pointwise bounds cover `n = 0`). Strict-PPT and emulation theorems assume
  `ComputableInPolyTime cap encUnary encUnary`, because the bit-OT commitment exchanges strings
  whose length grows with `cap κ`. This already implies `PolynomiallyBounded cap`, so the
  asymptotic theorems have no separate hypothesis on `cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTNQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTNR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTCompNetQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTCompNetR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTRealQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfBitOTRealR`: network query and reply types.
* `Cslib.Crypto.Protocols.UC.authGMWSubOfBitOTNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTRealNetPort`: subroutine, composed, and routed ports.
* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyOfBitOT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBitOT`: subroutine family and composed protocol.
* `Cslib.Crypto.Protocols.UC.authGMWWordSlotSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordSimOfBitOT`: simulator against
  `authGMWWordProtocolOfHCom2OT`, and full simulator against `fAuthGMWWord`.
* `Cslib.Crypto.Protocols.UC.authGMWBitOTSlotSimBudget`,
  `Cslib.Crypto.Protocols.UC.authGMWBitOTComErr`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTBaseErr`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTErr`: simulator call budget and error functions.
* `Cslib.Crypto.Protocols.UC.authGMWOfBitOTSource`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTCallSource`: asymptotic and call-indexed source profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.computable_authGMWCaps_unary`,
  `Cslib.Crypto.Protocols.UC.authGMWOfBitOTBaseErr_eq`: unary polynomial-time computability of the
  derived subroutine capacities and sum decomposition of `authGMWOfBitOTBaseErr`.
* `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWWordSlotSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWWordSimOfBitOT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordSimOfBitOT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMWWordSimOfBitOT`: strict-PPT and steadiness
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfBitOT_slotSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfBitOT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.negligible_authGMWOfBitOTErr`: pointwise bounds and negligibility.
* `Cslib.Crypto.Protocols.UC.authGMWOfBitOTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOTWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier`: concrete and
  asymptotic emulation of `fAuthGMWWord` and `fAuthGMW`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2*][Goldreich2004], Section 7.5.2.3.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM AuthGMWWordState
open scoped NNReal

/-! ### Interfaces, composed protocol, simulators, and error bounds -/

/-- Subroutine backdoor query type family for `authGMWWordProtocolOfBitOT`: session `0` exposes
`MultiHComOfBitOTCompNetQ n`, and each tail session `e.succ` exposes `HComMulOfBitOTCompNetQ`. -/
@[expose, reducible] def AuthGMWOfBitOTNQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComOfBitOTCompNetQ n) fun _ => HComMulOfBitOTCompNetQ

/-- Subroutine backdoor reply type family for `authGMWWordProtocolOfBitOT`: session `0` exposes
`MultiHComOfBitOTCompNetR`, and each tail session `e.succ` exposes `HComMulOfBitOTCompNetR`. -/
@[expose, reducible] def AuthGMWOfBitOTNR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComOfBitOTCompNetR fun _ => HComMulOfBitOTCompNetR

/-- Composed heterogeneous network query type of `authGMWWordProtocolOfBitOT n cap`. -/
abbrev AuthGMWOfBitOTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) fun j =>
    RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfBitOTNQ n j)

/-- Composed heterogeneous network reply type of `authGMWWordProtocolOfBitOT n cap`. -/
abbrev AuthGMWOfBitOTCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfBitOTNR n j))

/-- Statically routed real-network query type of `authGMWWordProtocolOfBitOT n cap`. -/
abbrev AuthGMWOfBitOTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfBitOTCompNetQ n)

/-- Statically routed real-network reply type of `authGMWWordProtocolOfBitOT n cap`. -/
abbrev AuthGMWOfBitOTRealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfBitOTCompNetR n)

/-- Subroutine network port family for `authGMWWordProtocolOfBitOT`: `multiHComOfBitOTCompNetPort n`
on session `0` and `hComMulOfBitOTCompNetPort` on each tail session, behind
`authGMWSubPartyPort n`. -/
@[expose] def authGMWSubOfBitOTNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfBitOTNQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfBitOTNR n j)) :=
  (authGMWSubPartyPort n j).sum
    (singleSlotPort (multiHComOfBitOTCompNetPort n) (fun _ => hComMulOfBitOTCompNetPort) j)

/-- Composed heterogeneous network port of `authGMWWordProtocolOfBitOT n cap`. -/
@[expose] def authGMWOfBitOTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) :=
  (authGMWNetPort n).hetMultiNet (authGMWSubOfBitOTNetPort n)

/-- Statically routed real-network port of `authGMWWordProtocolOfBitOT n cap`. -/
@[expose] def authGMWOfBitOTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n) :=
  (authGMWPartyPort n).sum (authGMWOfBitOTCompNetPort n)

/-- Subroutine protocol family instantiating session `0` with `multiHComWordProtocolOfBitOT` and
each tail session `e.succ` with `hComMulWordProtocolOfBitOT` embedded on `(pair0 e, pair1 e)`. -/
@[expose] def authGMWSubFamilyOfBitOT (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 1)) →
    Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
      (AuthGMWOfBitOTNQ n j) (AuthGMWOfBitOTNR n j) :=
  singleSlotProto (multiHComWordProtocolOfBitOT n (authGMWMultiCap n cap)) fun e =>
    (hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Library construction (no cited definition): composed `n`-party authenticated-GMW word-state
protocol whose only ideal subroutine is `fot Bool`, inheriting the synchronous-barrier and
implicit-broadcast stand-ins of `authGMWHybridWord` and `multiHComHybridWord` (`#1212`). -/
@[expose] def authGMWWordProtocolOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) :=
  composeHetFamily (authGMWHybridWord n cap) (authGMWSubFamilyOfBitOT n cap)

/-- Parallel simulator translating `authGMWWordProtocolOfBitOT n cap` to
`authGMWWordProtocolOfHCom2OT n cap`: `multiHybridSim (multiHComPairSimOfBitOT n _)` on session `0`
and `embedDummySim` of `hComMulWordSlotSimOfBitOT` on each pairwise session `e.succ`. -/
@[expose] def authGMWWordSlotSimOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n)
      (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n) :=
  hetMultiHybridSim (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
    (NQ₁ := AuthGMWOfBitOTNQ n) (NR₁ := AuthGMWOfBitOTNR n)
    (NQ₂ := AuthGMWOfHCom2OTNQ n) (NR₂ := AuthGMWOfHCom2OTNR n)
    (Fin.cases
      (multiHybridSim (In := MultiHComInput n) (Out := MultiHComOutput n)
        (NetQ := MultiHComNetQ n) (NetR := MultiHComNetR)
        (multiHComPairSimOfBitOT n (authGMWMultiCap n cap)))
      fun e => embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (hComMulWordSlotSimOfBitOT (authGMWPairCap cap)))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`authGMWWordProtocolOfBitOT n cap` against `fAuthGMWWord n cap`. -/
@[expose] def authGMWWordSimOfBitOT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n) :=
  compSim (authGMWWordSimOfHCom2OT n cap) (authGMWWordSlotSimOfBitOT n cap)

/-- Per-activation call budget of `authGMWWordSlotSimOfBitOT n cap`, independent of `cap`. -/
@[expose] def authGMWBitOTSlotSimBudget (n κ : ℕ) : ℕ :=
  (pairCount n + 1) * ((pairCount n + 1) * (288 * κ + 287) + 3) + 1

/-- Statistical error of replacing the `2 * pairCount n` ideal `fHCom2Word` sessions of
`authGMWWordProtocolOfHCom2OT` (one per pair inside session `0` and one per tail session) by
`hCom2BitOTWordProtocol`. -/
@[expose] def authGMWBitOTComErr (n κ : ℕ) : ℝ≥0 :=
  ((2 * pairCount n * (2 * max (κ + 1) (2 * κ)) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ

/-- Call-independent part of the statistical error of `authGMWWordProtocolOfBitOT n cap` against
`fAuthGMWWord n cap`. -/
@[expose] def authGMWOfBitOTBaseErr (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  authGMWBitOTComErr n κ + authGMWOfHCom2OTBaseErr n cap κ

/-- Total statistical error of `authGMWWordProtocolOfBitOT n cap` against `fAuthGMWWord n cap` when
`q` calls enter the composition, after absorbing `authGMWWordSlotSimOfBitOT`. -/
@[expose] def authGMWOfBitOTErr (n : ℕ) (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  authGMWBitOTComErr n κ +
    authGMWOfHCom2OTErr n cap κ (ucAbsorbBound q (authGMWBitOTSlotSimBudget n κ))

/-- Decomposition of `authGMWOfBitOTBaseErr` into the `MultiHComWordOfBitOT`, pairwise
`HComMulWordOfBitOT`, and outer `authGMWWordErr` terms. -/
theorem authGMWOfBitOTBaseErr_eq (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) :
    authGMWOfBitOTBaseErr n cap κ =
      multiHComWordOfBitOTErr n (authGMWMultiCap n cap) κ +
        (pairCount n : ℝ≥0) * hComMulOfBitOTErr (authGMWPairCap cap) κ +
        authGMWWordErr n cap κ := by
  simp only [multiHComWordOfBitOTErr, hComMulOfBitOTErr, authGMWOfBitOTBaseErr,
    authGMWBitOTComErr, authGMWOfHCom2OTBaseErr]
  push_cast
  ring

/-! ### Strict-PPT and steadiness certificates -/

/-- Whenever `cap` is computable in polynomial time from unary `κ` to unary `cap κ`, so are the
derived `authGMWMultiCap`, `authGMWPairCap`, and `multiHComPairCap` schedules. -/
theorem computable_authGMWCaps_unary (n : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (authGMWMultiCap n cap) encUnary encUnary ∧
      ComputableInPolyTime (authGMWPairCap cap) encUnary encUnary ∧
      ComputableInPolyTime (multiHComPairCap n (authGMWMultiCap n cap)) encUnary encUnary := by
  have h : ComputableInPolyTime (authGMWMultiCap n cap) encUnary encUnary := by
    realize_ppt [authGMWMultiCap, mpGMWMultiStride]
  exact ⟨h, by realize_ppt [authGMWPairCap, mpGMWPairStride], by realize_ppt [multiHComPairCap]⟩

/-- `authGMWWordProtocolOfBitOT n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap`
is computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordProtocolOfBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordProtocolOfBitOT n cap).IsPPT
      (authGMWPartyPort n) (authGMWOfBitOTCompNetPort n) := by
  obtain ⟨hmulti, hpair, -⟩ := computable_authGMWCaps_unary n hcap
  obtain ⟨certMul⟩ := hComMulWordProtocolOfBitOT_isPPT hpair
  exact authGMWHybridWord_isPPT_compose n (ComputableInPolyTime.unary_to_binary.comp hcap)
    (back := singleSlotPort (multiHComOfBitOTCompNetPort n) fun _ => hComMulOfBitOTCompNetPort)
    (Fin.cases (multiHComWordProtocolOfBitOT_isPPT n hmulti) fun e =>
      ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

/-- `authGMWWordSlotSimOfBitOT n cap` is `SteadyAdversaryAdmissible` against
`authGMWOfHCom2OTRealNetPort n` whenever `cap` is computable in polynomial time from unary `κ` to
unary `cap κ`. -/
theorem steadyAdversaryAdmissible_authGMWWordSlotSimOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWOfHCom2OTRealNetPort n) (authGMWOfBitOTRealNetPort n)
      (authGMWWordSlotSimOfBitOT n cap) := by
  obtain ⟨-, hpair, hcom⟩ := computable_authGMWCaps_unary n hcap
  exact SteadyAdversaryAdmissible.hetMultiHybridSim (authGMWPartyPort n) (authGMWNetPort n)
    (authGMWSubPartyPort n)
    (singleSlotPort (multiHComOfBitOTCompNetPort n) fun _ => hComMulOfBitOTCompNetPort)
    (singleSlotPort (multiHComCompNetPort n) fun _ => hComMulOfHCom2OTCompNetPort)
    (Fin.cases
      (SteadyAdversaryAdmissible.multiHybridSim (multiHComPartyPort n) (multiHComNetPort n)
        fun e => (steadyAdversaryAdmissible_hCom2BitOTSimWord hcom).embedDummySim
          hcomIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))
      fun e => (steadyAdversaryAdmissible_hComMulWordSlotSimOfBitOT hpair).embedDummySim
        hcomMulIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- `authGMWWordSimOfBitOT n cap` is `SteadyAdversaryAdmissible` against `authGMWIdealNetPort n`
whenever `cap` is computable in polynomial time from unary `κ` to unary `cap κ`, allowing outer
protocols to compose with it. -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfBitOTRealNetPort n)
      (authGMWWordSimOfBitOT n cap) :=
  (steadyAdversaryAdmissible_authGMWWordSlotSimOfBitOT n hcap).compSim
    (steadyAdversaryAdmissible_authGMWWordSimOfHCom2OT n
      (ComputableInPolyTime.unary_to_binary.comp hcap))

/-- `authGMWWordSimOfBitOT n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordSimOfBitOT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    (authGMWWordSimOfBitOT n cap).IsPPT (authGMWIdealNetPort n) (authGMWOfBitOTRealNetPort n) :=
  let ⟨cert, _⟩ := (steadyAdversaryAdmissible_authGMWWordSimOfBitOT n hcap).steady
  ⟨cert⟩

/-- Every `SteadyAdversaryAdmissible` adversary `A` on `authGMWWordProtocolOfBitOT n cap` compiles
to a uniform strict-PPT adversary `compSim (authGMWWordSimOfBitOT n cap) A` on
`fAuthGMWWord n cap`. -/
theorem isPPT_compSim_authGMWWordSimOfBitOT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWOfBitOTRealNetPort n) control A) :
    (compSim (authGMWWordSimOfBitOT n cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWWordSimOfBitOT_isPPT n hcap)

/-! ### Pointwise statistical bounds -/

section CallBudget

open Polynomial

private theorem authGMWWordSlotSimOfBitOT_isBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) :
    (authGMWWordSlotSimOfBitOT n cap κ C).IsBounded (authGMWBitOTSlotSimBudget n κ) := by
  let pS : Polynomial ℕ := Polynomial.C (pairCount n + 1) * (288 * X + 287) + 3
  have hcom : (multiHybridSim (In := MultiHComInput n) (Out := MultiHComOutput n)
      (NetQ := MultiHComNetQ n) (NetR := MultiHComNetR)
      (multiHComPairSimOfBitOT n (authGMWMultiCap n cap))).PolyBounded pS :=
    (multiHybridSim_polyBounded fun e => embedDummySim_polyBounded (pair0 e) (pair1 e)
      (pair0_ne_pair1 e) (hCom2BitOTSimWord_polyBounded _)).mono fun k => by
        simp only [pS, eval_add, eval_mul, eval_X, eval_C, eval_one, eval_ofNat]
        nlinarith
  have hmul : (hComMulWordSlotSimOfBitOT (authGMWPairCap cap)).PolyBounded pS :=
    fun k C₂ => (hComMulWordSlotSimOfBitOT_isBounded _ k C₂).mono (by
      simp only [hComMulBitOTSlotSimBudget, pS, eval_add, eval_mul, eval_X, eval_C, eval_ofNat]
      nlinarith)
  refine (hetMultiHybridSim_polyBounded (Fin.cases hcom fun e =>
    embedDummySim_polyBounded (pair0 e) (pair1 e) (pair0_ne_pair1 e) hmul) κ C).mono (le_of_eq ?_)
  simp only [authGMWBitOTSlotSimBudget, pS, eval_add, eval_mul, eval_X, eval_C, eval_one,
    eval_ofNat]

end CallBudget

/-- Replacing all `2 * pairCount n` ideal `fHCom2Word` sessions of
`authGMWWordProtocolOfHCom2OT n cap` by `hCom2BitOTWordProtocol` costs at most
`authGMWBitOTComErr n κ`, for every `n : ℕ` (including `n = 0`), `cap`, `C`, `κ`, `z`, and every
(possibly unbounded) environment `Z`. -/
theorem advantage_authGMWWordProtocolOfBitOT_slotSim_le (n : ℕ) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n)) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBitOT n cap) (authGMWWordProtocolOfHCom2OT n cap)
        (dummyAdversary n _ _) (authGMWWordSlotSimOfBitOT n cap) C Z κ z ≤
      authGMWBitOTComErr n κ := by
  have htail (e : Fin (pairCount n)) (D : Environment n HComMulInput HComMulOutput
      (RoutedNetQ n HComMulInput HComMulOfBitOTCompNetQ)
      (RoutedNetR HComMulOutput HComMulOfBitOTCompNetR)) :
      advantage
          ((hComMulWordProtocolOfBitOT (authGMWPairCap cap)).embedPair
            (pair0 e) (pair1 e) (pair0_ne_pair1 e))
          ((hComMulWordProtocolOfHCom2OT (authGMWPairCap cap)).embedPair
            (pair0 e) (pair1 e) (pair0_ne_pair1 e))
          (dummyAdversary n _ _)
          (embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
            (hComMulWordSlotSimOfBitOT (authGMWPairCap cap))) C D κ z ≤
        ((2 * max (κ + 1) (2 * κ) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
    rw [advantage, exec_embedPair_dummy, exec_embedPair_sim]
    exact advantage_hComMulWordProtocolOfBitOT_slotSim_le _ _ _ κ z
  refine (advantage_composeHetFamily_le_sum (authGMWHybridWord n cap)
    (authGMWSubFamilyOfBitOT n cap) (authGMWSubFamilyOfHCom2OT n cap) _ C Z κ z).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add
    ((advantage_multiHComWordOfBitOT_pairs_le (authGMWMultiCap n cap) C _ κ z).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right _
        (card_mul_sub_le_pairCount C))) zero_le))
    (Finset.sum_le_sum fun e _ => htail e _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, authGMWBitOTComErr]
  push_cast
  ring

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol
described in the module docstring; not ITM UC [Canetti2020]): for an arbitrary, possibly unbounded,
adversary `A` and an environment `Z` that together make at most `q` calls, the distinguishing
advantage between `authGMWWordProtocolOfBitOT n cap` with `A` and `fAuthGMWWord n cap` with
`compSim (authGMWWordSimOfBitOT n cap) A` is at most `authGMWOfBitOTErr n cap κ q`. -/
theorem advantage_authGMWWordProtocolOfBitOT_compSim_le (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBitOT n cap) A) C Z κ z ≤
      authGMWOfBitOTErr n cap κ q := by
  rw [advantage_compSim]
  exact (advantage_triangle _ (authGMWWordProtocolOfHCom2OT n cap) _ _
    (authGMWWordSlotSimOfBitOT n cap) _ C _ κ z).trans (add_le_add
      (advantage_authGMWWordProtocolOfBitOT_slotSim_le n cap C _ κ z)
      (advantage_authGMWWordProtocolOfHCom2OT_compSim_le n cap (authGMWWordSlotSimOfBitOT n cap)
        C _ κ _ z (Machine.isQueryBounded_link (Machine.isBounded_liftRight _
          (authGMWWordSlotSimOfBitOT_isBounded n cap κ C)) hq)))

/-- Intermediate `#1212` step (same model boundary as
`advantage_authGMWWordProtocolOfBitOT_compSim_le`): whenever `C` is downward closed
(`∀ i j, i < j → j ∈ C → i ∈ C`), the string-OT error term vanishes and the bound
`authGMWOfBitOTBaseErr n cap κ` holds for every (possibly unbounded) adversary and environment. -/
theorem advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact (n : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfBitOT n cap) A) C Z κ z ≤
      authGMWOfBitOTBaseErr n cap κ := by
  rw [advantage_compSim]
  exact (advantage_triangle _ (authGMWWordProtocolOfHCom2OT n cap) _ _
    (authGMWWordSlotSimOfBitOT n cap) _ C _ κ z).trans (add_le_add
      (advantage_authGMWWordProtocolOfBitOT_slotSim_le n cap C _ κ z)
      (advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact n cap
        (authGMWWordSlotSimOfBitOT n cap) hC _ κ z))

/-- `authGMWOfBitOTErr n cap κ (q κ)` is negligible for every fixed `n : ℕ` and polynomially
bounded capacity and call schedules `cap`, `q`. -/
theorem negligible_authGMWOfBitOTErr (n : ℕ) {cap q : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => authGMWOfBitOTErr n cap κ (q κ)) := by
  have hmax : PolynomiallyBounded (fun κ : ℕ => 2 * max (κ + 1) (2 * κ)) :=
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => 4 * κ + 2)).mono
      (Filter.Eventually.of_forall fun κ => by dsimp only; omega)
  have hq' : PolynomiallyBounded
      (fun κ => ucAbsorbBound (q κ) (authGMWBitOTSlotSimBudget n κ)) := by
    unfold ucAbsorbBound authGMWBitOTSlotSimBudget
    fun_prop
  have hrest := negligible_authGMWOfHCom2OTErr n hcapPoly hq'
  unfold authGMWOfBitOTErr authGMWBitOTComErr
  negligible

/-! ### Source profiles -/

/-- Library construction (no cited definition): source profile of `authGMWWordProtocolOfBitOT`
over control port `control`. Adversaries are `SteadyAdversaryAdmissible` (`#5293`). Environments are
unrestricted beyond strict PPT when `C` is downward closed, and otherwise require a polynomial call
bound on `absorbAdversary C A Z` (`#10521`). -/
@[expose] def authGMWOfBitOTSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R where
  network := authGMWOfBitOTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWOfBitOTRealNetPort n) control A
  tester A C Z := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∃ pZ, (absorbAdversary C A Z).PolyBounded pZ

/-- `authGMWOfBitOTSource n control` indexed by the total call count `q : ℕ` of
`absorbAdversary C A Z` when `C` is not downward closed (mirroring
`authGMWOfHCom2OTCallSource`). -/
@[expose] def authGMWOfBitOTCallSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R ℕ where
  adversary := (authGMWOfBitOTSource n control).Eligible control
  tester κ q A C Z draw := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- `dummyAdversary` is eligible in `authGMWOfBitOTSource n` over `authGMWOfBitOTRealNetPort n`. -/
theorem authGMWOfBitOTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (authGMWOfBitOTSource n (authGMWOfBitOTRealNetPort n)).Eligible
      (authGMWOfBitOTRealNetPort n)
      (dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfBitOTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWOfBitOTRealNetPort n)⟩

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `C` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
pairing every eligible adversary `A` with `compSim (authGMWWordSimOfBitOT n cap) A` against
`fAuthGMWWord n cap`, with error `authGMWOfBitOTErr n cap κ q`. -/
theorem authGMWWordOfBitOT_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : (authGMWOfBitOTSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfBitOTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfBitOT n cap) A) (fun _ q => q) (authGMWOfBitOTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfBitOT n hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_authGMWWordProtocolOfBitOT_compSim_le_of_exact n cap A hC Z κ
        z).trans (add_le_add_right (le_add_of_nonneg_right zero_le) _))
      fun hq => advantage_authGMWWordProtocolOfBitOT_compSim_le n cap A C Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `C` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteEmulates`
of `fAuthGMWWord n cap` by `authGMWWordProtocolOfBitOT n cap` over local ideal pairwise `fot Bool`
alone, with adversary-uniform error `authGMWOfBitOTErr n cap κ q`. -/
theorem authGMWWordOfBitOT_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfBitOTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol (fun _ q => q)
      (authGMWOfBitOTErr n cap) :=
  fun _ hA => ⟨_, authGMWWordOfBitOT_concreteWitness_of_syncBarrier n hcap control hA⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, polynomially call-bounded tester when `C` is not
downward closed, uncapped target `#10521`; not ITM UC [Canetti2020]): asymptotic
`Computational.Witness` pairing every eligible adversary `A` with
`compSim (authGMWWordSimOfBitOT n cap) A` against `fAuthGMWWord n cap`. -/
theorem authGMWWordOfBitOTWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfBitOTCompNetQ n) (AuthGMWOfBitOTCompNetR n) Q R}
    (hA : (authGMWOfBitOTSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfBitOTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfBitOT n cap) A) := by
  have w := authGMWWordOfBitOT_concreteWitness_of_syncBarrier n hcap control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_authGMWOfBitOTErr n hcap.polynomiallyBounded (.const 0))
      fun κ => w.bound κ 0 C Z draw (.inl hC)
  · exact negligible_of_le (negligible_authGMWOfBitOTErr n hcap.polynomiallyBounded (by fun_prop))
      fun κ => w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` (polynomially
call-bounded tester when `C` is not downward closed, uncapped target `#10521`; not ITM UC
[Canetti2020]): against `dummyAdversary`, `authGMWWordSimOfBitOT n cap` itself is an asymptotic
`Computational.Witness` for `fAuthGMWWord n cap`. -/
theorem authGMWWordOfBitOTDummyWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfBitOTRealNetPort n)
      (authGMWOfBitOTSource n (authGMWOfBitOTRealNetPort n))
      (authGMWWordTarget n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n))
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfBitOTRealQ n) (AuthGMWOfBitOTRealR n))
      (authGMWWordSimOfBitOT n cap) :=
  have w := authGMWWordOfBitOTWitness_of_syncBarrier n hcap (authGMWOfBitOTRealNetPort n)
    (authGMWOfBitOTSource_eligible_dummy n)
  ⟨⟨authGMWWordSimOfBitOT_isPPT n hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ =>
    (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, polynomially call-bounded tester when `C` is not
downward closed, uncapped target `#10521`; neither unrestricted `Computational.Realizes` nor ITM UC
[Canetti2020]): asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fAuthGMWWord n cap` by
`authGMWWordProtocolOfBitOT n cap` over local ideal pairwise `fot Bool` alone, for every fixed
`n ≥ 1` and every `cap` computable in polynomial time from unary `κ` to unary `cap κ`. -/
theorem authGMWWordOfBitOT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfBitOTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordOfBitOTWitness_of_syncBarrier n hcap control hA⟩

/-- `authGMWWordOfBitOT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, with the same model
boundary, transferred to the abstract ideal functionality `fAuthGMW n cap` along
`eval_exec_fAuthGMWWord_eq`. -/
theorem authGMWWordOfBitOT_emulatesOn_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfBitOTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfBitOT n cap) (fAuthGMW n cap).toProtocol :=
  fun _ hA =>
    let w := authGMWWordOfBitOTWitness_of_syncBarrier n hcap control hA
    ⟨_, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq (eval_exec_fAuthGMWWord_eq n cap _ C Z))⟩

end Cslib.Crypto.Protocols.UC

end

end
