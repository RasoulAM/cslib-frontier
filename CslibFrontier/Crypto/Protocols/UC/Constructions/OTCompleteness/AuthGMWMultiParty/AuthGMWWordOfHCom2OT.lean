/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.PairEmbedSim
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Party Authenticated GMW over `(fHCom2Word, fot Bool)`

Intermediate step of `#1212`: `authGMWWordProtocolOfHCom2OT` replaces the `pairCount n` ideal
pairwise `fHComMulWord` subroutines on the tail sessions of `authGMWWordProtocolOfHCom2` with
pairwise-embedded copies of `hComMulWordProtocolOfHCom2OT`, leaving session `0`
(`multiHComWordProtocol` over pairwise `fHCom2Word`) in place. The resulting `n`-party strict-PPT
protocol realizes `fAuthGMWWord` (and abstract `fAuthGMW`) using only local ideal pairwise
`fHCom2Word` and `fot Bool` subroutines: no ideal `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
or `fMulOTWord` remains.

The tail simulator `authGMWWordTailSimOfHCom2OT` runs `hetMultiHybridSim` with `dummyAdversary` on
session `0` and `embedDummySim` of `hComMulWordSimOfHCom2OT` on each tail session `e.succ`,
targeting `authGMWWordProtocolOfHCom2`. Composing it with `authGMWWordSimOfHCom2` and
`authGMWSimWord` yields `authGMWWordSimOfHCom2OT` against `fAuthGMWWord`. Because `authGMWSimWord`
is itself `SteadyAdversaryAdmissible` (`steadyAdversaryAdmissible_authGMWSimWord`), both
`authGMWWordTailSimOfHCom2OT` and `authGMWWordSimOfHCom2OT` are `SteadyAdversaryAdmissible`.

## Call budgets and corruption-set asymmetry

Each pairwise session `e : Fin (pairCount n)` embeds `pair0 e < pair1 e` as role `0` (string-OT
sender) and `pair1 e` as role `1` (string-OT receiver). In `hComMulWordProtocolOfHCom2OT`, string OT
over bit OT is simulated with zero error unless role `1` is the only corrupted party of the pair.
Consequently, whenever `C : Finset (Fin n)` is downward closed (`∀ i j : Fin n, i < j → j ∈ C →
i ∈ C`, e.g. `∅`, `{0}`, `{0, 1}`, or `Finset.univ`, and every `C` for `n ≤ 1`), no string-OT error
term appears and no call bound is needed
(`advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact`). Otherwise (some `i < j` has `i ∉ C`
and `j ∈ C`, e.g. `{1}` or `{1, 2}` at `n = 3`), the bound counts the total calls `q` of
`absorbAdversary C A Z κ z`.

To bound `q` on the single-hop environments without certifying call budgets for `hComMulSimWord` or
`comAndSimWord`, the tail-slot proof factors through the intermediate parallel family running
`hComMulWordProtocolOfHCom2` against `hComMulWordSlotSimOfOT` (constant call budget `147`): only the
string-OT replacement step requires `isQueryBounded_hetSessionHopEnv`, while the second step to
`fHComMulWord` uses the unbounded-environment bound
`advantage_hComMulWordProtocolOfHCom2_compSim_le` via `SSP.advantage_parFinDep_le_sum`.

Following `HComMulWordOfHCom2OT`, concrete emulation is indexed by the call count `q : ℕ`
(`authGMWOfHCom2OTCallSource`, `authGMWWordCallTarget`) rather than `Computational.RuntimeBudget`:
in an untruncated execution over unbounded-reply ports, `Computational.RuntimeBudget` bounds neither
the adversary nor the environment's untruncated call count (`#10521`).

## Statistical error

`authGMWOfHCom2OTBaseErr n cap κ` sums the three corruption-set-independent bounds:
`pairCount n * hComMulOfHCom2Err (authGMWPairCap cap) κ`,
`n * authGMWMultiCap n cap κ * 2⁻¹ ^ (κ + 1)`, and `authGMWWordErr n cap κ`.
`authGMWOfHCom2OTErr n cap κ q` adds
`pairCount n * hComMulOTErr κ (authGMWOfHCom2OTCalls n κ q)`. Both vanish at `n = 0`; at `n = 1`
(`pairCount 1 = 0`) only the `multiHComWordProtocol` term remains (vanishing at `cap κ = 0`); for
`n ≥ 2`, `authGMWPairCap cap κ = 1 + mpGMWPairStride κ * cap κ ≥ 1`, so `authGMWOfHCom2OTBaseErr`
stays positive even at `cap κ = 0`.

## Model boundary and scope

Every result is an intermediate step toward `#1212`, not unrestricted `Computational.Realizes` or
`Computational.BoundedEmulation`, in this library's constant-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model, with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
`_of_syncBarrier` suffix matches `AuthGMWWordRealize` and `MaliciousGMWWordOfHCom2` and marks the
inherited synchronous-barrier and implicit-broadcast stand-ins:

* **Synchronous barriers and implicit broadcast (`#1212`):** inherits `authGMWHybridWord`'s
  monolithic `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort` barriers,
  direct corruption-set branching, implicit relay of the input owner's `mpGMWPairLinIn` check, and
  shared write-once public transcript (`AuthGMWHybridState.pub`), together with
  `multiHComHybridWord`'s implicit non-equivocating authenticated broadcast
  (`MultiHComHybridWordState.pub`, not an explicit broadcast subroutine) and unconditional
  synchronous abort (`MultiHComNetQ.abort` / `MultiHComHybridWordState.setAbortAll`, even when
  `C = ∅`).
* **Local hybrid functionalities and inline channels (`#1212`):** `pairCount n` local ideal
  pairwise `fHCom2Word` sessions (inside `multiHComWordProtocol` on session `0`) and, on each of the
  `pairCount n` tail sessions, one local ideal `fHCom2Word` session (inside `comAndWordProtocol`)
  plus nested dynamic-SID local ideal `fot Bool` sessions (inside `dynStringOTWordProtocol`,
  oriented `pair0 e → pair1 e`). The authenticated ciphertext channel of `stringOTHybrid` and the
  authenticated proof announcement of `comAndHybridWord` are modeled inline, and challenge
  deliveries accept adversary-supplied bit lists.
* **Adversaries (`#5293`):** `authGMWOfHCom2OTSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`; `dummyAdversary` is eligible
  (`authGMWOfHCom2OTSource_eligible_dummy`). Pointwise bounds hold for all (possibly unbounded)
  adversaries.
* **Environments and uncapped target (`#10521`):** environments are unrestricted beyond strict PPT
  for downward-closed `C`, and otherwise require a polynomial call bound on
  `absorbAdversary C A Z`. The target profile `authGMWWordTarget` imposes no
  `Computational.ExecCap` bound.
* **Party count and capacity:** `n` is a fixed constant (`[NeZero n]` for ports, profiles, and
  strict-PPT theorems; pointwise bounds cover `n = 0`). Strict-PPT and concrete theorems assume only
  `ComputableInPolyTime cap encUnary encNat`; asymptotic theorems additionally assume
  `PolynomiallyBounded cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTNQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTNR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTCompNetQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTCompNetR`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTRealQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOfHCom2OTRealR`: network query and reply types.
* `Cslib.Crypto.Protocols.UC.authGMWSubOfHCom2OTNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTCompNetPort`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTRealNetPort`: subroutine, composed, and routed ports.
* `Cslib.Crypto.Protocols.UC.authGMWSubFamilyOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2OT`: subroutine family and composed protocol.
* `Cslib.Crypto.Protocols.UC.authGMWWordTailSimOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordSimOfHCom2OT`: tail-slot simulator (against
  `authGMWWordProtocolOfHCom2`) and full simulator (against `fAuthGMWWord`).
* `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTCalls`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTBaseErr`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTErr`: single-hop call bound and error functions.
* `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTSource`,
  `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTCallSource`,
  `Cslib.Crypto.Protocols.UC.authGMWWordCallTarget`: asymptotic and call-indexed profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMWWordProtocolOfHCom2OT_isPPT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWWordTailSimOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.steadyAdversaryAdmissible_authGMWWordSimOfHCom2OT`,
  `Cslib.Crypto.Protocols.UC.authGMWWordSimOfHCom2OT_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_authGMWWordSimOfHCom2OT`: strict-PPT and steadiness
  certificates.
* `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfHCom2OT_tailSim_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWordProtocolOfHCom2OT_compSim_le`,
  `Cslib.Crypto.Protocols.UC.negligible_authGMWOfHCom2OTErr`: pointwise bounds and negligibility.
* `Cslib.Crypto.Protocols.UC.authGMWOfHCom2OTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_concreteEmulates_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OTDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier`, and
  `Cslib.Crypto.Protocols.UC.authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`
  (concrete and asymptotic emulation of `fAuthGMWWord` and `fAuthGMW`).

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

/-- Subroutine backdoor query type family for `authGMWWordProtocolOfHCom2OT`: session `0` exposes
`MultiHComCompNetQ n`, and each tail session `e.succ` exposes `HComMulOfHCom2OTCompNetQ`. -/
@[expose, reducible] def AuthGMWOfHCom2OTNQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComCompNetQ n) fun _ => HComMulOfHCom2OTCompNetQ

/-- Subroutine backdoor reply type family for `authGMWWordProtocolOfHCom2OT`: session `0` exposes
`MultiHComCompNetR`, and each tail session `e.succ` exposes `HComMulOfHCom2OTCompNetR`. -/
@[expose, reducible] def AuthGMWOfHCom2OTNR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComCompNetR fun _ => HComMulOfHCom2OTCompNetR

/-- Composed heterogeneous network query type of `authGMWWordProtocolOfHCom2OT n cap`. -/
abbrev AuthGMWOfHCom2OTCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) fun j =>
    RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2OTNQ n j)

/-- Composed heterogeneous network reply type of `authGMWWordProtocolOfHCom2OT n cap`. -/
abbrev AuthGMWOfHCom2OTCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) ×
    RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfHCom2OTNR n j))

/-- Statically routed real-network query type of `authGMWWordProtocolOfHCom2OT n cap`. -/
abbrev AuthGMWOfHCom2OTRealQ (n : ℕ) : Type :=
  RoutedNetQ n (AuthGMWInput n) (AuthGMWOfHCom2OTCompNetQ n)

/-- Statically routed real-network reply type of `authGMWWordProtocolOfHCom2OT n cap`. -/
abbrev AuthGMWOfHCom2OTRealR (n : ℕ) : Type :=
  RoutedNetR AuthGMWOutput (AuthGMWOfHCom2OTCompNetR n)

/-- Subroutine network port family for `authGMWWordProtocolOfHCom2OT`: `multiHComCompNetPort n` on
session `0` and `hComMulOfHCom2OTCompNetPort` on each tail session, behind
`authGMWSubPartyPort n`. -/
@[expose] def authGMWSubOfHCom2OTNetPort (n : ℕ) [NeZero n] (j : Fin (pairCount n + 1)) :
    WordPort (RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2OTNQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfHCom2OTNR n j)) :=
  (authGMWSubPartyPort n j).sum
    (singleSlotPort (multiHComCompNetPort n) (fun _ => hComMulOfHCom2OTCompNetPort) j)

/-- Composed heterogeneous network port of `authGMWWordProtocolOfHCom2OT n cap`. -/
@[expose] def authGMWOfHCom2OTCompNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) :=
  (authGMWNetPort n).hetMultiNet (authGMWSubOfHCom2OTNetPort n)

/-- Statically routed real-network port of `authGMWWordProtocolOfHCom2OT n cap`. -/
@[expose] def authGMWOfHCom2OTRealNetPort (n : ℕ) [NeZero n] :
    WordPort (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n) :=
  (authGMWPartyPort n).sum (authGMWOfHCom2OTCompNetPort n)

/-- Subroutine protocol family instantiating session `0` with `multiHComWordProtocol` and each tail
session `e.succ` with `hComMulWordProtocolOfHCom2OT` embedded on `(pair0 e, pair1 e)`. -/
@[expose] def authGMWSubFamilyOfHCom2OT (n : ℕ) (cap : ℕ → ℕ) : (j : Fin (pairCount n + 1)) →
    Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
      (AuthGMWOfHCom2OTNQ n j) (AuthGMWOfHCom2OTNR n j) :=
  singleSlotProto (multiHComWordProtocol n (authGMWMultiCap n cap)) fun e =>
    (hComMulWordProtocolOfHCom2OT (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Library construction (no cited definition): composed `n`-party authenticated-GMW word-state
protocol over pairwise `fHCom2Word` and pairwise `(fHCom2Word, fot Bool)`, inheriting the
synchronous-barrier and implicit-broadcast stand-ins of `authGMWHybridWord` and
`multiHComHybridWord` (`#1212`). -/
@[expose] def authGMWWordProtocolOfHCom2OT (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) :=
  composeHetFamily (authGMWHybridWord n cap) (authGMWSubFamilyOfHCom2OT n cap)

/-- Parallel tail-slot simulator translating `authGMWWordProtocolOfHCom2OT n cap` to
`authGMWWordProtocolOfHCom2 n cap`: keeps session `0` via `dummyAdversary` and lifts
`hComMulWordSimOfHCom2OT` onto each pairwise session `e.succ` via `embedDummySim`. -/
@[expose] def authGMWWordTailSimOfHCom2OT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2CompNetQ n) (AuthGMWOfHCom2CompNetR n)
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n) :=
  hetMultiHybridSim (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
    (NQ₁ := AuthGMWOfHCom2OTNQ n) (NR₁ := AuthGMWOfHCom2OTNR n)
    (NQ₂ := AuthGMWOfHCom2NQ n) (NR₂ := AuthGMWOfHCom2NR n)
    (Fin.cases (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) fun e =>
      embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (hComMulWordSimOfHCom2OT (authGMWPairCap cap)))

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`authGMWWordProtocolOfHCom2OT n cap` against `fAuthGMWWord n cap`. -/
@[expose] def authGMWWordSimOfHCom2OT (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n)
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n) :=
  compSim (authGMWSimWord n cap)
    (compSim (authGMWWordSimOfHCom2 n cap) (authGMWWordTailSimOfHCom2OT n cap))

/-- Upper bound on the calls reaching a single pairwise `hComMulWordProtocolOfHCom2OT` session in
the string-OT hybrid hop when `q` calls enter `authGMWWordProtocolOfHCom2OT n cap`: `q` absorbed by
`authGMWHybridBudget n` and then by the `(pairCount n + 1)`-session `sessionHopPoly` bound for
`pπ = n + 912 * κ ^ 2 + 3740 * κ + 3649`, `pφ = n + 24 * κ ^ 2 + 104 * κ + 109`, and `pD = 147`. -/
@[expose] def authGMWOfHCom2OTCalls (n κ q : ℕ) : ℕ :=
  ucAbsorbBound (ucAbsorbBound q (authGMWHybridBudget n))
    ((pairCount n + 1) * (150 * n + 4488 * κ ^ 2 + 19236 * κ + 20038))

/-- Call-independent part of the statistical error of `authGMWWordProtocolOfHCom2OT n cap` against
`fAuthGMWWord n cap`: sums the `pairCount n` pairwise `hComMulOfHCom2Err` terms, the session-`0`
`multiHComWordProtocol` term, and `authGMWWordErr n cap κ`. -/
@[expose] def authGMWOfHCom2OTBaseErr (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  (pairCount n : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap cap) κ +
    ((n * authGMWMultiCap n cap κ : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) +
    authGMWWordErr n cap κ

/-- Total statistical error of `authGMWWordProtocolOfHCom2OT n cap` against `fAuthGMWWord n cap`
when `q` calls enter the composition. -/
@[expose] def authGMWOfHCom2OTErr (n : ℕ) (cap : ℕ → ℕ) (κ q : ℕ) : ℝ≥0 :=
  authGMWOfHCom2OTBaseErr n cap κ +
    (pairCount n : ℝ≥0) * hComMulOTErr κ (authGMWOfHCom2OTCalls n κ q)

/-! ### Strict-PPT and steadiness certificates -/

/-- `authGMWWordProtocolOfHCom2OT n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever
`cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWWordProtocolOfHCom2OT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordProtocolOfHCom2OT n cap).IsPPT
      (authGMWPartyPort n) (authGMWOfHCom2OTCompNetPort n) := by
  obtain ⟨certMul⟩ := hComMulWordProtocolOfHCom2OT_isPPT (computable_authGMWPairCap hcap)
  exact composeHetFamily_isPPT_of_steady (subParty := authGMWSubPartyPort n)
    (back := singleSlotPort (multiHComCompNetPort n) fun _ => hComMulOfHCom2OTCompNetPort)
    (fun j => by
      cases j using Fin.cases with
      | zero => exact WordPort.computable_partyIndex (multiHComIn n)
      | succ _ => exact WordPort.computable_partyIndex hcomMulIn)
    (authGMWHybridWordCert n hcap) (authGMWHybridWordCert_growth_replyBound n hcap)
    (fun p _ => netCostBound n p.secParam (cap p.secParam))
    ((computable_netCostBound n hcap).comp (by realize_ppt))
    (fun p ⟨ch, w⟩ s => by
      cases ch with
      | inl _ =>
        exact (isCostBounded_authGMWHybridWord_party cap p.secParam p.corrupted
          ((authGMWPartyPort n).queryDecoder.decode w) s).mono (Nat.zero_le _)
      | inr _ =>
        exact isCostBounded_netHandleWord p.secParam (cap p.secParam) p.corrupted
          ((authGMWNetPort n).queryDecoder.decode w) s)
    (fun j => by
      cases j using Fin.cases with
      | zero => exact multiHComWordProtocol_isPPT n (computable_authGMWMultiCap n hcap)
      | succ e => exact ⟨certMul.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)⟩)

/-- `authGMWWordTailSimOfHCom2OT n cap` is `SteadyAdversaryAdmissible` against
`authGMWOfHCom2RealNetPort n` whenever `cap` is computable in polynomial time from unary `κ` to
binary `encNat`. -/
theorem steadyAdversaryAdmissible_authGMWWordTailSimOfHCom2OT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWOfHCom2RealNetPort n) (authGMWOfHCom2OTRealNetPort n)
      (authGMWWordTailSimOfHCom2OT n cap) := by
  have hmul := steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT (computable_authGMWPairCap hcap)
  exact SteadyAdversaryAdmissible.hetMultiHybridSim (authGMWPartyPort n) (authGMWNetPort n)
    (authGMWSubPartyPort n)
    (singleSlotPort (multiHComCompNetPort n) fun _ => hComMulOfHCom2OTCompNetPort)
    (singleSlotPort (multiHComCompNetPort n) fun _ => hcomMulBackPort)
    (Fin.cases (steadyAdversaryAdmissible_dummy n (multiHComRealNetPort n)) fun e =>
      hmul.embedDummySim hcomMulIn (pair0 e) (pair1 e) (pair0_ne_pair1 e))

/-- `authGMWWordSimOfHCom2OT n cap` is `SteadyAdversaryAdmissible` against `authGMWIdealNetPort n`
whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`, allowing outer
protocols to compose with it. -/
theorem steadyAdversaryAdmissible_authGMWWordSimOfHCom2OT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    SteadyAdversaryAdmissible (authGMWIdealNetPort n) (authGMWOfHCom2OTRealNetPort n)
      (authGMWWordSimOfHCom2OT n cap) :=
  ((steadyAdversaryAdmissible_authGMWWordTailSimOfHCom2OT n hcap).compSim
    (steadyAdversaryAdmissible_authGMWWordSimOfHCom2 n hcap)).compSim
    (steadyAdversaryAdmissible_authGMWSimWord n hcap)

/-- `authGMWWordSimOfHCom2OT n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem authGMWWordSimOfHCom2OT_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMWWordSimOfHCom2OT n cap).IsPPT (authGMWIdealNetPort n) (authGMWOfHCom2OTRealNetPort n) :=
  let ⟨cert, _⟩ := (steadyAdversaryAdmissible_authGMWWordSimOfHCom2OT n hcap).steady
  ⟨cert⟩

/-- Every `SteadyAdversaryAdmissible` adversary `A` on `authGMWWordProtocolOfHCom2OT n cap` compiles
to a uniform strict-PPT adversary `compSim (authGMWWordSimOfHCom2OT n cap) A` on
`fAuthGMWWord n cap`. -/
theorem isPPT_compSim_authGMWWordSimOfHCom2OT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : SteadyAdversaryAdmissible (authGMWOfHCom2OTRealNetPort n) control A) :
    (compSim (authGMWWordSimOfHCom2OT n cap) A).IsPPT (authGMWIdealNetPort n) control :=
  hA.isPPT_compSim (authGMWWordSimOfHCom2OT_isPPT n hcap)

/-! ### Call-budget helpers for the string-OT hybrid hop -/

private def hComMulAbsOT (cap : ℕ → ℕ) :
    Protocol 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ HComMulOfHCom2OTCompNetR :=
  composeHetFamily (hComMulHybrid cap)
    (twoSlotProto (comAndProtocol (mulExtCap cap)) (dynStringOTWordProtocol MulOTSID mulOTLen))

private def hComMulAbsHCom2 (cap : ℕ → ℕ) :
    Protocol 2 HComMulInput HComMulOutput HComMulOfHCom2CompNetQ HComMulOfHCom2CompNetR :=
  composeHetFamily (hComMulHybrid cap)
    (singleSlotProto (comAndProtocol (mulExtCap cap)) fun e : Fin 1 => hComMulIdealSubs cap e.succ)

private theorem eval_exec_hComMulWordOfHCom2OT_eq_abs (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput
      HComMulOfHCom2OTCompNetQ HComMulOfHCom2OTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (hComMulWordProtocolOfHCom2OT cap) A C Z κ z).eval =
      (exec (hComMulAbsOT cap) A C Z κ z).eval :=
  (eval_exec_composeHetFamily_hComMulHybridWord_eq cap _ A C Z κ z).trans
    (eval_exec_composeHetFamily_congr (hComMulHybrid cap)
      (σ := twoSlotProto (comAndWordProtocol (mulExtCap cap))
        (dynStringOTWordProtocol MulOTSID mulOTLen))
      (σ' := twoSlotProto (comAndProtocol (mulExtCap cap))
        (dynStringOTWordProtocol MulOTSID mulOTLen))
      (fun
        | 0, D => eval_exec_comAndWordProtocol_eq (mulExtCap cap) _ C D κ []
        | 1, _ => rfl) A Z z)

private theorem eval_exec_hComMulWordOfHCom2_eq_abs (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput
      HComMulOfHCom2CompNetQ HComMulOfHCom2CompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (hComMulWordProtocolOfHCom2 cap) A C Z κ z).eval =
      (exec (hComMulAbsHCom2 cap) A C Z κ z).eval :=
  (eval_exec_composeHetFamily_hComMulHybridWord_eq cap _ A C Z κ z).trans
    (eval_exec_composeHetFamily_congr (hComMulHybrid cap)
      (σ := singleSlotProto (comAndWordProtocol (mulExtCap cap)) fun e : Fin 1 =>
        hComMulWordIdealSubs cap e.succ)
      (σ' := singleSlotProto (comAndProtocol (mulExtCap cap)) fun e : Fin 1 =>
        hComMulIdealSubs cap e.succ)
      (fun
        | 0, D => eval_exec_comAndWordProtocol_eq (mulExtCap cap) _ C D κ []
        | 1, D => eval_exec_fMulOTWord_eq mulOTLen _ C D κ []) A Z z)

section CallBudgets

open Polynomial

private theorem hComMulAbsOT_polyBounded (cap : ℕ → ℕ) :
    (hComMulAbsOT cap).PolyBounded (912 * X ^ 2 + 3740 * X + 3649) := by
  have hlen (κ : ℕ) : mulOTLen κ ≤ (2 * X + 3 : Polynomial ℕ).eval κ := by
    simp only [mulOTLen, mulCheckReps, eval_add, eval_mul, eval_X, eval_ofNat]
    omega
  refine (composeHetFamily_polyBounded (hComMulHybrid_polyBounded cap)
    (σ := twoSlotProto (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
      (comAndProtocol (mulExtCap cap)) (dynStringOTWordProtocol MulOTSID mulOTLen))
    (pσ := 114 * X + 182) (fun
      | 0 => (comAndProtocol_polyBounded (mulExtCap cap)).mono fun κ => by
          simp only [eval_add, eval_mul, eval_X, eval_ofNat]
          omega
      | 1 => (dynStringOTWordProtocol_polyBounded MulOTSID hlen).mono fun κ => by
          simp only [eval_add, eval_mul, eval_X, eval_ofNat]
          omega)).mono fun κ => ?_
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
  exact le_of_eq (by ring)

private theorem hComMulAbsHCom2_polyBounded (cap : ℕ → ℕ) :
    (hComMulAbsHCom2 cap).PolyBounded (24 * X ^ 2 + 104 * X + 109) := by
  refine (composeHetFamily_polyBounded (hComMulHybrid_polyBounded cap)
    (σ := singleSlotProto (SubIn := HComMulSubIn) (SubOut := HComMulSubOut)
      (comAndProtocol (mulExtCap cap)) fun e : Fin 1 => hComMulIdealSubs cap e.succ)
    (pσ := 3 * X + 5) (fun
      | 0 => comAndProtocol_polyBounded (mulExtCap cap)
      | 1 => (hComMulIdealSubs_polyBounded cap 1).mono fun κ => by simp)).mono fun κ => ?_
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
  exact le_of_eq (by ring)

private theorem relayAdversary_polyBounded (n : ℕ) {Q R Q' R' : Type}
    (qMap : Q → Q') (rBack : Q → R' → R) :
    (relayAdversary n qMap rBack).PolyBounded 1 := fun _ _ => by
  rw [eval_one]
  exact ⟨.pure _ _, fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩

private theorem hComMulWordSlotSimOfOT_polyBounded :
    hComMulWordSlotSimOfOT.PolyBounded 147 :=
  (compSim_polyBounded
    (compSim_polyBounded (relayAdversary_polyBounded 2 _ _)
      (singleSlotSim_polyBounded (dynStringOTWordSim_polyBounded MulOTSID mulOTLen)))
    (relayAdversary_polyBounded 2 _ _)).mono fun _ => by simp

private abbrev authGMWTailSubs (n : ℕ) {NQ NR : Type}
    (π₀ : Protocol n (AuthGMWSubIn n 0) (AuthGMWSubOut n 0)
      (MultiHComCompNetQ n) MultiHComCompNetR)
    (π : Protocol 2 HComMulInput HComMulOutput NQ NR) :=
  singleSlotProto (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n) π₀ fun e =>
    π.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)

private theorem authGMWTailSubs_polyBounded (n : ℕ) (cap : ℕ → ℕ) {NQ NR : Type}
    {π : Protocol 2 HComMulInput HComMulOutput NQ NR} {p : Polynomial ℕ}
    (hπ : π.PolyBounded p) (hp : ∀ κ, 3 ≤ p.eval κ) :
    ∀ j, (authGMWTailSubs n (multiHComProtocol n (authGMWMultiCap n cap)) π j).PolyBounded
      (Polynomial.C n + p) :=
  Fin.cases
    ((multiHComProtocol_polyBounded n _).mono fun κ => by
      have := hp κ
      simp only [eval_add, eval_C]
      omega)
    fun k => (hπ.embedPair (pair0 k) (pair1 k) (pair0_ne_pair1 k)).mono fun κ => by
      simp only [eval_add]
      exact Nat.le_add_left _ _

private abbrev MidNQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComCompNetQ n) fun _ => HComMulOfHCom2CompNetQ

private abbrev MidNR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases MultiHComCompNetR fun _ => HComMulOfHCom2CompNetR

private def tailOTSimFam (n : ℕ) :
    (j : Fin (pairCount n + 1)) → Adversary n
      (RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWOfHCom2OTNQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (AuthGMWOfHCom2OTNR n j))
      (RoutedNetQ n (AuthGMWSubIn n j) (MidNQ n j))
      (RoutedNetR (AuthGMWSubOut n j) (MidNR n j)) :=
  Fin.cases (dummyAdversary n (MultiHComRealQ n) (MultiHComRealR n)) fun e =>
    embedDummySim (pair0 e) (pair1 e) (pair0_ne_pair1 e) hComMulWordSlotSimOfOT

private theorem isQueryBounded_tailOTHopEnv (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q)
    (e : Fin (pairCount n)) :
    OracleComp.IsQueryBounded
      (hetSessionHopEnv C (authGMWHybridWord n cap)
        (authGMWTailSubs n (multiHComProtocol n (authGMWMultiCap n cap))
          (hComMulAbsOT (authGMWPairCap cap)))
        (authGMWTailSubs n (multiHComProtocol n (authGMWMultiCap n cap))
          (hComMulAbsHCom2 (authGMWPairCap cap)))
        (tailOTSimFam n) Z e.succ κ z)
      (authGMWOfHCom2OTCalls n κ q) := by
  let pπ : Polynomial ℕ := Polynomial.C n + (912 * X ^ 2 + 3740 * X + 3649)
  let pφ : Polynomial ℕ := Polynomial.C n + (24 * X ^ 2 + 104 * X + 109)
  have hbudget : (sessionHopPoly (pairCount n + 1) (Polynomial.C q)
      (Polynomial.C (authGMWHybridBudget n)) pπ pφ 147).eval κ =
      authGMWOfHCom2OTCalls n κ q := by
    simp only [sessionHopPoly, sessionUnitPoly, eval_absorbPoly, authGMWOfHCom2OTCalls,
      ucAbsorbBound, pπ, pφ, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
    ring
  rw [← hbudget]
  refine isQueryBounded_hetSessionHopEnv (authGMWHybridWord_polyBounded n cap)
    (authGMWTailSubs_polyBounded n cap (hComMulAbsOT_polyBounded _) fun _ => by simp)
    (authGMWTailSubs_polyBounded n cap (hComMulAbsHCom2_polyBounded _) fun _ => by simp)
    (Fin.cases ((dummyAdversary_polyBounded n _ _).mono fun _ => by simp) fun k =>
      embedDummySim_polyBounded (pair0 k) (pair1 k) (pair0_ne_pair1 k)
        hComMulWordSlotSimOfOT_polyBounded) hq e.succ

end CallBudgets

/-! ### Pointwise statistical bounds -/

private theorem sum_fin_succ_le_of_zero {m : ℕ} {f : Fin (m + 1) → ℝ≥0} {b : ℝ≥0}
    (h0 : f 0 = 0) (hs : ∀ e : Fin m, f e.succ ≤ b) :
    ∑ j : Fin (m + 1), f j ≤ (m : ℝ≥0) * b := by
  rw [Fin.sum_univ_succ, h0, zero_add]
  exact (Finset.sum_le_sum fun e _ => hs e).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private theorem advantage_embedPair_dummy_eq {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (π : Protocol 2 In Out NQ₁ NR₁) (φ : Protocol 2 In Out NQ₂ NR₂)
    (S : Adversary 2 (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NQ₁) (RoutedNetR Out NR₁))
    (κ : ℕ) (z : List Bool) :
    advantage (π.embedPair p0 p1 hne) (φ.embedPair p0 p1 hne)
        (dummyAdversary n _ _) (embedDummySim p0 p1 hne S) C Z κ z =
      advantage π φ (dummyAdversary 2 _ _) S
        (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z := by
  rw [advantage, advantage, exec_embedPair_dummy, exec_embedPair_sim]

private theorem advantage_embedPair_sim_eq {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ NQ₃ NR₃ : Type}
    (p0 p1 : Fin n) (hne : p0 ≠ p1)
    (π₁ : Protocol 2 In Out NQ₁ NR₁) (π₂ : Protocol 2 In Out NQ₂ NR₂)
    (S₁ : Adversary 2 (RoutedNetQ 2 In NQ₃) (RoutedNetR Out NR₃)
      (RoutedNetQ 2 In NQ₁) (RoutedNetR Out NR₁))
    (S₂ : Adversary 2 (RoutedNetQ 2 In NQ₃) (RoutedNetR Out NR₃)
      (RoutedNetQ 2 In NQ₂) (RoutedNetR Out NR₂))
    (C : Finset (Fin n)) (Z : Environment n In Out (RoutedNetQ n In NQ₃) (RoutedNetR Out NR₃))
    (κ : ℕ) (z : List Bool) :
    advantage (π₁.embedPair p0 p1 hne) (π₂.embedPair p0 p1 hne)
        (embedDummySim p0 p1 hne S₁) (embedDummySim p0 p1 hne S₂) C Z κ z =
      advantage π₁ π₂ S₁ S₂
        (pairCorrupt p0 p1 hne C) (restrictPairEnv p0 p1 hne Z) κ z := by
  rw [advantage, advantage, exec_embedPair_sim, exec_embedPair_sim]

private theorem eval_exec_authGMWTailSubs_congr (n : ℕ) (cap : ℕ → ℕ) {NQ NR Q R : Type}
    {π π' : Protocol 2 HComMulInput HComMulOutput NQ NR}
    (hπ : ∀ C₂ Z₂ κ' z',
      (exec π (dummyAdversary 2 _ _) C₂ Z₂ κ' z').eval =
        (exec π' (dummyAdversary 2 _ _) C₂ Z₂ κ' z').eval)
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n) fun j =>
        RoutedNetQ n (AuthGMWSubIn n j) (Fin.cases (MultiHComCompNetQ n) (fun _ => NQ) j))
      (AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) ×
        RoutedNetR (AuthGMWSubOut n j) (Fin.cases MultiHComCompNetR (fun _ => NR) j))) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (composeHetFamily (authGMWHybridWord n cap)
        (authGMWTailSubs n (multiHComWordProtocol n (authGMWMultiCap n cap)) π)) A C Z κ z).eval =
      (exec (composeHetFamily (authGMWHybridWord n cap)
        (authGMWTailSubs n (multiHComProtocol n (authGMWMultiCap n cap)) π')) A C Z κ z).eval :=
  eval_exec_composeHetFamily_congr (authGMWHybridWord n cap)
    (σ := authGMWTailSubs n (multiHComWordProtocol n (authGMWMultiCap n cap)) π)
    (σ' := authGMWTailSubs n (multiHComProtocol n (authGMWMultiCap n cap)) π')
    (Fin.cases (fun D => eval_exec_multiHComWordProtocol_eq n _ _ C D κ []) fun e D =>
      eval_exec_embedPair_eq (pair0 e) (pair1 e) (pair0_ne_pair1 e) hπ _ C D κ []) A Z z

/-- When `C` is downward closed (`∀ i j, i < j → j ∈ C → i ∈ C`), no pairwise session has an honest
sender `pair0 e` and a corrupted receiver `pair1 e`, so replacing all pairwise `fHComMulWord`
sessions by `hComMulWordProtocolOfHCom2OT` costs at most
`pairCount n * hComMulOfHCom2Err (authGMWPairCap cap) κ` with no call bound. -/
theorem advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact (n : ℕ) (cap : ℕ → ℕ)
    {C : Finset (Fin n)} (hC : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfHCom2OT n cap) (authGMWWordProtocolOfHCom2 n cap)
        (dummyAdversary n _ _) (authGMWWordTailSimOfHCom2OT n cap) C Z κ z ≤
      (pairCount n : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap cap) κ := by
  refine (advantage_composeHetFamily_le_sum (authGMWHybridWord n cap)
    (authGMWSubFamilyOfHCom2OT n cap) (authGMWSubFamilyOfHCom2 n cap) _ C Z κ z).trans
    (sum_fin_succ_le_of_zero (Game.advantage_self _) fun e => ?_)
  have he : (0 : Fin 2) ∈ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C ∨
      (1 : Fin 2) ∉ pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C := by
    simp only [mem_pairCorrupt, pairEmb_zero, pairEmb_one]
    exact (em (pair1 e ∈ C)).elim (fun h1 => .inl (hC _ _ (pair0_lt_pair1 e) h1)) .inr
  refine (advantage_embedPair_dummy_eq (pair0 e) (pair1 e) (pair0_ne_pair1 e)
    (hComMulWordProtocolOfHCom2OT (authGMWPairCap cap))
    (fHComMulWord (authGMWPairCap cap)).toProtocol
    (hComMulWordSimOfHCom2OT (authGMWPairCap cap)) C _ κ z).trans_le ?_
  rw [← advantage_compSim_dummy]
  exact advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact (authGMWPairCap cap)
    (dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR) he _ κ z

private theorem advantage_tailOT_le (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (authGMWWordProtocolOfHCom2OT n cap)
        (composeHetFamily (authGMWHybridWord n cap)
          (authGMWTailSubs n (multiHComWordProtocol n (authGMWMultiCap n cap))
            (hComMulWordProtocolOfHCom2 (authGMWPairCap cap))))
        (dummyAdversary n _ _) (hetMultiHybridSim (tailOTSimFam n)) C Z κ z ≤
      (pairCount n : ℝ≥0) * hComMulOTErr κ (authGMWOfHCom2OTCalls n κ q) := by
  have hreal := eval_exec_authGMWTailSubs_congr n cap
    (fun C₂ Z₂ κ' z' => eval_exec_hComMulWordOfHCom2OT_eq_abs (authGMWPairCap cap) _ C₂ Z₂ κ' z')
    (dummyAdversary n _ _) C Z κ z
  have hmid := eval_exec_authGMWTailSubs_congr n cap
    (fun C₂ Z₂ κ' z' => eval_exec_hComMulWordOfHCom2_eq_abs (authGMWPairCap cap) _ C₂ Z₂ κ' z')
    (hetMultiHybridSim (tailOTSimFam n)) C Z κ z
  rw [advantage, authGMWWordProtocolOfHCom2OT, authGMWSubFamilyOfHCom2OT, hreal, hmid]
  refine (advantage_composeHetFamily_le_sum (authGMWHybridWord n cap) _ _
    (tailOTSimFam n) C Z κ z).trans
    (sum_fin_succ_le_of_zero (Game.advantage_self _) fun e => ?_)
  refine (advantage_embedPair_dummy_eq (pair0 e) (pair1 e) (pair0_ne_pair1 e)
    (hComMulAbsOT (authGMWPairCap cap)) (hComMulAbsHCom2 (authGMWPairCap cap))
    hComMulWordSlotSimOfOT C _ κ z).trans_le ?_
  rw [advantage, ← eval_exec_hComMulWordOfHCom2OT_eq_abs, ← eval_exec_hComMulWordOfHCom2_eq_abs]
  exact advantage_hComMulWordProtocolOfHCom2OT_slotSim_le (authGMWPairCap cap) _ _ κ _ z
    (restrictPairEnv_isQueryBounded (pair0 e) (pair1 e) (pair0_ne_pair1 e)
      (isQueryBounded_tailOTHopEnv n cap C Z κ q z hq e))

/-- Replacing all `pairCount n` pairwise `fHComMulWord` sessions of
`authGMWWordProtocolOfHCom2 n cap` by `hComMulWordProtocolOfHCom2OT` costs at most
`pairCount n * hComMulOfHCom2Err (authGMWPairCap cap) κ +
 pairCount n * hComMulOTErr κ (authGMWOfHCom2OTCalls n κ q)` against any `q`-call environment `Z`,
for every `n : ℕ` (including `n = 0`), `cap`, `C`, `κ`, and `z`. -/
theorem advantage_authGMWWordProtocolOfHCom2OT_tailSim_le (n : ℕ) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
    (κ q : ℕ) (z : List Bool) (hq : OracleComp.IsQueryBounded (Z κ z) q) :
    advantage (authGMWWordProtocolOfHCom2OT n cap) (authGMWWordProtocolOfHCom2 n cap)
        (dummyAdversary n _ _) (authGMWWordTailSimOfHCom2OT n cap) C Z κ z ≤
      (pairCount n : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap cap) κ +
        (pairCount n : ℝ≥0) * hComMulOTErr κ (authGMWOfHCom2OTCalls n κ q) := by
  let midSubs := authGMWTailSubs n (multiHComWordProtocol n (authGMWMultiCap n cap))
    (hComMulWordProtocolOfHCom2 (authGMWPairCap cap))
  rw [add_comm]
  refine (advantage_triangle _ (composeHetFamily (authGMWHybridWord n cap) midSubs) _
    _ (hetMultiHybridSim (tailOTSimFam n)) _ C Z κ z).trans
    (add_le_add (advantage_tailOT_le n cap C Z κ q z hq) ?_)
  rw [advantage, authGMWWordProtocolOfHCom2, authGMWWordTailSimOfHCom2OT,
    eval_exec_composeHetFamily_hetMultiHybridSim, eval_exec_composeHetFamily_hetMultiHybridSim]
  refine (SSP.advantage_parFinDep_le_sum _ _ _).trans
    (sum_fin_succ_le_of_zero (Game.advantage_self _) fun e => ?_)
  refine (advantage_embedPair_sim_eq (pair0 e) (pair1 e) (pair0_ne_pair1 e)
    (hComMulWordProtocolOfHCom2 (authGMWPairCap cap))
    (fHComMulWord (authGMWPairCap cap)).toProtocol
    hComMulWordSlotSimOfOT (hComMulWordSimOfHCom2OT (authGMWPairCap cap))
    C (fun _ _ => _) κ []).trans_le ?_
  exact advantage_hComMulWordProtocolOfHCom2_compSim_le (authGMWPairCap cap)
    hComMulWordSlotSimOfOT _ _ κ []

private theorem advantage_compSim_le_of_tailSim (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (htail : advantage (authGMWWordProtocolOfHCom2OT n cap) (authGMWWordProtocolOfHCom2 n cap)
      (dummyAdversary n _ _) (authGMWWordTailSimOfHCom2OT n cap) C
      (absorbAdversary C A Z) κ z ≤
        (pairCount n : ℝ≥0) * hComMulOfHCom2Err (authGMWPairCap cap) κ + ε) :
    advantage (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z ≤
        authGMWOfHCom2OTBaseErr n cap κ + ε := by
  let S₁ := authGMWWordTailSimOfHCom2OT n cap
  let S₂ := compSim (authGMWWordSimOfHCom2 n cap) S₁
  rw [advantage_compSim]
  have h1 := advantage_triangle (authGMWWordProtocolOfHCom2OT n cap)
    (authGMWWordProtocolOfHCom2 n cap) (fAuthGMWWord n cap).toProtocol
    (dummyAdversary n _ _) S₁ (authGMWWordSimOfHCom2OT n cap) C (absorbAdversary C A Z) κ z
  have h2 := advantage_triangle (authGMWWordProtocolOfHCom2 n cap)
    (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
    S₁ S₂ (authGMWWordSimOfHCom2OT n cap) C (absorbAdversary C A Z) κ z
  have hmh := advantage_authGMWWordProtocolOfHCom2_compSim_le n cap S₁ C (absorbAdversary C A Z) κ z
  have hag := (advantage_authGMWWord_compSim_le n cap S₂ C (absorbAdversary C A Z) κ z).trans
    (corruptErr_le_authGMWWordErr cap C κ)
  refine (h1.trans (add_le_add htail (h2.trans (add_le_add hmh hag)))).trans_eq ?_
  unfold authGMWOfHCom2OTBaseErr
  ring

/-- Intermediate `#1212` step (for the synchronous-barrier and implicit-broadcast protocol
described in the module docstring; not ITM UC [Canetti2020]): for an arbitrary, possibly unbounded,
adversary `A` and an environment `Z` that together make at most `q` calls, the distinguishing
advantage between `authGMWWordProtocolOfHCom2OT n cap` with `A` and `fAuthGMWWord n cap` with
`compSim (authGMWWordSimOfHCom2OT n cap) A` is at most `authGMWOfHCom2OTErr n cap κ q`. -/
theorem advantage_authGMWWordProtocolOfHCom2OT_compSim_le (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ q : ℕ) (z : List Bool)
    (hq : OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q) :
    advantage (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z ≤
      authGMWOfHCom2OTErr n cap κ q :=
  advantage_compSim_le_of_tailSim n cap A C Z κ z
    (advantage_authGMWWordProtocolOfHCom2OT_tailSim_le n cap C _ κ q z hq)

/-- Intermediate `#1212` step (same model boundary as
`advantage_authGMWWordProtocolOfHCom2OT_compSim_le`): whenever `C` is downward closed
(`∀ i j, i < j → j ∈ C → i ∈ C`), the string-OT error term vanishes and the bound
`authGMWOfHCom2OTBaseErr n cap κ` holds for every (possibly unbounded) adversary and environment. -/
theorem advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact (n : ℕ) (cap : ℕ → ℕ)
    {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R)
    {C : Finset (Fin n)} (hC : ∀ i j : Fin n, i < j → j ∈ C → i ∈ C)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
        (compSim (authGMWWordSimOfHCom2OT n cap) A) C Z κ z ≤
      authGMWOfHCom2OTBaseErr n cap κ :=
  (advantage_compSim_le_of_tailSim n cap A C Z κ z (ε := 0)
    ((advantage_authGMWWordProtocolOfHCom2OT_tailSim_le_of_exact n cap hC _ κ z).trans_eq
      (add_zero _).symm)).trans_eq (add_zero _)

/-- `authGMWOfHCom2OTErr n cap κ (q κ)` is negligible for every fixed `n : ℕ` and polynomially
bounded capacity and call schedules `cap`, `q`. -/
theorem negligible_authGMWOfHCom2OTErr (n : ℕ) {cap q : ℕ → ℕ}
    (hcapPoly : PolynomiallyBounded cap) (hq : PolynomiallyBounded q) :
    Negligible (fun κ => authGMWOfHCom2OTErr n cap κ (q κ)) := by
  have hcalls : PolynomiallyBounded (fun κ => authGMWOfHCom2OTCalls n κ (q κ)) := by
    unfold authGMWOfHCom2OTCalls ucAbsorbBound
    fun_prop
  have hmul := negligible_hComMulOfHCom2OTErr (authGMWPairCap_polynomiallyBounded hcapPoly) hcalls
  have hmh := negligible_authGMWOfHCom2_err n hcapPoly
  have hag := negligible_authGMWWordErr n hcapPoly
  refine negligible_of_le (((hmul.const_mul (pairCount n : ℝ≥0)).add hmh).add hag) fun κ => ?_
  simp only [authGMWOfHCom2OTErr, authGMWOfHCom2OTBaseErr, Pi.add_apply]
  exact le_of_eq (by ring)

/-! ### Source and target profiles -/

/-- Library construction (no cited definition): source profile of `authGMWWordProtocolOfHCom2OT`
over control port `control`. Adversaries are `SteadyAdversaryAdmissible` (`#5293`). Environments are
unrestricted beyond strict PPT when `C` is downward closed, and otherwise require a polynomial call
bound on `absorbAdversary C A Z` (`#10521`). -/
@[expose] def authGMWOfHCom2OTSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R where
  network := authGMWOfHCom2OTRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWOfHCom2OTRealNetPort n) control A
  tester A C Z := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∃ pZ, (absorbAdversary C A Z).PolyBounded pZ

/-- `authGMWOfHCom2OTSource n control` indexed by the total call count `q : ℕ` of
`absorbAdversary C A Z` when `C` is not downward closed (mirroring `hComMulOfHCom2OTCallSource`). -/
@[expose] def authGMWOfHCom2OTCallSource (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R ℕ where
  adversary := (authGMWOfHCom2OTSource n control).Eligible control
  tester κ q A C Z draw := (∀ i j : Fin n, i < j → j ∈ C → i ∈ C) ∨
    ∀ z ∈ (draw κ).eval.support, OracleComp.IsQueryBounded (absorbAdversary C A Z κ z) q

/-- `authGMWWordTarget n Q R` over control port `control`, with a trivial call index `ℕ` and no
`Computational.ExecCap` bound (`#10521`). -/
@[expose] def authGMWWordCallTarget (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n) Q R ℕ where
  adversary := (authGMWWordTarget n Q R).Eligible control
  tester _ _ _ _ _ _ := True

/-- `dummyAdversary` is eligible in `authGMWOfHCom2OTSource n` over
`authGMWOfHCom2OTRealNetPort n`. -/
theorem authGMWOfHCom2OTSource_eligible_dummy (n : ℕ) [NeZero n] :
    (authGMWOfHCom2OTSource n (authGMWOfHCom2OTRealNetPort n)).Eligible
      (authGMWOfHCom2OTRealNetPort n)
      (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWOfHCom2OTRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWOfHCom2OTRealNetPort n)⟩

/-! ### Concrete and asymptotic emulation -/

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `C` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness`
pairing every eligible adversary `A` with `compSim (authGMWWordSimOfHCom2OT n cap) A` against
`fAuthGMWWord n cap`, with error `authGMWOfHCom2OTErr n cap κ q`. No polynomial bound on `cap` is
required. -/
theorem authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : (authGMWOfHCom2OTSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWOfHCom2OTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfHCom2OT n cap) A) (fun _ q => q)
      (authGMWOfHCom2OTErr n cap) where
  eligible := ⟨isPPT_compSim_authGMWWordSimOfHCom2OT n hcap hA.2, trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q C Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hC => (advantage_authGMWWordProtocolOfHCom2OT_compSim_le_of_exact n cap A hC Z κ
        z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_authGMWWordProtocolOfHCom2OT_compSim_le n cap A C Z κ q z (hq z hz)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `C` is not downward closed,
uncapped target `#10521`; not ITM UC [Canetti2020]): call-indexed `Computational.ConcreteEmulates`
of `fAuthGMWWord n cap` by `authGMWWordProtocolOfHCom2OT n cap` over local ideal pairwise
`fHCom2Word` and `fot Bool`, with adversary-uniform error `authGMWOfHCom2OTErr n cap κ q`. -/
theorem authGMWWordOfHCom2OT_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWOfHCom2OTCallSource n control) (authGMWWordCallTarget n control)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol (fun _ q => q)
      (authGMWOfHCom2OTErr n cap) :=
  fun _ hA => ⟨_, authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n hcap control hA⟩

private theorem authGMWWordOfHCom2OTWitness (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWOfHCom2OTCompNetQ n) (AuthGMWOfHCom2OTCompNetR n) Q R}
    (hA : (authGMWOfHCom2OTSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWOfHCom2OTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWWordSimOfHCom2OT n cap) A) := by
  have w := authGMWWordOfHCom2OT_concreteWitness_of_syncBarrier n hcap control hA
  refine ⟨w.eligible, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ draw _ => ?_⟩
  obtain hC | ⟨pZ, hpZ⟩ := hZ.2
  · exact negligible_of_le (negligible_authGMWOfHCom2OTErr n hcapPoly (.const 0)) fun κ =>
      w.bound κ 0 C Z draw (.inl hC)
  · exact negligible_of_le (negligible_authGMWOfHCom2OTErr n hcapPoly (by fun_prop)) fun κ =>
      w.bound κ (pZ.eval κ) C Z draw (.inr fun z _ => hpZ κ z)

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212` (uncapped target `#10521`;
not ITM UC [Canetti2020]): against `dummyAdversary`, `authGMWWordSimOfHCom2OT n cap` itself is an
asymptotic `Computational.Witness` for `fAuthGMWWord n cap` when `cap` is polynomially bounded. -/
theorem authGMWWordOfHCom2OTDummyWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWOfHCom2OTRealNetPort n)
      (authGMWOfHCom2OTSource n (authGMWOfHCom2OTRealNetPort n))
      (authGMWWordTarget n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWOfHCom2OTRealQ n) (AuthGMWOfHCom2OTRealR n))
      (authGMWWordSimOfHCom2OT n cap) :=
  have w := authGMWWordOfHCom2OTWitness n hcap hcapPoly
    (authGMWOfHCom2OTSource_eligible_dummy n)
  ⟨⟨authGMWWordSimOfHCom2OT_isPPT n hcap, trivial⟩, fun _ _ h => ⟨h.1, trivial⟩, fun C Z hZ =>
    (w.close C Z hZ).trans (Computational.Close.of_eval_eq fun κ z => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Intermediate synchronous-barrier / implicit-broadcast step of `#1212`
(`SteadyAdversaryAdmissible` source `#5293`, call-bounded tester when `C` is not downward closed,
uncapped target `#10521`; neither unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]):
asymptotic uniform strict-PPT `Computational.EmulatesOn` of `fAuthGMWWord n cap` by
`authGMWWordProtocolOfHCom2OT n cap` over local ideal pairwise `fHCom2Word` and `fot Bool`, for
every fixed `n ≥ 1` and polynomially bounded, polynomial-time computable `cap`. -/
theorem authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfHCom2OTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordOfHCom2OTWitness n hcap hcapPoly hA⟩

/-- `authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`, with the same model
boundary, transferred to the abstract ideal functionality `fAuthGMW n cap` along
`eval_exec_fAuthGMWWord_eq`. -/
theorem authGMWWordOfHCom2OT_emulatesOn_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hcapPoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWOfHCom2OTSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocolOfHCom2OT n cap) (fAuthGMW n cap).toProtocol :=
  fun A hA =>
    let ⟨S, w⟩ := authGMWWordOfHCom2OT_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier
      n hcap hcapPoly control A hA
    ⟨S, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq (eval_exec_fAuthGMWWord_eq n cap S C Z))⟩

end Cslib.Crypto.Protocols.UC

end

end
