/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Functionality
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Hybrid
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Compose
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Simulation
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Multi-Round Reactive SFE from EUF-CMA Signatures and Bit OT

Library-original synchronous-barrier intermediate step (background context: `#1212`, `#5285`,
and `#5293`; no external source endpoint is claimed) composing the per-round XOR
coin-sharing hybrid `reactiveRandHybrid` (`ReactiveSFE.Randomized.Hybrid`) with
`reactiveSFEProtocolOfEUFCMA` (`ReactiveSFE.OfEUFCMA`) for the deterministic augmented transition
`reactiveRandDetF n cfg wRand F` on `reactiveRandDetCfg cfg wRand`.

Under `WordSignatureScheme.EUFCMA` for a caller-given `S : WordSignatureScheme`, the resulting
computable protocol `reactiveRandProtocolOfEUFCMA` achieves profile-restricted, execution-capped
`Computational.EmulatesOn` of stateful, randomized multi-round reactive polynomial-time `n`-party
SFE with abort (`fReactiveRandSFE n cfg wRand F`) over local bidirectional ideal bit OT `fot Bool`
and two separate local `fMultiSyncNet` synchronous-network instances. Compared with
`ReactiveSFE.Randomized`, implicit shared broadcast transcripts (`AuthGMWHybridState.pub` and
`MultiHComHybridWordState.pub`) are eliminated; neither `fMultiBCWord`, nor `fMultiSyncSigWord`,
nor `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord` remains.

The computable straight-line simulator `reactiveRandSimOfEUFCMA` is fixed before the transition
`F`, control port `ctl`, adversary `A`, corruption set `Cset`, environment `Z`, and auxiliary-input
sampler: it layers `reactiveRandHonestSim` over `hybridSim` of `reactiveSFESimOfEUFCMA` whenever
some party is honest, and runs `reactiveRandProtocolOfEUFCMA` locally via `fullCorruptionSim` when
`Cset = Finset.univ`.

## Model boundary

Every result lives in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model. Neither unrestricted
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
`Computational.ConcreteEmulates`, nor an OT-only or PKI-free protocol, nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Retained synchronous barriers (`#1212`).** The `_of_syncBarrier_of_eufCma` suffix on the
  witness, emulation, and existential compilation theorems records both the retained barriers
  inherited from `ReactiveSFE.OfEUFCMA` and the `S.EUFCMA` assumption (pointwise bounds and
  full-corruption exactness target the same protocol without `S.EUFCMA`). Monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (branching on `i ∈ Cset`, implicitly relaying `mpGMWPairLinIn`, and
  updating all honest parties together), `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and slot-`1`
  `Finset.Nonempty`-gated `MultiHComNetQ.abort` remain and are not derived from broadcast.
* **Exact remaining local hybrids and inline channels (`#1212`).** The only ideal subroutines are
  local (non-global, simulator-emulated): (1) two separate instances of `fMultiSyncNet`
  (opaque-packet multi-session synchronous authenticated-round channel with per-session round-`0`
  first-write-wins, rogue-key-capable PKI, `t + 1` rounds, independent honest `n`-party key tables
  across the authenticated-GMW and commitment-layer broadcast slots with no joint-state merging,
  and constant 1-bit payload caps `multiBCBitMsgCap` and `multiHComBCMsgCap` enforced at the honest
  boundary of `multiSyncSigHybrid`), and (2) local bidirectional 1-out-of-2 bit OT `fot Bool` in
  nested dynamic-SID sessions per unordered pair `(pair0 e, pair1 e)` (no OT reversal).
  Authenticated point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and
  `comAndHybridWord` are modeled inline, and no `O(n²)` communication bound is claimed.
* **Hardness assumption and concrete bounds.** `WordSignatureScheme` bundles strict-PPT key
  generation and signing, deterministic polynomial-time verification, and perfect completeness on
  arbitrary `List Bool` messages. `S.EUFCMA` is standard unrestricted-message EUF-CMA against
  uniform strict oracle-PPT forgers ([BonehShoup2023], Attack Game 13.1 and Definition 13.2,
  pp. 529–530; [GoldwasserMicaliRivest1988]). It is assumed only by the witness, emulation, and
  existential compilation theorems. Each activation of `reactiveRandHybrid` sends at most one
  external subroutine query (private uniform coins are uncharged by
  `ProbOracleComp.IsQueryBounded`), so `advantage_reactiveRandOfEUFCMA_compSim_le_eufCma` evaluates
  `authGMWOfBCBitOTErr` at
  `2 * ((reactiveSFEHybridBudget n (reactiveRandDetCfg cfg wRand) C κ + 1) * q)` with zero extra
  call overhead from coin sharing. These are pointwise bounds with no explicit finite-control
  runtime bounds attached to the two `multiSyncSigForger` forgers.
* **Per-round uniform tapes, fixed `(n, t)`, and minimal hypotheses (`#1212`, `#5285`).** Each
  completed round `r < cfg.maxRounds κ` draws a fresh exact fixed-length uniform tape
  `BitString.uniformBits (wRand κ)` (independent across rounds and inputs; non-dyadic distributions
  are not treated). Both `n` and `t` are fixed constants, not functions of `κ`. Full-corruption
  exactness holds for all `n, t : ℕ` (including `n = 0`) and arbitrary `S, cfg, wRand, C, F, A, Z`
  without `Cset.card ≤ t` or computability premises. Pointwise bounds hold for all `n, t : ℕ`,
  arbitrary circuit families `C`, unbounded `A, Z`, and `Cset.card ≤ t ∨ Cset = Finset.univ` (at
  `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every subset). Word ports, strict-PPT
  certificates, execution caps, output laws, and emulation require `[NeZero n]` and unary-to-unary
  polynomial-time `maxRounds`, `wState`, `wIn`, and `wRand` plus polynomial-time `κ ↦ (C κ).code`
  (unary `maxRounds` is inherited from `authGMWWordProtocolOfEUFCMA_isPPT` needing unary
  `reactiveSFECap`, `reactiveSFESim_isPPT`, and `fReactiveRandSFE_isPPT`; `reactiveRandHybrid`
  itself needs only unary `wRand`). No separate `wOut` premise appears except in
  `exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`, and no `hF` premise appears
  in protocol/simulator PPT, `ExecCap`, real output law, or circuit-family witness/emulation.
* **Adversaries, environments, and auxiliary input (`#5293`).**
  `reactiveRandOfEUFCMAThresholdSource` restricts adversaries to strict-PPT
  `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible and has a direct witness), environments
  to strict-PPT `HasPolyRequestCost` (over all reply sequences, not only reachable ones), and
  static corruption sets to `Cset.card ≤ t ∨ Cset = Finset.univ`. Real-side `Computational.ExecCap`
  and both closed `IsPPT encBool` output laws require only `A.IsPPT` and
  `AdversaryRequestCostBounded` (no `S.EUFCMA`, no `SteadyAdversaryAdmissible`, and no
  `Cset.card ≤ t` threshold; real-side `ExecCap` also omits `Z.IsPPT`). `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers, not non-uniform advice.
* **Computability.** `reactiveRandProtocolOfEUFCMA` and `reactiveRandSimOfEUFCMA` are computable;
  the word ports and `reactiveRandOfEUFCMAThresholdSource` are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `ReactiveRandOfEUFCMANetQ`, `ReactiveRandOfEUFCMANetR`, `reactiveRandOfEUFCMANetPort`,
  `reactiveRandOfEUFCMARealNetPort`: raw and statically routed network types and word ports.
* `reactiveRandProtocolOfEUFCMA`, `reactiveRandSimOfEUFCMA`: computable composed protocol and
  straight-line simulator over `reactiveSFEProtocolOfEUFCMA`.
* `reactiveRandOfEUFCMAThresholdSource`: execution-cut threshold source profile combining
  `SteadyAdversaryAdmissible`, `HasPolyRequestCost`, and `Cset.card ≤ t ∨ Cset = Finset.univ`
  (with interface lemma `reactiveRandOfEUFCMAThresholdSource_eligible_dummy`).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_reactiveRandOfEUFCMA_eq_of_univ`,
  `advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add`,
  `advantage_reactiveRandOfEUFCMA_compSim_le_eufCma`: exact full-corruption simulation and
  pointwise concrete two-forger EUF-CMA advantage bounds (all `n, t : ℕ`, without `S.EUFCMA`).
* `reactiveRandProtocolOfEUFCMA_isPPT`, `reactiveRandSimOfEUFCMA_isPPT`: uniform strict-PPT
  certificates (without `S.EUFCMA`).
* `reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma`,
  `reactiveRandOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma`,
  `reactiveRandOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`: explicit-simulator,
  dummy-adversary, and profile-restricted `Computational.EmulatesOn` into
  `reactiveRandExecCutTarget` under `S.EUFCMA`.
* `execCap_reactiveRandProtocolOfEUFCMA_of_cost`,
  `isPPT_real_exec_reactiveRandOfEUFCMA_of_cost`,
  `isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost`: real-side `Computational.ExecCap` and closed
  strict-PPT output laws of the untruncated executions (without `S.EUFCMA`, steadiness, or
  corruption threshold).
* `exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`: end-to-end existential
  realization compiling `reactiveRandDetF n cfg wRand F` once before quantifying over control
  ports, adversaries, corruption sets, environments, or auxiliary-input samplers.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Attack Game
  13.1 and Definition 13.2, pp. 529–530: `WordSignatureScheme.EUFCMA` definition.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC emulation
  and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  signature-based broadcast background.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin-share
  reduction for randomized functionalities.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation
  background.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA security background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Ports, protocol, simulator, and threshold source profile -/

/-- Raw network queries of `reactiveRandProtocolOfEUFCMA`. -/
abbrev ReactiveRandOfEUFCMANetQ (n : ℕ) : Type :=
  Unit ⊕ RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfEUFCMARealQ n)

/-- Raw network replies of `reactiveRandProtocolOfEUFCMA`. -/
abbrev ReactiveRandOfEUFCMANetR (n : ℕ) : Type :=
  Unit ⊕ RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)

/-- Raw network word port of `reactiveRandProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev reactiveRandOfEUFCMANetPort (n : ℕ) [NeZero n] :
    WordPort (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (reactiveSFEOfEUFCMARealNetPort n)

/-- Statically routed real-world network word port of `reactiveRandProtocolOfEUFCMA` (`n ≥ 1`). -/
noncomputable abbrev reactiveRandOfEUFCMARealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n)) :=
  WordPort.sum (reactiveSFEPartyPort n) (reactiveRandOfEUFCMANetPort n)

/-- Randomized multi-round reactive `n`-party SFE protocol composing `reactiveRandHybrid` with
`reactiveSFEProtocolOfEUFCMA` on `reactiveRandDetCfg cfg wRand`. Its only ideal subroutines are
two separate local `fMultiSyncNet` instances (per-session round-`0` rogue-key-capable PKI,
independent honest keys) and local bidirectional `fot Bool` (no `fMultiBCWord`,
`fMultiSyncSigWord`, or `fHCom2Word`); it retains the monolithic synchronous barriers
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and `MultiHComNetQ.abort`. -/
@[expose] def reactiveRandProtocolOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C)

/-- Straight-line dummy-adversary simulator for `reactiveRandProtocolOfEUFCMA` against
`fReactiveRandSFE`, fixed before `F`, `ctl`, `A`, `Cset`, `Z`, and the auxiliary-input sampler:
layers `reactiveRandHonestSim` over `hybridSim` of `reactiveSFESimOfEUFCMA` when some party is
honest, and runs `reactiveRandProtocolOfEUFCMA` locally via `fullCorruptionSim` when
`Cset = Finset.univ`. -/
@[expose] def reactiveRandSimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandOfEUFCMANetQ n))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  fullCorruptionSim (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
    (compSim (reactiveRandHonestSim n cfg wRand)
      (hybridSim (reactiveSFESimOfEUFCMA S n t (reactiveRandDetCfg cfg wRand) C)))

/-- Execution-cut threshold source profile for `reactiveRandProtocolOfEUFCMA`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost` environments over all reply
sequences, and static corruption sets with `Cset.card ≤ t ∨ Cset = Finset.univ`. -/
@[expose] noncomputable def reactiveRandOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR where
  network := reactiveRandOfEUFCMARealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveRandOfEUFCMARealNetPort n) ctl
  tester _ Cset Z :=
    HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ)

/-- `dummyAdversary` is eligible in `reactiveRandOfEUFCMAThresholdSource n t` over
`reactiveRandOfEUFCMARealNetPort n`. -/
theorem reactiveRandOfEUFCMAThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (reactiveRandOfEUFCMAThresholdSource n t (reactiveRandOfEUFCMARealNetPort n)).Eligible
      (reactiveRandOfEUFCMARealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Exact full-corruption simulation and concrete pointwise EUF-CMA bounds -/

section Concrete

/-- Exact simulation of `reactiveRandProtocolOfEUFCMA` under full corruption (`Finset.univ`) for
every `WordSignatureScheme` (without `S.EUFCMA`), every `n, t : ℕ` (including `n = 0`), and
arbitrary `cfg, wRand, C, F, A, Z`, because `reactiveRandSimOfEUFCMA` runs the real protocol
locally via `fullCorruptionSim`. -/
theorem eval_exec_reactiveRandOfEUFCMA_eq_of_univ (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Finset.univ Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Finset.univ Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_compSim, reactiveRandSimOfEUFCMA, eval_exec_fullCorruptionSim_univ]

private theorem advantage_reactiveRandOfEUFCMA_le_of_ne_univ (S : WordSignatureScheme)
    {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) {ε : ℝ≥0}
    (h : Cset ≠ Finset.univ →
      let detCfg := reactiveRandDetCfg cfg wRand
      let E := absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)
      advantage (reactiveSFEProtocolOfEUFCMA S n t detCfg C)
        (fReactiveSFE n detCfg (reactiveRandDetF n cfg wRand F)).toProtocol
        (dummyAdversary n _ _) (compSim (reactiveSFESimOfEUFCMA S n t detCfg C)
          (dummyAdversary n _ _)) Cset E κ z ≤ ε) :
    advantage (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z ≤ ε := by
  by_cases huniv : Cset = Finset.univ
  · subst huniv
    rw [advantage, eval_exec_reactiveRandOfEUFCMA_eq_of_univ, Game.advantage_self]
    exact zero_le
  · refine (le_of_eq ?_).trans (h huniv)
    rw [advantage_compSim_dummy, advantage_compSim, reactiveRandProtocolOfEUFCMA,
      reactiveRandSimOfEUFCMA, ← advantage_compose, advantage, advantage,
      exec_fullCorruptionSim_of_ne _ _ _ huniv, exec_compSim,
      ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F huniv,
      ← exec_eq_exec_dummy (reactiveRandProtocol n cfg wRand F)]
    rfl

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
  {F : ℕ × List Bool → List Bool} (κ : ℕ)
  (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
    (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
  {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
  {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR)
  (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool)
include hCeval hCset

/-- Synchronous-barrier intermediate step (pointwise, no `S.EUFCMA` or query bound; retains
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over local `fot Bool`
and two local `fMultiSyncNet` instances; not ITM UC [Canetti2020]): for every `n, t : ℕ` (including
`n = 0`), arbitrary `C`, unbounded `A, Z`, and `Cset.card ≤ t ∨ Cset = Finset.univ`, splits the
advantage against `fReactiveRandSFE` into `authGMWEufCmaErr` (two explicit `multiSyncSigForger`
success probabilities, each scaled by `n - Cset.card`) plus the remaining
`authGMWWordProtocolOfBCBitOT` gap against `fAuthGMWWord` on the absorbed environment. -/
theorem advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    let B := hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)
    let Z' := absorbHybrid Cset (reactiveSFEHybrid n detCfg C)
      (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z))
    advantage (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t cap Cset Z' κ z +
        advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
          B (compSim (authGMWWordSimOfBCBitOT n cap) B) Cset Z' κ z :=
  advantage_reactiveRandOfEUFCMA_le_of_ne_univ S t cfg wRand C F A Cset Z κ z fun _ => by
    have h := advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add S t
      (reactiveRandDetCfg cfg wRand) C κ hCeval hCset (dummyAdversary n _ _)
      (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) z
    simpa only [absorbAdversary_dummy] using h

/-- Synchronous-barrier intermediate step (same model boundary as
`advantage_reactiveRandOfEUFCMA_compSim_le_eufCma_add`; no `S.EUFCMA`, not ITM UC [Canetti2020]):
concrete pointwise bound when `absorbAdversary Cset A Z κ z` makes at most `q` external calls
(`ProbOracleComp.IsQueryBounded`, private coins uncharged). Because `reactiveRandHybrid` sends at
most one external query per activation, absorbing it preserves `q` verbatim, evaluating
`authGMWOfBCBitOTErr` at `2 * ((reactiveSFEHybridBudget n (reactiveRandDetCfg cfg wRand) C κ + 1) *
q)`. -/
theorem advantage_reactiveRandOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    let detCfg := reactiveRandDetCfg cfg wRand
    let cap := reactiveSFECap n detCfg C
    advantage (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t cap Cset
          (absorbHybrid Cset (reactiveSFEHybrid n detCfg C)
            (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z))) κ z +
        authGMWOfBCBitOTErr n cap κ (2 * ((reactiveSFEHybridBudget n detCfg C κ + 1) * q)) :=
  advantage_reactiveRandOfEUFCMA_le_of_ne_univ S t cfg wRand C F A Cset Z κ z fun _ => by
    let P := hybridWrap
      (NQ := RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (NR := RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n))
      (reactiveRandHybrid n wRand κ Cset)
    have hstep (i : Fin n) (x : ReactiveSFEInput) (s : P.State) :
        ProbOracleComp.IsQueryBounded ((P.handle (.inl (i, x))).run s) 1 := by
      refine (hybridWrap_handle_inl _ (i, x) s).symm ▸ (?_ : ProbOracleComp.IsQueryBounded
        (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, x))).run s) 1).interpret
        (fun | .inl _ => .query _ | .inr _ => ProbOracleComp.IsQueryBounded.query _)
      change ProbOracleComp.IsQueryBounded
        (((reactiveRandHybrid n wRand κ Cset).handle (.inl (i, x))).run PUnit.unit) 1
      cases x with
      | input r v =>
        dsimp only [reactiveRandHybrid]
        rw [StateT.run_lift]
        exact ((ProbOracleComp.IsQueryBounded.sample _).bind fun t =>
          ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
            (i, ReactiveSFEInput.input r (v ++ t))).bind fun _ => .pure _ 0
      | query r =>
        dsimp only [reactiveRandHybrid]
        rw [StateT.run_lift]
        exact (ProbOracleComp.IsQueryBounded.query (spec := partySpec n _ _)
          (i, ReactiveSFEInput.query r)).bind fun _ => .pure _ 0
    have hM : (routeCorrupt Cset P).IsExtQueryBounded 1 := by
      rintro (⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | sq) s
      · refine (routeCorrupt_handle_inl Cset P i x s).symm ▸ ?_
        split_ifs
        · exact .pure _ _
        · exact hstep i x s
      · refine (routeCorrupt_handle_inr_inl Cset P i x s).symm ▸ ?_
        split_ifs
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hstep i x s)
        · exact .pure _ _
      · exact (routeCorrupt_handle_inr_inr Cset P (.inl ()) s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((hybridWrap_handle_inr_inl _ () s).symm ▸
              (OracleComp.isCostBounded_map_iff _ _ _).mpr (.pure _ _))
      · exact (routeCorrupt_handle_inr_inr Cset P (.inr sq) s).symm ▸
          (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((hybridWrap_handle_inr_inr _ sq s).symm ▸
              (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    have hq' : ProbOracleComp.IsQueryBounded
        (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z) κ z) q := by
      change ProbOracleComp.IsQueryBounded
        ((routeCorrupt Cset P).link (absorbAdversary Cset A Z κ z)) q
      simpa only [Nat.one_mul] using Machine.isExtQueryBounded_link hM hq
    have h := advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma S t
      (reactiveRandDetCfg cfg wRand) C κ hCeval hCset (dummyAdversary n _ _)
      (absorbHybrid Cset (reactiveRandHybrid n wRand) (absorbAdversary Cset A Z)) z
      (by rwa [absorbAdversary_dummy])
    simpa only [absorbAdversary_dummy] using h

end Concrete

/-! ### Uniform strict-PPT certificates, `Profile.execCut` emulation, and closed executions -/

private theorem absorb_reactiveRandHybrid {n : ℕ} [NeZero n] {wRand : ℕ → ℕ}
    (hwR : ComputableInPolyTime wRand encUnary encUnary) {Cset : Finset (Fin n)} {Z}
    (hZ : Environment.IsPPT Z (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n))
    (hcost : HasPolyRequestCost (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n) Z) :
    (absorbHybrid Cset (reactiveRandHybrid n wRand) Z).IsPPT (reactiveSFEPartyPort n)
        (reactiveSFEOfEUFCMARealNetPort n) ∧
      HasPolyRequestCost (reactiveSFEPartyPort n) (reactiveSFEOfEUFCMARealNetPort n)
        (absorbHybrid Cset (reactiveRandHybrid n wRand) Z) := by
  open OracleComp in
  let party := WordPort.computable_partyIndex (n := n) reactiveSFEInputPort
  let nq := reactiveSFEOfEUFCMARealNetPort n
  have hρ := reactiveRandHybrid_isPPT n hwR
  obtain ⟨cap, hcap, hreach⟩ :=
    ((hρ.hybridWrap (nq := nq)).routeCorrupt party).replyCapOn_of_cost Cset Z hcost
  refine ⟨hZ.absorbHybrid_of_reachable party hρ Cset cap hcap hreach,
    hasPolyRequestCost_link_routeCorrupt Cset
      (M := fun κ => hybridWrap (reactiveRandHybrid n wRand κ Cset))
      (budget := fun p w => w.length + wRand p.secParam + 1) ?_ (fun κ q s => ?_) hcost⟩
  · have := hwR.comp (encPPTParam_secParam_polyTime n (.fst (encPPTParam n) encBits))
    exact ComputableInPolyTime.polyBounded (by realize_ppt)
  · cases s
    rcases q with pq | ⟨⟩ | sq
    · exact (hybridWrap_handle_inl _ _ _).symm ▸
        isCostBounded_liftParty nq
          (reactiveRandHybrid_isCostBounded n wRand κ Cset (.inl pq) PUnit.unit)
    · exact (hybridWrap_handle_inr_inl _ () _).symm ▸ (isCostBounded_map_iff _ _ _).mpr (.pure _ _)
    · refine (hybridWrap_handle_inr_inr _ sq _).symm ▸
        (isCostBounded_map_iff _ _ _).mpr ((IsCostBounded.query _).mono ?_)
      change (nq.query sq).length + 1 ≤ (true :: nq.query sq).length + wRand κ + 1
      rw [List.length_cons]
      omega

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandOfEUFCMANetQ n) (ReactiveRandOfEUFCMANetR n) AdvQ AdvR}
include hR hwS hwI hwR hC

/-- `reactiveRandProtocolOfEUFCMA S n t cfg wRand C` is uniform strict PPT for every
`WordSignatureScheme` `S` (without `S.EUFCMA`) and fixed `n ≥ 1` and `t`. -/
theorem reactiveRandProtocolOfEUFCMA_isPPT :
    (reactiveRandProtocolOfEUFCMA S n t cfg wRand C).IsPPT
      (reactiveSFEPartyPort n) (reactiveRandOfEUFCMANetPort n) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (reactiveSFEProtocolOfEUFCMA_isPPT S n t (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
      (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfEUFCMA S n t cfg wRand C` is uniform strict PPT for every
`WordSignatureScheme` `S` (without `S.EUFCMA` or a corruption-threshold premise) and fixed `n ≥ 1`
and `t`. -/
theorem reactiveRandSimOfEUFCMA_isPPT :
    (reactiveRandSimOfEUFCMA S n t cfg wRand C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveRandOfEUFCMARealNetPort n) :=
  Adversary.IsPPT.fullCorruptionSim
    (Machine.IsPPTFamily.comp_of_replyBounded_subsingleton
      ((reactiveSFESimOfEUFCMA_isPPT S n t (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
        (hwI.unary_add' hwR) hC).hybridSim (reactiveSFEPartyPort n)
          (WordPort.ofDecoder Decoder.unit Decoder.unit))
      (reactiveRandHonestSim_isPPT n hwI hwR)
      (reactiveRandHonestSim_isReplyBounded n cfg wRand)
      fun _ _ => inferInstanceAs (Subsingleton PUnit))
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC)

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over local bidirectional `fot Bool` and two separate
local `fMultiSyncNet` instances; fixed `n ≥ 1` and `t`, `Cset.card ≤ t ∨ Cset = Finset.univ`,
`SteadyAdversaryAdmissible` adversaries `#5293`, `HasPolyRequestCost` environments; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): explicit
`Computational.Witness` pairing every eligible `A` with
`compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A` into `reactiveRandExecCutTarget`. -/
theorem reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} {t : ℕ}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (ctl : WordPort AdvQ AdvR) (eufCma : S.EUFCMA)
    (hA : (reactiveRandOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveRandOfEUFCMAThresholdSource n t ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) := by
  rcases hA with ⟨hAppt, hAsteady⟩
  have hS := hAsteady.isPPT_compSim (reactiveRandSimOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC)
  refine ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZppt, hZcost, _⟩ => ⟨hZppt, execCap_fReactiveRandSFE_of_cost n
      cfg wRand F (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
        hC).polynomiallyBounded hS Cset hZcost⟩,
    fun Cset Z ⟨hZppt, hZcost, hCset⟩ => ?_⟩
  by_cases huniv : Cset = Finset.univ
  · exact huniv ▸ Computational.Close.of_eval_eq
      (eval_exec_reactiveRandOfEUFCMA_eq_of_univ S n t cfg wRand C F A Z)
  · obtain ⟨hE, hEcost⟩ := absorb_reactiveRandHybrid hwR (Cset := Cset)
      (hZppt.absorbAdversary_of_reachable hAppt Cset
        ((hAppt.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hZcost))
      (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
        (reactiveRandOfEUFCMARealNetPort n) ctl hAsteady.requestCostBounded Cset Z hZcost)
    refine (Computational.Close.of_eval_eq fun κ z => (congrArg ProbComp.eval
      (exec_eq_exec_dummy _ _ _ _ _ _)).trans (congrArg ProbComp.eval
        (exec_compose_dummy _ _ Cset _ κ z))).trans
      (((reactiveSFEOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma n t
        (cfg := reactiveRandDetCfg cfg wRand) (F := reactiveRandDetF n cfg wRand F) C hR hwS
        (hwI.unary_add' hwR) hC hCeval eufCma).close Cset _ ⟨hE, hEcost, hCset⟩).trans
        (Computational.Close.of_eval_eq fun κ z => (by
          rw [exec_compSim, reactiveRandSimOfEUFCMA, exec_fullCorruptionSim_of_ne _ _ _ huniv,
            exec_compSim, ← eval_exec_reactiveRandHonestSim_eq n cfg wRand F huniv,
            reactiveRandProtocol, ← exec_eq_exec_dummy, eval_exec_compose_hybridSim] : _ = _).symm))

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (same model boundary as
`reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma`, with no
`SteadyAdversaryAdmissible` premise; not ITM UC [Canetti2020]): direct `Computational.Witness`
pairing `dummyAdversary` with `reactiveRandSimOfEUFCMA S n t cfg wRand C` into
`reactiveRandExecCutTarget`. -/
theorem reactiveRandOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (eufCma : S.EUFCMA) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n)
      (reactiveRandOfEUFCMAThresholdSource n t (reactiveRandOfEUFCMARealNetPort n))
      (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfEUFCMARealNetPort n))
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSimOfEUFCMA S n t cfg wRand C) :=
  have hS := reactiveRandSimOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC
  have w := reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma n C hR hwS hwI
    hwR hC hCeval (reactiveRandOfEUFCMARealNetPort n) eufCma
    (reactiveRandOfEUFCMAThresholdSource_eligible_dummy n t)
  ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZppt, hZcost, _⟩ => ⟨hZppt, execCap_fReactiveRandSFE_of_cost n cfg
      wRand F (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
        hC).polynomiallyBounded hS Cset hZcost⟩,
    fun Cset Z hZ => (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (same model boundary as
`reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma`; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform
strict-PPT `Computational.EmulatesOn` of `fReactiveRandSFE n cfg wRand F` by
`reactiveRandProtocolOfEUFCMA S n t cfg wRand C` into `reactiveRandExecCutTarget`. -/
theorem reactiveRandOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (ctl : WordPort AdvQ AdvR) (eufCma : S.EUFCMA) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfEUFCMAThresholdSource n t ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
      (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA => ⟨_, reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma n C hR
    hwS hwI hwR hC hCeval ctl eufCma hA⟩

variable (hA : A.IsPPT (reactiveRandOfEUFCMARealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (reactiveRandOfEUFCMARealNetPort n) ctl A)
  (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `Computational.ExecCap` of `reactiveRandProtocolOfEUFCMA` for every signature scheme
`S` and static corruption set `Cset`, requiring only `A.IsPPT` and `AdversaryRequestCostBounded` on
the adversary (without `S.EUFCMA`, `SteadyAdversaryAdmissible`, `Cset.card ≤ t`, or `Z.IsPPT`),
given `[NeZero n]`, the parameter/circuit computability premises, and `HasPolyRequestCost` on
`Z`. -/
theorem execCap_reactiveRandProtocolOfEUFCMA_of_cost
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n) (reactiveRandOfEUFCMANetPort n) ctl
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z :=
  Computational.execCap_of_cost _ _ _ (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC) hA hcostA Cset Z hcostZ

/-- Uniform closed strict-PPT output law of the untruncated real execution of
`reactiveRandProtocolOfEUFCMA`, requiring only `A.IsPPT` and `AdversaryRequestCostBounded` on the
adversary (without `S.EUFCMA`, `SteadyAdversaryAdmissible`, or `Cset.card ≤ t`), given `[NeZero n]`,
the parameter/circuit computability premises, `Z.IsPPT`, and `HasPolyRequestCost` on `Z`. -/
theorem isPPT_real_exec_reactiveRandOfEUFCMA_of_cost
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z =>
      exec (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveRandProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC) hA hcostA Cset hZ hcostZ

/-- Uniform closed strict-PPT output law of the untruncated ideal execution of
`fReactiveRandSFE n cfg wRand F` with `compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A`,
requiring only `A.IsPPT` and `AdversaryRequestCostBounded` on the adversary (without `S.EUFCMA`,
`SteadyAdversaryAdmissible`, `Cset.card ≤ t`, `hCeval`, or a separate `wOut` premise), given
`[NeZero n]`, the parameter/circuit/transition computability premises, `Z.IsPPT`, and
`HasPolyRequestCost` on `Z`. -/
theorem isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
      (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z) := by
  have hwO := computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS hC
  have hS := reactiveRandSimOfEUFCMA_isPPT S n t C hR hwS hwI hwR hC
  obtain ⟨hcapS, hcapF⟩ := execCap_fReactiveRandSFE_of_cost n cfg wRand F hwO.polynomiallyBounded hS
    Cset (hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
      (reactiveRandOfEUFCMARealNetPort n) ctl hcostA Cset Z hcostZ)
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    (fReactiveRandSFE_isPPT n hR hwS (ComputableInPolyTime.unary_to_binary.comp hwI) hwR hwO
      hF).toProtocol
    hS (hZ.absorbAdversary_of_reachable hA Cset
      ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ))
    Cset hcapS hcapF).congr fun κ z => by
      rw [← exec_compSim]

end Uniform

/-! ### Existential compilation for randomized polynomial-time reactive transitions -/

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (background context: `#1212`, `#5285`,
`#5293`; retaining `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
`MultiHComNetQ.abort` over local bidirectional `fot Bool` and two separate local `fMultiSyncNet`
instances with per-session round-`0` rogue-key-capable PKI and independent honest keys; exact
per-round fixed-length uniform tapes `BitString.uniformBits (wRand κ)`, fixed `n ≥ 1` and `t`,
single session, static corruption with `Cset.card ≤ t ∨ Cset = Finset.univ`, corruption-gated
abort, `SteadyAdversaryAdmissible` adversaries, `HasPolyRequestCost` environments; neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]).

For every randomized polynomial-time reactive transition `F` and unary-to-unary polynomial-time
`maxRounds`, `wState`, `wIn`, `wRand`, and `wOut`, compiles `reactiveRandDetF n cfg wRand F` once
to a uniform transition-circuit family `C` (quantified before `ctl`, `A`, `Cset`, `Z`, and the
auxiliary-input sampler) such that `reactiveRandProtocolOfEUFCMA S n t cfg wRand C` is uniform
strict PPT, admits the direct dummy-adversary witness `reactiveRandSimOfEUFCMA S n t cfg wRand C`,
achieves profile-restricted `Computational.EmulatesOn` (with the explicit witness
`compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A` for every eligible `A`) into
`reactiveRandExecCutTarget` over every control port, and satisfies uniform closed strict-PPT real
and ideal output laws on every admitted test. -/
theorem exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (eufCma : S.EUFCMA) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveRandProtocolOfEUFCMA S n t cfg wRand C).IsPPT
        (reactiveSFEPartyPort n) (reactiveRandOfEUFCMANetPort n) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveRandOfEUFCMARealNetPort n)
        (reactiveRandOfEUFCMAThresholdSource n t (reactiveRandOfEUFCMARealNetPort n))
        (reactiveRandExecCutTarget n cfg wRand F (reactiveRandOfEUFCMARealNetPort n))
        (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol
        (dummyAdversary n _ _) (reactiveRandSimOfEUFCMA S n t cfg wRand C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveRandOfEUFCMAThresholdSource n t ctl)
          (reactiveRandExecCutTarget n cfg wRand F ctl)
          (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
          (fReactiveRandSFE n cfg wRand F).toProtocol ∧
        ∀ A, (reactiveRandOfEUFCMAThresholdSource n t ctl).Eligible ctl A →
          Computational.Witness (reactiveSFEPartyPort n) ctl
            (reactiveRandOfEUFCMAThresholdSource n t ctl)
            (reactiveRandExecCutTarget n cfg wRand F ctl)
            (reactiveRandProtocolOfEUFCMA S n t cfg wRand C)
            (fReactiveRandSFE n cfg wRand F).toProtocol
            A (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) ∧
          ∀ Cset Z, (reactiveRandOfEUFCMAThresholdSource n t ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (reactiveRandProtocolOfEUFCMA S n t cfg wRand C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
              (compSim (reactiveRandSimOfEUFCMA S n t cfg wRand C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ :=
    exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
      hwS (hwI.unary_add' hwR) hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  exact ⟨C, hcode, hCeval, reactiveRandProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hwR hcode,
    reactiveRandOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma n t C hR hwS hwI hwR hcode
      hCeval eufCma,
    fun ctl =>
      ⟨reactiveRandOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma n t C hR hwS hwI hwR hcode
          hCeval ctl eufCma,
        fun _ ⟨hAppt, hAst⟩ =>
          ⟨reactiveRandOfEUFCMA_execCut_admissible_witness_of_syncBarrier_of_eufCma n C hR hwS hwI
              hwR hcode hCeval ctl eufCma ⟨hAppt, hAst⟩,
            fun Cset _ ⟨hZppt, hZcost, _⟩ =>
              ⟨isPPT_real_exec_reactiveRandOfEUFCMA_of_cost S n t C hR hwS hwI hwR hcode hAppt
                  hAst.requestCostBounded Cset hZppt hZcost,
                isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost S n t C hR hwS hwI hwR hcode hAppt
                  hAst.requestCostBounded Cset hF hZppt hZcost⟩⟩⟩⟩

/-! ### Checked boundary, non-vacuity, and echo-doubling separation witnesses -/

/-- Closed non-vacuity and threshold-boundary witness at `n = 3`: `dummyAdversary` is eligible,
`t = 1` admits an auxiliary-input-reading environment precisely outside the three two-party sets,
and `t = 2` admits every subset; also instantiates conditional `EmulatesOn` for a growing stateful
randomized transition (`maxRounds κ = wRand κ = κ + 1`). -/
private example :
    let ctl := reactiveRandOfEUFCMARealNetPort 3
    let src1 := reactiveRandOfEUFCMAThresholdSource 3 1 ctl
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ z =>
      (fun r => r.isSome != z.isEmpty) <$> queryParty 0 (.query 0)
    let cfg : ReactiveSFEParams := ⟨fun κ => κ + 1, fun _ => 1, id, id⟩
    src1.Eligible ctl (dummyAdversary 3 _ _) ∧
      (∀ D, src1.Tests (reactiveSFEPartyPort 3) ctl (dummyAdversary 3 _ _) D Z ↔
        D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2}) ∧
      (∀ D, (reactiveRandOfEUFCMAThresholdSource 3 2 ctl).Tests
        (reactiveSFEPartyPort 3) ctl (dummyAdversary 3 _ _) D Z) ∧
      ∀ (S : WordSignatureScheme), S.EUFCMA →
        ∃ C, Computational.EmulatesOn (reactiveSFEPartyPort 3) ctl src1
          (reactiveRandExecCutTarget 3 cfg (fun κ => κ + 1) (fun p => p.2.reverse) ctl)
          (reactiveRandProtocolOfEUFCMA S 3 1 cfg (fun κ => κ + 1) C)
          (fReactiveRandSFE 3 cfg (fun κ => κ + 1) (fun p => p.2.reverse)).toProtocol := by
  intro ctl src1 Z cfg
  have hc : HasPolyRequestCost (reactiveSFEPartyPort 3) ctl Z := ⟨fun _ =>
      ((reactiveSFEPartyPort 3).query (0, .query 0)).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩
  have hdec := (reactiveSFEPartyPort 3).replyDecoder.computableInPolyTime
  have hp : Z.IsPPT (reactiveSFEPartyPort 3) ctl := ((IsOraclePPTOn.query_take
      (Operation := Unit ⊕ Unit) (.inl ()) (.const ((reactiveSFEPartyPort 3).query (0, .query 0)))
      (by fun_prop : ComputableInPolyTime EnvParam.replyBound encEnvParam encUnary)).map_with
    (f := fun e u => ((reactiveSFEPartyPort 3).replyDecoder.decode u).isSome != e.aux.isEmpty)
    (by realize_ppt)).of_eq fun _ => rfl
  have ht1 : ∀ D : Finset (Fin 3),
      (D.card ≤ 1 ∨ D = Finset.univ) ↔ D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2} := by decide
  refine ⟨reactiveRandOfEUFCMAThresholdSource_eligible_dummy 3 1,
    fun D => (and_iff_right hp).trans ((and_iff_right hc).trans (ht1 D)),
    fun D => ⟨hp, hc, DolevStrong.card_le_pred_or_eq_univ D⟩, fun _ euf =>
      let ⟨C, _, _, _, _, h⟩ := exists_reactiveRandSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
        3 1 (cfg := cfg) (by realize_ppt [cfg]) (.const 1) .id' (by realize_ppt) .id'
        (by realize_ppt) euf
      ⟨C, (h ctl).1⟩⟩

/-- Closed boundary witness: assumption-free `ExecCap` and closed output laws above threshold at
`(n, t) = (3, 1)` with `wRand = 1` on a trivial insecure `WordSignatureScheme` (no `EUFCMA`), exact
advantage `0` at `Finset.univ`, and the `n ≤ 1` dichotomy (`Cset = ∅ ∨ Cset = Finset.univ`). -/
private example :
    let S₀ : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := .const true, verify_sign := fun _ _ _ _ _ _ _ => rfl }
    let cfg : ReactiveSFEParams := ⟨fun _ => 2, fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let ctl := reactiveRandOfEUFCMARealNetPort 3
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ => pure true
    (∃ C, let π := reactiveRandProtocolOfEUFCMA S₀ 3 1 cfg (fun _ => 1) C
      let D := compSim (reactiveRandSimOfEUFCMA S₀ 3 1 cfg (fun _ => 1) C) (dummyAdversary 3 _ _)
      let idF := (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol
      Computational.ExecCap (reactiveSFEPartyPort 3) (reactiveRandOfEUFCMANetPort 3) ctl
        π (dummyAdversary 3 _ _) {0, 1} Z ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) {0, 1} Z κ z) ∧
      IsPPT encBool (fun κ z => exec idF D {0, 1} Z κ z) ∧
      ∀ Z' κ z, advantage π idF (dummyAdversary 3 _ _) D Finset.univ Z' κ z = 0) ∧
    ∀ {n : ℕ} (_ : n ≤ 1) (Cset : Finset (Fin n)), Cset = ∅ ∨ Cset = Finset.univ := by
  intro S₀ cfg F ctl Z
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have hF : ComputableInPolyTime F (encProd encUnary encBits) encBits := by realize_ppt [F]
  obtain ⟨C, hC, _⟩ := exists_reactiveSFECircuitFamily 3 (cfg := reactiveRandDetCfg cfg _)
    h1 (h1.unary_add' h1) h1 (computable_reactiveRandDetF 3 (cfg := cfg) h1 h1 h1 hF)
  have ⟨hA, hst⟩ := reactiveRandOfEUFCMAThresholdSource_eligible_dummy 3 1
  have hcZ : HasPolyRequestCost (reactiveSFEPartyPort 3) ctl Z := ⟨fun _ => 0, .const 0,
    fun _ _ => .pure _ 0⟩
  have hZ : Z.IsPPT (reactiveSFEPartyPort 3) ctl := (ComputableInPolyTime.const true).isOraclePPTOn
  exact ⟨⟨C, execCap_reactiveRandProtocolOfEUFCMA_of_cost S₀ 3 1 C (.const 2) h1 h1 h1 hC hA
        hst.requestCostBounded _ hcZ, isPPT_real_exec_reactiveRandOfEUFCMA_of_cost S₀ 3 1 C
        (.const 2) h1 h1 h1 hC hA hst.requestCostBounded _ hZ hcZ,
      isPPT_ideal_exec_reactiveRandOfEUFCMA_of_cost S₀ 3 1 C (.const 2) h1 h1 h1 hC hA
        hst.requestCostBounded _ hF hZ hcZ, fun _ _ _ => (congrArg (Game.advantage · _)
          (eval_exec_reactiveRandOfEUFCMA_eq_of_univ S₀ 3 1 cfg _ C F _ _ _ _)).trans
          (Game.advantage_self _)⟩, corruptSet_empty_or_univ_of_le_one⟩

/-- Closed echo-doubling separation (reusing `dynEchoBitsPort`, `dynDoublingAdv`,
`dynFeedbackEnv`, and `not_adversaryCap_dynFeedbackEnv`): `Computational.Profile.all` admits
`(A, Z)` and `reactiveRandOfEUFCMAThresholdSource 3 1` admits `A`, yet both the source and
`reactiveRandExecCutTarget` (under `compSim (reactiveRandSimOfEUFCMA …) A`) reject `Z` for every
`Cset`, and `{0, 1}` is rejected for every environment. -/
private example :
    let net := reactiveRandOfEUFCMARealNetPort 3
    let src := reactiveRandOfEUFCMAThresholdSource 3 1 dynEchoBitsPort
    let A := dynDoublingAdv 3
      (RoutedNetQ 3 ReactiveSFEInput (ReactiveRandOfEUFCMANetQ 3))
      (RoutedNetR (SFEOutput (List Bool)) (ReactiveRandOfEUFCMANetR 3))
    let Z := dynFeedbackEnv 3 ReactiveSFEInput (SFEOutput (List Bool))
    (Computational.Profile.all net).Eligible dynEchoBitsPort A ∧
      src.Eligible dynEchoBitsPort A ∧
      (∀ D, (Computational.Profile.all net).Tests (reactiveSFEPartyPort 3) dynEchoBitsPort A D Z) ∧
      (∀ D, ¬ src.Tests (reactiveSFEPartyPort 3) dynEchoBitsPort A D Z) ∧
      (∀ (S : WordSignatureScheme) (cfg : ReactiveSFEParams) (wR : ℕ → ℕ)
        (C : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg cfg wR))
        (F : ℕ × List Bool → List Bool) D,
        ¬ (reactiveRandExecCutTarget 3 cfg wR F dynEchoBitsPort).Tests (reactiveSFEPartyPort 3)
          dynEchoBitsPort (compSim (reactiveRandSimOfEUFCMA S 3 1 cfg wR C) A) D Z) ∧
      ∀ Z', ¬ src.tester A {0, 1} Z' := by
  have hA := dynDoublingAdv_isPPT 3 (reactiveRandOfEUFCMARealNetPort 3)
  have hst := dynDoublingAdv_steady 3 (reactiveRandOfEUFCMARealNetPort 3)
  refine ⟨⟨hA, trivial⟩, ⟨hA, hst⟩, fun _ => ⟨dynFeedbackEnv_isPPT _, trivial⟩,
    fun D ⟨_, hcost, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) _ D
      (fun _ _ _ => ⟨_, rfl⟩)
      ((hA.liftAdversary (party := reactiveSFEPartyPort 3)).replyCapOn_of_cost D _ hcost),
    fun S cfg wR C F D ⟨_, hcap, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) _
      (T := compSim (reactiveRandSimOfEUFCMA S 3 1 cfg wR C) (dynDoublingAdv 3 _ _)) D
      (fun _ _ ⟨_, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hcap,
    fun _ ⟨_, hC⟩ => absurd hC (by decide)⟩

end Cslib.Crypto.Protocols.UC

end
