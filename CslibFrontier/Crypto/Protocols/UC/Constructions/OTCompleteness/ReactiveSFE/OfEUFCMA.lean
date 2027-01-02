/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Simulation
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionExecCut
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Multi-Round Reactive `n`-Party SFE from EUF-CMA Signatures and Bit OT (Synchronous-Barrier Step)

Synchronous-barrier intermediate step (library-original composition; background context: `#1212`,
`#5285`, `#5293`, and `#10521`; no external source endpoint is claimed) composing the multi-round
reactive `fAuthGMWWord`-hybrid protocol `reactiveSFEHybrid` with `authGMWWordProtocolOfEUFCMA` at
total wire capacity `reactiveSFECap n cfg C`. Under `WordSignatureScheme.EUFCMA` for a caller-given
`S : WordSignatureScheme`, the resulting computable protocol `reactiveSFEProtocolOfEUFCMA` achieves
profile-restricted, execution-capped `Computational.EmulatesOn` of `fReactiveSFE n cfg F` (and of
`fReactiveSFECircuitFamily n cfg C` via `reactiveSFECircuitFamily_eval_eq`) for fixed `n ≥ 1` and
`t : ℕ`, `SteadyAdversaryAdmissible` adversaries, `HasPolyRequestCost` environments, and static
corruption sets satisfying `Cset.card ≤ t ∨ Cset = Finset.univ`, over local bidirectional ideal bit
OT `fot Bool` and two separate local `fMultiSyncNet` synchronous-network instances, while retaining
the three monolithic synchronous barriers listed below.

Compared with `ReactiveSFE.OfBitOT`, both implicit shared broadcast transcripts and explicit ideal
broadcast `fMultiBCWord` are eliminated by replacing both broadcast slots of
`authGMWWordProtocolOfBCBitOT` with separate instances of signature-based Dolev–Strong broadcast
`DolevStrong.multiDSWordProtocolOfEUFCMA` [DolevStrong1983]. Neither `fMultiBCWord`, nor
`fMultiSyncSigWord`, nor any ideal commitment or multiplication functionality (`fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, `fMulOTWord`) remains.

## Model boundary

Every result lives in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model. Neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor `Computational.ConcreteEmulates`, nor equivalence with
interactive Turing machine UC [Canetti2020] is claimed.

* **Retained synchronous barriers (`#1212`).** The `_of_syncBarrier_of_eufCma` suffix on the
  witness, emulation, and existential compilation theorems records both the retained barriers and
  the `S.EUFCMA` assumption (pointwise bounds target the same protocol with explicit hypotheses and
  no `S.EUFCMA`). Inherited from `authGMWHybridWordOfBC` and `multiHComHybridWordOfBC`, monolithic
  `AuthGMWNetQ.finalizeWire` (branching on `i ∈ Cset`, implicitly relaying `mpGMWPairLinIn`, and
  updating all honest parties together), `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and slot-`1`
  `Finset.Nonempty`-gated `MultiHComNetQ.abort` remain and are not derived from broadcast.
* **Exact remaining local hybrids and inline channels (`#1212`).** All ideal subroutines are local
  (non-global, simulator-emulated): (1) two separate instances of `fMultiSyncNet` (opaque-packet
  multi-session synchronous authenticated-round channel with per-session round-`0` first-write-wins,
  rogue-key-capable public-key registration; `t + 1` rounds; independent honest `n`-party key tables
  across the authenticated-GMW and commitment-layer broadcast slots, with no joint-state merging;
  constant 1-bit payload caps `multiBCBitMsgCap` and `multiHComBCMsgCap` enforced at the honest
  boundary of `multiSyncSigHybrid`), and (2) local bidirectional 1-out-of-2 bit OT `fot Bool` in
  nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)` (no OT reversal). No
  `fHCom2Word`, `fMultiBCWord`, or `fMultiSyncSigWord` remains. Authenticated point-to-point
  channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modeled inline, and
  challenge deliveries of `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit
  lists. Because `multiDSHybrid` omits the two-value relay cap of [DolevStrong1983], no `O(n²)`
  communication bound is claimed.
* **Hardness assumption and concrete bounds.** `WordSignatureScheme` bundles strict-PPT key
  generation and signing, deterministic polynomial-time verification, and perfect completeness on
  arbitrary `List Bool` messages. `S.EUFCMA` is standard unrestricted-message EUF-CMA against
  uniform strict oracle-PPT forgers ([BonehShoup2023], Attack Game 13.1 and Definition 13.2,
  pp. 529–530; [GoldwasserMicaliRivest1988]). It is assumed only in the asymptotic witness,
  emulation, and existential compilation theorems. The two pointwise bounds reuse `authGMWEufCmaErr`
  (two explicit `multiSyncSigForger` success probabilities, each scaled by `n - Cset.card`) and
  `authGMWOfBCBitOTErr` directly, with no explicit finite-control runtime bounds attached to the two
  forgers; `advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma` evaluates `authGMWOfBCBitOTErr` at
  `2 * ((reactiveSFEHybridBudget n cfg C κ + 1) * q)` external calls (private coins uncharged, via
  `Machine.isExtQueryBounded_link`), which is `0` at `q = 0` and `2 * q` when `cfg.maxRounds κ = 0`.
* **Deterministic transitions, fixed `(n, t)`, and corruption threshold (`#1212`, `#5285`).**
  Transitions `F` are deterministic (with corruption-gated abort in `fReactiveSFE`, a no-op when
  `Cset = ∅`). Both `n` and `t` are fixed constants, not functions of `κ` (polynomial bounds may
  depend on `n` and `t`). Pointwise bounds hold for all `n, t : ℕ` (including `n = 0`), arbitrary
  (possibly non-uniform) circuit families, and unbounded `A, Z`, assuming
  `Cset.card ≤ t ∨ Cset = Finset.univ` (setting `t = n - 1` covers every `Cset : Finset (Fin n)`).
  Word-port, strict-PPT, execution-cap, closed-output, and emulation results require `[NeZero n]`
  and unary-to-unary polynomial-time `maxRounds`, `wState`, and `wIn` plus polynomial-time
  `κ ↦ (C κ).code` (no separate `wOut` premise;
  `exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma` takes unary-to-unary `wOut` and
  polynomial-time `F` to compile `C`).
* **Adversaries, environments, and auxiliary input (`#5293`, `#10521`).**
  `reactiveSFEOfEUFCMAThresholdSource` eligibility requires `A.IsPPT` and
  `SteadyAdversaryAdmissible`; `dummyAdversary` is eligible and has a direct witness. Its `Tests`
  predicate requires `Z.IsPPT`, `HasPolyRequestCost` (over all reply sequences, not only reachable
  ones), and `Cset.card ≤ t ∨ Cset = Finset.univ`. Real-side `Computational.ExecCap` and both closed
  `IsPPT` output laws require only `A.IsPPT` and `AdversaryRequestCostBounded` on the adversary (no
  `SteadyAdversaryAdmissible`, no `S.EUFCMA`, and no `Cset.card ≤ t` threshold), alongside
  `[NeZero n]`, the parameter/circuit computability premises, `HasPolyRequestCost` on `Z`, `Z.IsPPT`
  for the two closed output laws, and `hCeval` for the ideal output law (no separate `F`
  computability premise). `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers (not non-uniform advice), while pointwise bounds hold for every `z : List Bool`.
* **Computability.** `reactiveSFEProtocolOfEUFCMA` and `reactiveSFESimOfEUFCMA` are computable Lean
  definitions (not marked `noncomputable`). `reactiveSFEOfEUFCMARealNetPort` and
  `reactiveSFEOfEUFCMAThresholdSource` are `noncomputable`, inherited from
  `authGMWOfEUFCMARealNetPort`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.reactiveSFEOfEUFCMARealNetPort`: statically routed real-world network
  word port (`n ≥ 1`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEProtocolOfEUFCMA`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfEUFCMA`: computable composed protocol and straight-line
  dummy-adversary simulator (fixed before `F`, `ctl`, `A`, `Cset`, `Z`, and the sampler).
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfEUFCMAThresholdSource`: threshold-`t` (or full-corruption)
  source profile for `Computational.Profile.execCut` emulation (with interface lemma
  `reactiveSFEOfEUFCMAThresholdSource_eligible_dummy`).

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add`,
  `Cslib.Crypto.Protocols.UC.advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma`: pointwise concrete
  two-forger EUF-CMA advantage bounds (all `n, t : ℕ`, unbounded `A, Z`, without `S.EUFCMA`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEProtocolOfEUFCMA_isPPT`,
  `Cslib.Crypto.Protocols.UC.reactiveSFESimOfEUFCMA_isPPT`: uniform strict-PPT certificates (without
  `S.EUFCMA`).
* `Cslib.Crypto.Protocols.UC.reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma`,
  `Cslib.Crypto.Protocols.UC.reactiveSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma`:
  explicit-simulator, dummy-adversary, and profile-restricted `Computational.EmulatesOn` into
  `Computational.Profile.execCut` under `S.EUFCMA`.
* `Cslib.Crypto.Protocols.UC.execCap_reactiveSFEProtocolOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_real_exec_reactiveSFEOfEUFCMA_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_ideal_exec_reactiveSFEOfEUFCMA_of_cost`: real-side
  `Computational.ExecCap` and closed strict-PPT output laws of the untruncated executions (without
  `S.EUFCMA`, steadiness, or corruption threshold).
* `Cslib.Crypto.Protocols.UC.exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`:
  existential profile-restricted emulation (`Computational.EmulatesOn` into `Profile.execCut`, with
  retained synchronous barriers, fixed `n ≥ 1` and `t`, and `S.EUFCMA`) for every deterministic
  polynomial-time transition `F`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Attack Game
  13.1 and Definition 13.2, pp. 529–530: `WordSignatureScheme.EUFCMA` definition.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC composition
  context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  signature-based broadcast background.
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

/-! ### Port, protocol, simulator, and threshold source profile -/

/-- Statically routed real-world network word port of `reactiveSFEProtocolOfEUFCMA` (`n ≥ 1`),
pairing `reactiveSFEPartyPort n` with the outer `Unit` channel and `authGMWOfEUFCMARealNetPort n`.
-/
noncomputable abbrev reactiveSFEOfEUFCMARealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n)) :=
  WordPort.sum (reactiveSFEPartyPort n)
    (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfEUFCMARealNetPort n))

/-- Multi-round reactive `n`-party SFE protocol composing `reactiveSFEHybrid` with
`authGMWWordProtocolOfEUFCMA` at capacity `reactiveSFECap n cfg C`. Its only ideal subroutines are
local bidirectional `fot Bool` and two separate local `fMultiSyncNet` instances (no `fMultiBCWord`,
`fMultiSyncSigWord`, or `fHCom2Word`); it retains the monolithic synchronous barriers
`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and `MultiHComNetQ.abort`. -/
@[expose] def reactiveSFEProtocolOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) :=
  compose (reactiveSFEHybrid n cfg C)
    (authGMWWordProtocolOfEUFCMA S n t (reactiveSFECap n cfg C))

/-- Straight-line dummy-adversary simulator for `reactiveSFEProtocolOfEUFCMA` against
`fReactiveSFE`, layering `reactiveSFESim` over `hybridSim` of `authGMWWordSimOfBCBitOT` composed
with `hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t (reactiveSFECap n cfg C))`. Fixed before
the transition `F`, control port, adversary, corruption set, environment, and sampler. -/
@[expose] def reactiveSFESimOfEUFCMA (S : WordSignatureScheme) (n t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (Unit ⊕ AuthGMWOfEUFCMARealQ n))
      (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfEUFCMARealR n))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  compSim (reactiveSFESim n cfg C)
    (hybridSim (compSim (authGMWWordSimOfBCBitOT n (reactiveSFECap n cfg C))
      (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t (reactiveSFECap n cfg C)))))

/-- Threshold-`t` asymptotic source profile for `reactiveSFEProtocolOfEUFCMA`:
`SteadyAdversaryAdmissible` adversaries (`#5293`), `HasPolyRequestCost` environments over all reply
sequences (`#10521`, with no separate call bound), and static corruption sets with
`Cset.card ≤ t ∨ Cset = Finset.univ`. -/
@[expose] noncomputable def reactiveSFEOfEUFCMAThresholdSource (n t : ℕ) [NeZero n]
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) AdvQ AdvR where
  network := reactiveSFEOfEUFCMARealNetPort n
  adversary := SteadyAdversaryAdmissible (reactiveSFEOfEUFCMARealNetPort n) ctl
  tester _ Cset Z :=
    HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z ∧ (Cset.card ≤ t ∨ Cset = Finset.univ)

/-- `dummyAdversary` is eligible in `reactiveSFEOfEUFCMAThresholdSource n t` over
`reactiveSFEOfEUFCMARealNetPort n`. -/
theorem reactiveSFEOfEUFCMAThresholdSource_eligible_dummy (n t : ℕ) [NeZero n] :
    (reactiveSFEOfEUFCMAThresholdSource n t (reactiveSFEOfEUFCMARealNetPort n)).Eligible
      (reactiveSFEOfEUFCMARealNetPort n) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, steadyAdversaryAdmissible_dummy n _⟩

/-! ### Concrete pointwise EUF-CMA and statistical advantage bounds -/

private theorem eval_exec_ideal_eq_fAuthGMW (S : WordSignatureScheme) {n : ℕ} (t : ℕ)
    (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily n cfg)
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) AdvQ AdvR)
    (Cset : Finset (Fin n)) (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (z : List Bool) :
    (exec (fAuthGMWWord n (reactiveSFECap n cfg C)).toProtocol
        (compSim (authGMWWordSimOfBCBitOT n (reactiveSFECap n cfg C))
          (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t (reactiveSFECap n cfg C))))
        Cset (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)) κ z).eval =
      (exec (fReactiveSFE n cfg F).toProtocol
        (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z).eval := by
  rw [← eval_exec_compose_hybridSim, exec_compSim, reactiveSFESimOfEUFCMA]
  exact eval_exec_reactiveSFE_compSim_eq n cfg C κ hCeval _ Cset (absorbAdversary Cset A Z) z

section Concrete

variable (S : WordSignatureScheme) {n : ℕ} (t : ℕ) (cfg : ReactiveSFEParams)
  (C : ReactiveSFECircuitFamily n cfg) {F : ℕ × List Bool → List Bool} (κ : ℕ)
  (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
  {Cset : Finset (Fin n)} (hCset : Cset.card ≤ t ∨ Cset = Finset.univ)
  {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) AdvQ AdvR)
  (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool)
include hCeval hCset

/-- Synchronous-barrier step (retaining `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
`MultiHComNetQ.abort` over local `fot Bool` and two local `fMultiSyncNet` instances; not ITM UC
[Canetti2020]): pointwise advantage bound for every `n, t : ℕ` (including `n = 0`), arbitrary
transition-circuit family `C`, unbounded `A` and `Z`, and `Cset.card ≤ t ∨ Cset = Finset.univ`,
without `S.EUFCMA` or a query bound. Splits into `authGMWEufCmaErr` (two explicit
`multiSyncSigForger` success probabilities, each scaled by `n - Cset.card`) plus the remaining
`authGMWWordProtocolOfBCBitOT` gap against `fAuthGMWWord` (so callers may combine it directly with
`advantage_authGMWWordOfBCBitOT_compSim_le_of_exact`,
`advantage_authGMWWordOfBCBitOT_compSim_le_of_empty_or_univ`, or
`eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one`). -/
theorem advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add :
    let cap := reactiveSFECap n cfg C
    let B := hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t cap)
    let Z' := absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)
    advantage (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
        A (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t cap Cset Z' κ z +
        advantage (authGMWWordProtocolOfBCBitOT n cap) (fAuthGMWWord n cap).toProtocol
          B (compSim (authGMWWordSimOfBCBitOT n cap) B) Cset Z' κ z := by
  intro cap B Z'
  have heq : advantage (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
        A (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z =
      advantage (authGMWWordProtocolOfEUFCMA S n t cap) (fAuthGMWWord n cap).toProtocol
        (dummyAdversary n _ _) (compSim (authGMWWordSimOfBCBitOT n cap) B) Cset Z' κ z := by
    rw [advantage, advantage, exec_eq_exec_dummy, reactiveSFEProtocolOfEUFCMA, exec_compose_dummy,
      ← eval_exec_ideal_eq_fAuthGMW S t cfg C κ hCeval A Cset Z z]
  exact heq.trans_le ((advantage_triangle _ (authGMWWordProtocolOfBCBitOT n cap) _ _ B _ Cset Z' κ
    z).trans (add_le_add_left
      (advantage_authGMWWordProtocolOfEUFCMA_le_eufCma S t cap hCset Z' κ z) _))

/-- Synchronous-barrier step (same model boundary as
`advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add`; no `S.EUFCMA`, not ITM UC [Canetti2020]):
concrete pointwise bound when `absorbAdversary Cset A Z κ z` makes at most `q` external calls
(`ProbOracleComp.IsQueryBounded`, private coins uncharged). Absorbing `reactiveSFEHybrid` scales
external calls by at most `reactiveSFEHybridBudget n cfg C κ + 1`, and the broadcast slot simulator
makes at most `2` external calls per activation, evaluating `authGMWOfBCBitOTErr` at
`2 * ((reactiveSFEHybridBudget n cfg C κ + 1) * q)`. -/
theorem advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma {q : ℕ}
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
        A (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z ≤
      authGMWEufCmaErr S t (reactiveSFECap n cfg C) Cset
          (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)) κ z +
        authGMWOfBCBitOTErr n (reactiveSFECap n cfg C) κ
          (2 * ((reactiveSFEHybridBudget n cfg C κ + 1) * q)) := by
  have hρ : (reactiveSFEHybrid n cfg C κ Cset).IsBounded (reactiveSFEHybridBudget n cfg C κ) :=
    ⟨.pure _ _, isQueryBounded_reactiveSFEHybridHandle n cfg C κ⟩
  have hZ' := Machine.isExtQueryBounded_link
    (isBounded_routeCorrupt Cset (isBounded_hybridWrap hρ)).isExtQueryBounded hq
  have hB : (liftAdversary (In := AuthGMWInput n) (Out := AuthGMWOutput)
      (hetMultiHybridSim (authGMWWordSlotSimsOfEUFCMA S n t (reactiveSFECap n cfg C))
        κ Cset)).IsExtQueryBounded 2 :=
    (Machine.isExtQueryBounded_liftRight (partySpec n (AuthGMWInput n) AuthGMWOutput)
      (isQueryBounded_authGMWWordSlotSimsOfEUFCMA S t (reactiveSFECap n cfg C) κ)).mono (by decide)
  exact (advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add S t cfg C κ hCeval hCset A Z z).trans
    (add_le_add_right (advantage_authGMWWordOfBCBitOT_compSim_le (reactiveSFECap n cfg C) _ Cset _
      κ _ z (Machine.isExtQueryBounded_link hB hZ')) _)

end Concrete

/-! ### Uniform strict-PPT certificates, `Profile.execCut` emulation, and closed executions -/

section Uniform

variable (S : WordSignatureScheme) (n t : ℕ) [NeZero n] {cfg : ReactiveSFEParams}
  (C : ReactiveSFECircuitFamily n cfg)
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
  {F : ℕ × List Bool → List Bool} {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
  {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) AdvQ AdvR}
include hR hwS hwI hC

/-- `reactiveSFEProtocolOfEUFCMA S n t cfg C` is uniform strict PPT for every `WordSignatureScheme`
`S` (without `S.EUFCMA`) and fixed `n ≥ 1` and `t`. -/
theorem reactiveSFEProtocolOfEUFCMA_isPPT :
    (reactiveSFEProtocolOfEUFCMA S n t cfg C).IsPPT (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfEUFCMARealNetPort n)) :=
  reactiveSFEHybrid_isPPT_compose n C (ComputableInPolyTime.unary_to_binary.comp hR) hwS hwI hC
    (authGMWWordProtocolOfEUFCMA_isPPT S n t
      (computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC))

/-- `reactiveSFESimOfEUFCMA S n t cfg C` is uniform strict PPT for every `WordSignatureScheme` `S`
(without `S.EUFCMA`) and fixed `n ≥ 1` and `t`. -/
theorem reactiveSFESimOfEUFCMA_isPPT :
    (reactiveSFESimOfEUFCMA S n t cfg C).IsPPT
      (reactiveSFEIdealNetPort n) (reactiveSFEOfEUFCMARealNetPort n) :=
  have hcap := computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC
  isPPT_compSim_reactiveSFESim n C hR hwS hwI hC _
    (((steadyAdversaryAdmissible_hetMultiHybridSim_authGMWWordSlotSimsOfEUFCMA S n t
      (ComputableInPolyTime.unary_to_binary.comp hcap)).isPPT_compSim
      (authGMWWordSimOfBCBitOT_isPPT n hcap)).hybridSim
        (reactiveSFEPartyPort n) (WordPort.ofDecoder Decoder.unit Decoder.unit))

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over local `fot Bool` and two local `fMultiSyncNet`
instances; fixed `n ≥ 1` and `t`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes`,
nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): explicit `Computational.Witness`
pairing every eligible `A` with `compSim (reactiveSFESimOfEUFCMA S n t cfg C) A` into
`Computational.Profile.execCut` of `fReactiveSFE n cfg F`. -/
theorem reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} {t : ℕ}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (ctl : WordPort AdvQ AdvR) (eufCma : S.EUFCMA)
    (hA : (reactiveSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :
    Computational.Witness (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfEUFCMAThresholdSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
      A (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) := by
  obtain ⟨hAppt, hAsteady⟩ := hA
  have hS := hAsteady.isPPT_compSim (reactiveSFESimOfEUFCMA_isPPT S n t C hR hwS hwI hC)
  refine ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZppt, hZcost, _⟩ => ⟨hZppt, execCap_fReactiveSFE_of_cost n cfg
      F (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset hZcost⟩,
    fun Cset Z ⟨hZppt, hZcost, hCset⟩ => ?_⟩
  let party := WordPort.computable_partyIndex (n := n) reactiveSFEInputPort
  let unitPort := WordPort.ofDecoder Decoder.unit Decoder.unit
  have hRB := ComputableInPolyTime.unary_to_binary.comp hR
  have hcap := computableInPolyTime_reactiveSFECap_unary n hR hwS hwI hC
  have hcapB := ComputableInPolyTime.unary_to_binary.comp hcap
  have hZ₁ := hZppt.absorbAdversary_of_reachable hAppt Cset
    ((hAppt.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hZcost)
  have hZ₁cost := hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
    (reactiveSFEOfEUFCMARealNetPort n) ctl hAsteady.requestCostBounded Cset Z hZcost
  have hρ := reactiveSFEHybrid_isPPT n C hRB hwS hwI hC
  obtain ⟨rc, hrc, hreach⟩ := ((hρ.hybridWrap (nq := authGMWOfEUFCMARealNetPort n)).routeCorrupt
    party).replyCapOn_of_cost Cset _ hZ₁cost
  have hE := hZ₁.absorbHybrid_of_reachable party hρ Cset rc hrc hreach
  have hEcost : HasPolyRequestCost (authGMWPartyPort n) (authGMWOfEUFCMARealNetPort n)
      (absorbHybrid Cset (reactiveSFEHybrid n cfg C) (absorbAdversary Cset A Z)) := by
    refine hasPolyRequestCost_link_routeCorrupt Cset
      (party := reactiveSFEPartyPort n) (net := unitPort.sum (authGMWOfEUFCMARealNetPort n))
      (subParty := authGMWPartyPort n) (subNet := authGMWOfEUFCMARealNetPort n)
      (M := fun κ => hybridWrap (reactiveSFEHybrid n cfg C κ Cset))
      (budget := fun p w =>
        (2 * reactiveSFECodeStride n (cfg.wState p.secParam) (cfg.wIn p.secParam)
          (C p.secParam).code + n) *
          (5 * (encNat (reactiveSFECap n cfg C p.secParam)).length + 4 * n + 10) + w.length)
      ?_ (fun κ q s => by
        refine (isCostBounded_hybridWrap unitPort (authGMWPartyPort n)
          (authGMWOfEUFCMARealNetPort n) _ (reactiveSFEHybrid_isCostBounded n cfg C κ) q s).mono
          (Nat.add_le_add_left ?_ _)
        rcases q with _ | _
        · exact Nat.zero_le _
        · exact le_rfl) hZ₁cost
    have hstr := computableInPolyTime_reactiveSFECodeStride n hwS hwI hC
    have hcapW : ComputableInPolyTime (fun κ => encNat (reactiveSFECap n cfg C κ))
        encUnary encBits := hcapB.encoding_comp
    exact ComputableInPolyTime.polyBounded (by realize_ppt)
  have hBst := steadyAdversaryAdmissible_hetMultiHybridSim_authGMWWordSlotSimsOfEUFCMA S n t hcapB
  have hbc := close_authGMWWordProtocolOfEUFCMA_of_eufCma n hcap eufCma hCset hE hEcost
  have hot := (authGMWWordOfBCBitOT_execCut_admissible_witness_of_syncBarrier n hcap
    (authGMWOfEUFCMARealNetPort n) ⟨⟨hBst.steady.choose⟩, hBst⟩).close Cset _ ⟨hE, hEcost⟩
  refine (Computational.Close.of_eval_eq fun κ z => ?_).trans (hbc.trans (hot.trans
    (Computational.Close.of_eval_eq fun κ z =>
      eval_exec_ideal_eq_fAuthGMW S t cfg C κ (hCeval κ) A Cset Z z)))
  rw [exec_eq_exec_dummy, reactiveSFEProtocolOfEUFCMA, exec_compose_dummy]

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (same model boundary as
`reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma`, with no `SteadyAdversaryAdmissible`
premise; not ITM UC [Canetti2020]): direct `Computational.Witness` pairing `dummyAdversary` with
`reactiveSFESimOfEUFCMA S n t cfg C` into `Computational.Profile.execCut` of
`fReactiveSFE n cfg F`. -/
theorem reactiveSFEOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (eufCma : S.EUFCMA) :
    Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfEUFCMARealNetPort n)
      (reactiveSFEOfEUFCMAThresholdSource n t (reactiveSFEOfEUFCMARealNetPort n))
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
        (reactiveSFEOfEUFCMARealNetPort n) (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
      (dummyAdversary n _ _) (reactiveSFESimOfEUFCMA S n t cfg C) :=
  have hS := reactiveSFESimOfEUFCMA_isPPT S n t C hR hwS hwI hC
  have w := reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hR hwS hwI hC hCeval
    (reactiveSFEOfEUFCMARealNetPort n) eufCma
    (reactiveSFEOfEUFCMAThresholdSource_eligible_dummy n t)
  ⟨⟨hS, trivial⟩, fun Cset _ ⟨hZppt, hZcost, _⟩ => ⟨hZppt, execCap_fReactiveSFE_of_cost n cfg F
      (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset hZcost⟩,
    fun Cset Z hZ => (w.close Cset Z hZ).trans (Computational.Close.of_eval_eq fun _ _ => by
      rw [exec_compSim, absorbAdversary_dummy])⟩

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and `MultiHComNetQ.abort` over local `fot Bool` and two local `fMultiSyncNet`
instances; fixed `n ≥ 1` and `t`, `Cset.card ≤ t ∨ Cset = Finset.univ`, `SteadyAdversaryAdmissible`
adversaries `#5293`, `HasPolyRequestCost` environments `#10521`; neither `Computational.Realizes`,
nor `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` of `fReactiveSFE n cfg F` into `Computational.Profile.execCut`. -/
theorem reactiveSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme}
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (ctl : WordPort AdvQ AdvR) (eufCma : S.EUFCMA) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveSFEOfEUFCMAThresholdSource n t ctl)
      (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
        (fReactiveSFE n cfg F).toProtocol)
      (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol :=
  fun _ hA => ⟨_, reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hR hwS hwI hC
    hCeval ctl eufCma hA⟩

variable (hA : A.IsPPT (reactiveSFEOfEUFCMARealNetPort n) ctl)
  (hcostA : AdversaryRequestCostBounded (reactiveSFEOfEUFCMARealNetPort n) ctl A)
  (Cset : Finset (Fin n)) {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
include hA hcostA

/-- Real-side `Computational.ExecCap` of `reactiveSFEProtocolOfEUFCMA` for every signature scheme
`S` and static corruption set `Cset`, requiring only `A.IsPPT` and `AdversaryRequestCostBounded` on
the adversary (without `S.EUFCMA`, `SteadyAdversaryAdmissible`, `Cset.card ≤ t`, or `Z.IsPPT`),
given `[NeZero n]`, the parameter/circuit computability premises, and `HasPolyRequestCost` on `Z`
(`#10521`). -/
theorem execCap_reactiveSFEProtocolOfEUFCMA_of_cost
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
      (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWOfEUFCMARealNetPort n))
      ctl (reactiveSFEProtocolOfEUFCMA S n t cfg C) A Cset Z :=
  Computational.execCap_of_cost (reactiveSFEPartyPort n) _ ctl
    (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hC) hA hcostA Cset Z hcostZ

/-- Uniform closed strict-PPT output law of the untruncated real execution of
`reactiveSFEProtocolOfEUFCMA`, requiring only `A.IsPPT` and `AdversaryRequestCostBounded` on the
adversary (without `S.EUFCMA`, `SteadyAdversaryAdmissible`, or `Cset.card ≤ t`), given `[NeZero n]`,
the parameter/circuit computability premises, `Z.IsPPT`, and `HasPolyRequestCost` on `Z` (`#10521`).
-/
theorem isPPT_real_exec_reactiveSFEOfEUFCMA_of_cost
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (reactiveSFEProtocolOfEUFCMA S n t cfg C) A Cset Z κ z) :=
  isPPT_exec_of_cost (WordPort.computable_partyIndex reactiveSFEInputPort)
    (reactiveSFEProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hC) hA hcostA Cset hZ hcostZ

/-- Uniform closed strict-PPT output law of the untruncated ideal execution of
`fReactiveSFE n cfg F` with `compSim (reactiveSFESimOfEUFCMA S n t cfg C) A`, requiring only
`A.IsPPT` and `AdversaryRequestCostBounded` on the adversary (without `S.EUFCMA`,
`SteadyAdversaryAdmissible`, `Cset.card ≤ t`, or a separate `F` computability premise), given
`[NeZero n]`, the parameter/circuit computability premises, `hCeval`, `Z.IsPPT`, and
`HasPolyRequestCost` on `Z` (`#10521`). -/
theorem isPPT_ideal_exec_reactiveSFEOfEUFCMA_of_cost
    (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
      (F (κ, List.ofFn x)).getD j.val false)
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
      (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z) := by
  have hS := reactiveSFESimOfEUFCMA_isPPT S n t C hR hwS hwI hC
  have hZ₁ := hZ.absorbAdversary_of_reachable hA Cset
    ((hA.liftAdversary (party := reactiveSFEPartyPort n)).replyCapOn_of_cost Cset Z hcostZ)
  have hZ₁cost := hasPolyRequestCost_absorbAdversary (reactiveSFEPartyPort n)
    (reactiveSFEOfEUFCMARealNetPort n) ctl hcostA Cset Z hcostZ
  obtain ⟨hcapS, hcapF⟩ := execCap_fReactiveSFE_of_cost n cfg
    (fun p => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
    (computable_reactiveSFE_wOut_of_code n hwS hC).polynomiallyBounded hS Cset hZ₁cost
  have hIdeal := (fReactiveSFECircuitFamily_isPPT n C
    (ComputableInPolyTime.unary_to_binary.comp hR) hwS
    (ComputableInPolyTime.unary_to_binary.comp hwI) hC).toProtocol
  refine (isPPT_exec_of_reachable (WordPort.computable_partyIndex reactiveSFEInputPort)
    hIdeal hS hZ₁ Cset hcapS hcapF).congr fun κ z => ?_
  rw [← exec_compSim]
  exact eval_exec_fReactiveSFECircuitFamily_eq_fReactiveSFE (C := C) κ (hCeval κ) _ Cset Z z

end Uniform

/-! ### Existential compilation for deterministic polynomial-time reactive transitions -/

/-- Synchronous-barrier intermediate step under `S.EUFCMA` (background context: `#1212`, `#5285`,
`#5293`, `#10521`; retaining `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and
`MultiHComNetQ.abort` over local bidirectional `fot Bool` and two separate local `fMultiSyncNet`
instances with per-session round-`0` rogue-key-capable PKI and independent honest keys;
deterministic transition `F`, fixed `n ≥ 1` and `t`, single session, static corruption with
`Cset.card ≤ t ∨ Cset = Finset.univ`, corruption-gated abort, `SteadyAdversaryAdmissible`
adversaries, `HasPolyRequestCost` environments; neither `Computational.Realizes`, nor
`Computational.BoundedEmulation`, nor ITM UC [Canetti2020]).

For every deterministic polynomial-time transition `F` and unary-to-unary polynomial-time
`maxRounds`, `wState`, `wIn`, and `wOut`, there exists a uniform transition-circuit family `C`
(quantified before `ctl`, `A`, `Cset`, `Z`, and the auxiliary-input sampler) computing the padded
output bits of `F` such that `reactiveSFEProtocolOfEUFCMA S n t cfg C` is uniform strict PPT, admits
the direct dummy-adversary witness `reactiveSFESimOfEUFCMA S n t cfg C`, achieves profile-restricted
`Computational.EmulatesOn` (with the explicit witness `compSim (reactiveSFESimOfEUFCMA S n t cfg C)
A` for every eligible `A`) into `Computational.Profile.execCut` of `fReactiveSFE n cfg F` over every
control port, and has uniform closed strict-PPT real and ideal output laws on every admitted test.
-/
theorem exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n t : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    (eufCma : S.EUFCMA) :
    ∃ C : ReactiveSFECircuitFamily n cfg,
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      (reactiveSFEProtocolOfEUFCMA S n t cfg C).IsPPT (reactiveSFEPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfEUFCMARealNetPort n)) ∧
      Computational.Witness (reactiveSFEPartyPort n) (reactiveSFEOfEUFCMARealNetPort n)
        (reactiveSFEOfEUFCMAThresholdSource n t (reactiveSFEOfEUFCMARealNetPort n))
        (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n)
          (reactiveSFEOfEUFCMARealNetPort n) (fReactiveSFE n cfg F).toProtocol)
        (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
        (dummyAdversary n _ _) (reactiveSFESimOfEUFCMA S n t cfg C) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
          (reactiveSFEOfEUFCMAThresholdSource n t ctl)
          (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
            (fReactiveSFE n cfg F).toProtocol)
          (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol ∧
        ∀ A, (reactiveSFEOfEUFCMAThresholdSource n t ctl).Eligible ctl A →
          Computational.Witness (reactiveSFEPartyPort n) ctl
            (reactiveSFEOfEUFCMAThresholdSource n t ctl)
            (Computational.Profile.execCut (reactiveSFEPartyPort n) (reactiveSFEBackPort n) ctl
              (fReactiveSFE n cfg F).toProtocol)
            (reactiveSFEProtocolOfEUFCMA S n t cfg C) (fReactiveSFE n cfg F).toProtocol
            A (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) ∧
          ∀ Cset Z, (reactiveSFEOfEUFCMAThresholdSource n t ctl).Tests
              (reactiveSFEPartyPort n) ctl A Cset Z →
            IsPPT encBool (fun κ z =>
              exec (reactiveSFEProtocolOfEUFCMA S n t cfg C) A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec (fReactiveSFE n cfg F).toProtocol
              (compSim (reactiveSFESimOfEUFCMA S n t cfg C) A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ := exists_reactiveSFECircuitFamily n hwS hwI hwO hF
  exact ⟨C, hcode, hCeval, reactiveSFEProtocolOfEUFCMA_isPPT S n t C hR hwS hwI hcode,
    reactiveSFEOfEUFCMA_execCut_dummy_witness_of_syncBarrier_of_eufCma n t C hR hwS hwI hcode
      hCeval eufCma,
    fun ctl =>
      ⟨reactiveSFEOfEUFCMA_emulatesOn_execCut_of_syncBarrier_of_eufCma n t C hR hwS hwI hcode
          hCeval ctl eufCma,
        fun _ ⟨hAppt, hAst⟩ =>
          ⟨reactiveSFEOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma n C hR hwS hwI hcode
              hCeval ctl eufCma ⟨hAppt, hAst⟩,
            fun Cset _ ⟨hZppt, hZcost, _⟩ =>
              ⟨isPPT_real_exec_reactiveSFEOfEUFCMA_of_cost S n t C hR hwS hwI hcode hAppt
                  hAst.requestCostBounded Cset hZppt hZcost,
                isPPT_ideal_exec_reactiveSFEOfEUFCMA_of_cost S n t C hR hwS hwI hcode hAppt
                  hAst.requestCostBounded Cset hCeval hZppt hZcost⟩⟩⟩⟩

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Closed non-vacuity and threshold-boundary witness at `n = 3`: `dummyAdversary` is eligible, an
auxiliary-input-reading environment querying honest party `0` at round `0` is admitted, `t = 1`
excludes precisely the three two-party corruption sets, and `t = 2` admits every corruption set. -/
private example :
    let ctl := reactiveSFEOfEUFCMARealNetPort 3
    let src1 := reactiveSFEOfEUFCMAThresholdSource 3 1 ctl
    let src2 := reactiveSFEOfEUFCMAThresholdSource 3 2 ctl
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ z =>
      (fun r => r.isSome != decide (z = [])) <$> queryParty 0 (.query 0)
    src1.Eligible ctl (dummyAdversary 3 _ _) ∧
      src1.Tests (reactiveSFEPartyPort 3) ctl (dummyAdversary 3 _ _) {1} Z ∧
      (∀ D : Finset (Fin 3), src1.tester (dummyAdversary 3 _ _) D Z ↔
        D ≠ {0, 1} ∧ D ≠ {0, 2} ∧ D ≠ {1, 2}) ∧
      ∀ D : Finset (Fin 3), src2.tester (dummyAdversary 3 _ _) D Z := by
  intro ctl src1 src2 Z
  let q0 : Fin 3 × ReactiveSFEInput := (0, .query 0)
  have hcost : HasPolyRequestCost (reactiveSFEPartyPort 3) ctl Z :=
    ⟨fun _ => ((reactiveSFEPartyPort 3).query q0).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr (Sum.inl q0)))⟩
  have hZppt : Z.IsPPT (reactiveSFEPartyPort 3) ctl := by
    have hq := (IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (Sum.inl ())
      (ComputableInPolyTime.const (encIn := encEnvParam) ((reactiveSFEPartyPort 3).query q0))
      (by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary))
    have hdec := (reactiveSFEPartyPort 3).replyDecoder.computableInPolyTime
    refine (hq.map_with (f := fun (e : EnvParam) u =>
        ((reactiveSFEPartyPort 3).replyDecoder.decode u).isSome != decide (e.aux = []))
      (by realize_ppt)).of_eq fun e => ?_
    simp only [Z, queryParty, ProbOracleComp.lowerWith, Functor.map_map]
    rfl
  refine ⟨reactiveSFEOfEUFCMAThresholdSource_eligible_dummy 3 1, ⟨hZppt, hcost, .inl (by decide)⟩,
    fun D => (and_iff_right hcost).trans ?_, fun D => ⟨hcost, ?_⟩⟩
  · revert D
    decide
  · revert D
    decide

/-- Closed `#10521` echo-doubling separation (reusing `DynamicMultiSessionExecCut.Separations`):
`Profile.all` admits `(dynDoublingAdv, dynFeedbackEnv)` and `dynDoublingAdv` is eligible in
`reactiveSFEOfEUFCMAThresholdSource`, yet both the source profile and the `Profile.execCut` target
(including under `compSim (reactiveSFESimOfEUFCMA ...)`) reject `dynFeedbackEnv`. -/
private example :
    let net := reactiveSFEOfEUFCMARealNetPort 3
    let src := reactiveSFEOfEUFCMAThresholdSource 3 1 dynEchoBitsPort
    let A := dynDoublingAdv 3 _ _
    let Z := dynFeedbackEnv 3 ReactiveSFEInput (SFEOutput (List Bool))
    (Computational.Profile.all net).Eligible dynEchoBitsPort A ∧
      src.Eligible dynEchoBitsPort A ∧
      ∀ (D : Finset (Fin 3)),
        (Computational.Profile.all net).Tests (reactiveSFEPartyPort 3) dynEchoBitsPort A D Z ∧
        ¬ src.Tests (reactiveSFEPartyPort 3) dynEchoBitsPort A D Z ∧
        ∀ (S : WordSignatureScheme) (cfg : ReactiveSFEParams) (C : ReactiveSFECircuitFamily 3 cfg)
          (F : ℕ × List Bool → List Bool),
          let tgt := Computational.Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3)
            dynEchoBitsPort (fReactiveSFE 3 cfg F).toProtocol
          ¬ tgt.Tests (reactiveSFEPartyPort 3) dynEchoBitsPort (dynDoublingAdv 3 _ _) D Z ∧
          ¬ tgt.Tests (reactiveSFEPartyPort 3) dynEchoBitsPort
              (compSim (reactiveSFESimOfEUFCMA S 3 1 cfg C) A) D Z := by
  have hA := dynDoublingAdv_isPPT 3 (reactiveSFEOfEUFCMARealNetPort 3)
  have hst := dynDoublingAdv_steady 3 (reactiveSFEOfEUFCMARealNetPort 3)
  refine ⟨⟨hA, trivial⟩, ⟨hA, hst⟩, fun D => ⟨⟨dynFeedbackEnv_isPPT _, trivial⟩,
    fun ⟨_, hcost, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) _ D
      (fun _ _ _ => ⟨_, rfl⟩)
      ((hA.liftAdversary (party := reactiveSFEPartyPort 3)).replyCapOn_of_cost D _ hcost),
    fun S cfg C F => ⟨fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) _ D
        (fun _ _ _ => ⟨_, rfl⟩) hc,
      fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (reactiveSFEPartyPort 3) _
        (T := compSim (reactiveSFESimOfEUFCMA S 3 1 cfg C) (dynDoublingAdv 3 _ _)) D
        (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hc⟩⟩⟩

/-- Closed boundary witness for `n ≤ 1` at full corruption (`Cset = Finset.univ`, covering `n = 0`
and `n = 1`): there is no honest key to forge and `pairCount n = 0`, so the advantage is `0` for
every signature scheme, transition, adversary, and environment; also inhabits `WordSignatureScheme`
(with a trivial insecure always-accepting scheme, not EUF-CMA) and `reactiveSFEProtocolOfEUFCMA`
strict PPT at `n = 1` with growing rounds and widths. -/
private example :
    let cfg : ReactiveSFEParams := ⟨fun κ => κ + 1, id, id, id⟩
    let S₀ : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], []), sign := fun _ _ => pure [], verify := fun _ _ _ => true
        keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
        sign_ppt := (ComputableInPolyTime.const []).isPPTOn
        verify_polyTime := .const true, verify_sign := fun _ _ _ _ _ _ _ => rfl }
    (∃ C : ReactiveSFECircuitFamily 1 cfg,
      (reactiveSFEProtocolOfEUFCMA S₀ 1 0 cfg C).IsPPT (reactiveSFEPartyPort 1)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfEUFCMARealNetPort 1)) ∧
      (reactiveSFESimOfEUFCMA S₀ 1 0 cfg C).IsPPT
        (reactiveSFEIdealNetPort 1) (reactiveSFEOfEUFCMARealNetPort 1)) ∧
    ∀ {n : ℕ}, n ≤ 1 → ∀ (S : WordSignatureScheme) (t : ℕ) (p : ReactiveSFEParams)
      (C : ReactiveSFECircuitFamily n p) {Q R : Type}
      (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
        (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R)
      (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) Q R) (κ : ℕ) (z : List Bool),
      advantage (reactiveSFEProtocolOfEUFCMA S n t p C) (fReactiveSFECircuitFamily n p C).toProtocol
        A (compSim (reactiveSFESimOfEUFCMA S n t p C) A) Finset.univ Z κ z = 0 := by
  intro cfg S₀
  obtain ⟨C, hC, _⟩ := exists_reactiveSFECircuitFamily 1 (cfg := cfg) (F := Prod.snd)
    .id' .id' .id' (.snd _ _)
  have hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary := by realize_ppt [cfg]
  refine ⟨⟨C, reactiveSFEProtocolOfEUFCMA_isPPT S₀ 1 0 C hR .id' .id' hC,
      reactiveSFESimOfEUFCMA_isPPT S₀ 1 0 C hR .id' .id' hC⟩, ?_⟩
  intro n hn S t p C' Q R A Z κ z
  refine nonpos_iff_eq_zero.mp ((advantage_reactiveSFEOfEUFCMA_compSim_le_eufCma_add S t p C' κ
    (reactiveSFECircuitFamily_eval_eq C' κ) (.inr rfl) A Z z).trans_eq ?_)
  rw [advantage_compSim, advantage, eval_exec_authGMWWordOfBCBitOT_dummy_eq_of_le_one hn]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

/-- Conditional instantiation of `exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma`
at `n = 3` and every threshold `t` (including `t = 1` and dishonest-majority `t = 2`) for a growing
multi-round stateful transition `F (κ, w) = w.reverse` (carrying party inputs into the next round's
hidden state across `κ + 1` rounds, with `wState = wIn = wOut = id`), assuming `S.EUFCMA`. -/
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) (t : ℕ) :
    let cfg : ReactiveSFEParams := ⟨fun κ => κ + 1, id, id, id⟩
    let F : ℕ × List Bool → List Bool := fun p => p.2.reverse
    let ctl := reactiveSFEOfEUFCMARealNetPort 3
    ∃ C : ReactiveSFECircuitFamily 3 cfg,
      Computational.EmulatesOn (reactiveSFEPartyPort 3) ctl
        (reactiveSFEOfEUFCMAThresholdSource 3 t ctl)
        (Computational.Profile.execCut (reactiveSFEPartyPort 3) (reactiveSFEBackPort 3) ctl
          (fReactiveSFE 3 cfg F).toProtocol)
        (reactiveSFEProtocolOfEUFCMA S 3 t cfg C) (fReactiveSFE 3 cfg F).toProtocol := by
  intro cfg F ctl
  obtain ⟨C, _, _, _, _, hall⟩ := exists_reactiveSFEOfEUFCMA_emulatesOn_of_syncBarrier_of_eufCma
    3 t (cfg := cfg) (F := F) (by realize_ppt [cfg]) .id' .id' .id'
    (by realize_ppt [F]) eufCma
  exact ⟨C, (hall ctl).1⟩

end Cslib.Crypto.Protocols.UC

end
