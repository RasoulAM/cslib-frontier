/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.OfBCBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Randomized.Compose
import CslibFrontier.Crypto.Protocols.UC.ComposeStepConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.SimPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Crypto.Protocols.UC.PPT.SteadyComposition
import CslibFrontier.Tactic.RealizePPT

/-!
# Randomized Multi-Round Reactive `n`-Party SFE over Explicit Broadcast and Bit OT

Original library composition (no cited external theorem; synchronous-barrier intermediate step)
composing the per-round XOR coin-sharing hybrid `reactiveRandHybrid` with
`reactiveSFEProtocolOfBCBitOT` (`ReactiveSFE.OfBCBitOT`) on the deterministic coin-XOR transition
`reactiveRandDetF n cfg wRand F`. Reusing the generic `reactiveRandCompose*` infrastructure of
`ReactiveSFE.Randomized.Compose`, the resulting computable protocol
`reactiveRandProtocolOfBCBitOT` emulates stateful randomized multi-round reactive polynomial-time
`n`-party SFE with abort (`fReactiveRandSFE n cfg wRand F`) for every static corruption set, with
no corruption threshold and zero computational hardness assumptions.

Unlike `ReactiveSFE.Randomized` and `ReactiveSFE.RandomizedOfMultiParty`, which keep implicit
shared broadcast transcripts (`AuthGMWWordState.HybridState.pub` and
`MultiHComHybridWordState.pub`) or ideal commitment/multiplication hybrids, the only ideal
subroutines of `reactiveRandProtocolOfBCBitOT` are two separate local instances of explicit ideal
broadcast `fMultiBCWord` and local bidirectional 1-out-of-2 bit OT `fot Bool`. No shared broadcast
transcript and no `fAuthGMWWord`, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`,
or `fMulOTWord` remains.

## Statistical error, external calls, and exact cases

Because `reactiveRandHybrid` is simulated with zero error and makes at most one external query per
activation (private coins are uncharged by `ProbOracleComp.IsQueryBounded`), the external-call
count `q` transfers verbatim, so the statistical error is `reactiveSFEOfBCBitOTErr` on
`reactiveRandDetCfg cfg wRand` at the same call index `q`.

* **General corruption sets (threshold-free).** When `absorbAdversary Cset A Z κ z` makes at most
  `q` external calls, the advantage is at most
  `reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C κ q`.
* **Downward-closed corruption sets.** When `∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset`, the
  string-OT term drops out and the call-independent bound
  `authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ` holds for
  arbitrary unbounded `A` and `Z`.
* **Empty corruption set.** When `Cset = ∅`, only `pairCount n` copies of the committed-AND term
  `mulExtCap (authGMWPairCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ * 2⁻¹ ^ κ`
  remain, with no call bound (exact simulation is not claimed for `n ≥ 2` at `Cset = ∅`).
* **Full corruption and `n ≤ 1`.** Because `reactiveRandSimOfBCBitOT` wraps the honest-party
  simulator in `fullCorruptionSim` via `reactiveRandComposeSim`, simulation at `Cset = Finset.univ`
  is exact (`ProbComp.eval` equality) for every `n : ℕ` (including `n ≥ 2`) without `hCeval`.
  For `n ≤ 1` (`n = 0` or `n = 1`), simulation is exact for every `Cset`.

## Model boundary

Every result holds in this library's constant-party, single-session, static-corruption, pull-based,
monolithic-state, uniform strict-PPT word-port UC model with zero computational hardness
assumptions. Neither unrestricted `Computational.Realizes` nor `Computational.BoundedEmulation` nor
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Synchronous barriers and local hybrids.** Theorems carrying `_of_syncBarrier` inherit
  from `ReactiveSFE.OfBCBitOT` the monolithic `AuthGMWNetQ.finalizeWire` activation (direct
  `i ∈ Cset` branching, implicit `mpGMWPairLinIn` relay, `setReadyAll`), `Finset.Nonempty`-gated
  synchronous `AuthGMWNetQ.abort`, and slot-`1` `Finset.Nonempty`-gated `MultiHComNetQ.abort`.
  Neither shared broadcast transcript remains, but none of those synchronous barriers is derived
  from `fMultiBCWord`. Both `fMultiBCWord` instances (1-bit payload caps, not joint-state-merged)
  and pairwise bidirectional `fot Bool` sessions (no OT reversal) are local (non-global,
  simulator-emulated), broadcast is not realized from point-to-point channels, and point-to-point
  channels in the bit-OT subprotocols are modeled inline.
* **Per-round uniform tapes and party count.** Each completed round
  `r < cfg.maxRounds κ` draws a fresh exact fixed-length uniform tape
  `BitString.uniformBits (wRand κ)`; other distributions are not treated. The party count `n` is a
  fixed constant (not `n(κ)`). Pointwise bounds and `Finset.univ` / `n ≤ 1` exactness hold for all
  `n : ℕ` (including `0`) and arbitrary circuit families; word ports, strict-PPT certificates,
  execution caps, closed output laws, and emulation require `[NeZero n]` and unary-to-unary
  polynomial-time `cfg.maxRounds`, `cfg.wState`, `cfg.wIn`, and `wRand` (unary `cfg.maxRounds` is
  inherited from `reactiveSFEProtocolOfBCBitOT_isPPT`).
* **Adversaries, environments, and targets.** Source profiles restrict general
  adversaries to `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible via
  `reactiveRandComposeSource_eligible_dummy`). Uncapped `reactiveRandOfBCBitOTSource` and
  `reactiveRandOfBCBitOTCallSource` target `Computational.Profile.all (reactiveSFEIdealNetPort n)`
  and `reactiveSFECallTarget` and require downward-closed `Cset` or an external-call bound.
  Execution-capped `reactiveRandComposeExecCutSource` targets `reactiveRandExecCutTarget`
  (`Computational.Profile.execCut`) and requires `HasPolyRequestCost` over all reply sequences
  (dropping any `z`-uniform call bound). Real-side `Computational.ExecCap` and closed strict-PPT
  real and ideal output laws require only `Adversary.IsPPT` and `AdversaryRequestCostBounded` (no
  steadiness). `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers.
* **Computability.** `reactiveRandProtocolOfBCBitOT`, `reactiveRandSimOfBCBitOT`, and
  `reactiveRandOfBCBitOTCallSource` are computable; `reactiveRandOfBCBitOTSource` and the reused
  word ports and `reactiveSFEOfBCBitOTErr` are `noncomputable`.

## Main definitions

In `Cslib.Crypto.Protocols.UC`:

* `reactiveRandProtocolOfBCBitOT`, `reactiveRandSimOfBCBitOT`: computable composed protocol and
  straight-line simulator (built via `reactiveRandComposeSim`).
* `reactiveRandOfBCBitOTSource`, `reactiveRandOfBCBitOTCallSource`: uncapped asymptotic and
  external-call-indexed source profiles (instantiating `reactiveRandComposeDownwardOrCallSource`
  and `reactiveRandComposeDownwardOrCallConcreteSource`).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `eval_exec_reactiveRandOfBCBitOT_eq_of_univ`, `eval_exec_reactiveRandOfBCBitOT_eq_of_le_one`,
  `advantage_reactiveRandOfBCBitOT_compSim_le`,
  `advantage_reactiveRandOfBCBitOT_compSim_le_of_exact`,
  `advantage_reactiveRandOfBCBitOT_compSim_le_of_empty`: exactness and pointwise bounds (all `n`).
* `reactiveRandProtocolOfBCBitOT_isPPT`, `reactiveRandSimOfBCBitOT_isPPT`: strict-PPT certificates.
* `reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier`,
  `reactiveRandOfBCBitOT_concreteEmulates_of_syncBarrier`,
  `reactiveRandOfBCBitOT_emulatesOn_of_syncBarrier`: call-indexed concrete and uncapped emulation.
* `reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier`,
  `reactiveRandOfBCBitOT_emulatesOn_execCut_of_syncBarrier`,
  `execCap_and_isPPT_exec_reactiveRandOfBCBitOT_of_cost`: execution-cut witnesses, emulation,
  execution cap, and closed strict-PPT output laws.
* `exists_reactiveRandSFEOfBCBitOT_emulatesOn_of_syncBarrier`: single-compilation existential
  realization for every randomized polynomial-time reactive transition `F`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC context.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640) and Section 7.5.2.4 (Eq. 7.48, p. 707): coin XOR.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party circuit evaluation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol, simulator, and uncapped source profiles -/

/-- Library construction (synchronous-barrier intermediate step): computable randomized multi-round
reactive `n`-party SFE protocol composing `reactiveRandHybrid` with
`reactiveSFEProtocolOfBCBitOT` on `reactiveRandDetCfg cfg wRand`. Its only ideal subroutines are
two separate local `fMultiBCWord` instances and local bidirectional `fot Bool`; it retains the
synchronous `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort`
barriers of `ReactiveSFE.OfBCBitOT`. -/
@[expose] def reactiveRandProtocolOfBCBitOT (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Protocol n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) :=
  compose (reactiveRandHybrid n wRand)
    (reactiveSFEProtocolOfBCBitOT n (reactiveRandDetCfg cfg wRand) C)

/-- Library construction (synchronous-barrier intermediate step): computable straight-line
dummy-adversary simulator for `reactiveRandProtocolOfBCBitOT` against `fReactiveRandSFE`, built via
`reactiveRandComposeSim` (`reactiveRandHonestSim` over `reactiveSFESimOfBCBitOT` when some party
is honest, and `fullCorruptionSim` when all parties are corrupted). -/
@[expose] def reactiveRandSimOfBCBitOT (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) :
    Adversary n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n)))
      (RoutedNetR (SFEOutput (List Bool))
        (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
      (ReactiveSFEIdealQ n) (ReactiveSFEIdealR n) :=
  reactiveRandComposeSim n cfg wRand
    (reactiveSFEProtocolOfBCBitOT n (reactiveRandDetCfg cfg wRand) C)
    (reactiveSFESimOfBCBitOT n (reactiveRandDetCfg cfg wRand) C)

/-- Uncapped asymptotic source profile for `reactiveRandProtocolOfBCBitOT`:
`SteadyAdversaryAdmissible` adversaries and either a downward-closed corruption set or a
`z`-uniform polynomial external-call bound on `absorbAdversary Cset A Z` (private coins uncharged),
with no corruption threshold. -/
@[expose] noncomputable def reactiveRandOfBCBitOTSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.Profile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR :=
  reactiveRandComposeDownwardOrCallSource n (reactiveSFEOfBCBitOTNetPort n) ctl

/-- Computable call-indexed form of `reactiveRandOfBCBitOTSource`: `SteadyAdversaryAdmissible`
adversaries and either a downward-closed `Cset` or at most `q` external calls on the support of
`draw κ`. -/
@[expose] def reactiveRandOfBCBitOTCallSource (n : ℕ) [NeZero n] {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteProfile n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR ℕ :=
  reactiveRandComposeDownwardOrCallConcreteSource n
    ((reactiveRandOfBCBitOTSource n ctl).Eligible ctl)

/-! ### Exactness and pointwise statistical bounds (all `n : ℕ`) -/

section Pointwise

variable (n : ℕ) (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}
  {AdvQ AdvR : Type}
  (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
    (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
    (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR)

/-- Exact full-corruption simulation (`Cset = Finset.univ`) for every `n : ℕ` (including `n ≥ 2`),
arbitrary circuit family `C`, transition `F`, adversary `A`, and environment `Z` (no `hCeval`
needed), via `fullCorruptionSim` inside `reactiveRandComposeSim`. -/
theorem eval_exec_reactiveRandOfBCBitOT_eq_of_univ (F : ℕ × List Bool → List Bool)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (reactiveRandProtocolOfBCBitOT n cfg wRand C) A Finset.univ Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) Finset.univ Z κ z).eval :=
  eval_exec_reactiveRandCompose_eq A Finset.univ Z κ z fun h => absurd rfl h

/-- Exact zero-error simulation for `n ≤ 1` (`n = 0` or `n = 1`), for every corruption set,
adversary, environment, `κ`, and `z`. -/
theorem eval_exec_reactiveRandOfBCBitOT_eq_of_le_one {n : ℕ} (hn : n ≤ 1)
    (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    {F : ℕ × List Bool → List Bool} (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {AdvQ AdvR : Type}
    (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    (exec (reactiveRandProtocolOfBCBitOT n cfg wRand C) A Cset Z κ z).eval =
      (exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) Cset Z κ z).eval :=
  eval_exec_reactiveRandCompose_eq A Cset Z κ z fun _ =>
    eval_exec_reactiveSFEOfBCBitOT_dummy_eq_of_le_one (reactiveRandDetCfg cfg wRand) C κ hn hCeval
      Cset _ z

/-- Synchronous-barrier intermediate step (over two separate local `fMultiBCWord` instances and
local bidirectional `fot Bool`; neither `Computational.Realizes`, `Computational.BoundedEmulation`,
nor ITM UC [Canetti2020]): threshold-free pointwise distinguishing bound at external-call budget `q`
(`ProbOracleComp.IsQueryBounded`, private coins uncharged; zero extra call overhead from
`reactiveRandHybrid`, all `n : ℕ`). -/
theorem advantage_reactiveRandOfBCBitOT_compSim_le (κ q : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Cset : Finset (Fin n))
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool)
    (hq : ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q) :
    advantage (reactiveRandProtocolOfBCBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) Cset Z κ z ≤
      reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C κ q :=
  advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfBCBitOT_dummy_le n _ C κ q hCeval Cset _ z (by
      simpa only [max_self, Nat.one_mul] using isExtQueryBounded_absorbHybrid
        (isExtQueryBounded_reactiveRandHybrid n wRand κ Cset) hq)

/-- Synchronous-barrier intermediate step: call-independent pointwise bound for every
downward-closed corruption set `Cset`, arbitrary unbounded `A` and `Z`, and all `n : ℕ`. -/
theorem advantage_reactiveRandOfBCBitOT_compSim_le_of_exact (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    {Cset : Finset (Fin n)} (hdown : ∀ i j : Fin n, i < j → j ∈ Cset → i ∈ Cset)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfBCBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) Cset Z κ z ≤
      authGMWOfBitOTBaseErr n (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C) κ :=
  advantage_reactiveRandCompose_compSim_le A Cset Z κ z fun _ =>
    advantage_reactiveSFEOfBCBitOT_dummy_le_of_exact n _ C κ hCeval hdown _ z

/-- Synchronous-barrier intermediate step: at `Cset = ∅`, only the `pairCount n`
committed-AND soundness terms remain, with no call bound on `A` or `Z` (all `n : ℕ`; exact
simulation is not claimed for `n ≥ 2`). -/
theorem advantage_reactiveRandOfBCBitOT_compSim_le_of_empty (κ : ℕ)
    (hCeval : ∀ x j, (C κ).eval Boolean.interpretation x j =
      (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
    (Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR) (z : List Bool) :
    advantage (reactiveRandProtocolOfBCBitOT n cfg wRand C)
        (fReactiveRandSFE n cfg wRand F).toProtocol A
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) ∅ Z κ z ≤
      (pairCount n : ℝ≥0) *
        ((mulExtCap (authGMWPairCap (reactiveSFECap n (reactiveRandDetCfg cfg wRand) C)) κ : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ κ) :=
  advantage_reactiveRandCompose_compSim_le A ∅ Z κ z fun _ =>
    (advantage_compSim_dummy ..).symm.trans_le
      (advantage_reactiveSFEOfBCBitOT_compSim_le_of_empty_or_univ n _ C κ hCeval
        (dummyAdversary n _ _) (.inl rfl) _ z)

end Pointwise

/-! ### Uniform strict PPT, concrete and `Profile.execCut` emulation, and output laws -/

section Emulation

variable (n : ℕ) [NeZero n] {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ}
  (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand)) {F : ℕ × List Bool → List Bool}
  (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
  (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
  (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
  (hwR : ComputableInPolyTime wRand encUnary encUnary)
  (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
include hR hwS hwI hwR hC

/-- `reactiveRandProtocolOfBCBitOT` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandProtocolOfBCBitOT_isPPT :
    (reactiveRandProtocolOfBCBitOT n cfg wRand C).IsPPT (reactiveSFEPartyPort n)
      (reactiveRandComposeNetPort n (reactiveSFEOfBCBitOTNetPort n)) :=
  reactiveRandHybrid_isPPT_compose n hwR
    (reactiveSFEProtocolOfBCBitOT_isPPT n (cfg := reactiveRandDetCfg cfg wRand) C hR hwS
      (hwI.unary_add' hwR) hC)

/-- `reactiveRandSimOfBCBitOT` is uniform strict PPT for fixed `n ≥ 1`. -/
theorem reactiveRandSimOfBCBitOT_isPPT :
    (reactiveRandSimOfBCBitOT n cfg wRand C).IsPPT (reactiveSFEIdealNetPort n)
      (reactiveRandComposeRealNetPort n (reactiveSFEOfBCBitOTNetPort n)) :=
  reactiveRandComposeSim_isPPT hwI hwR
    (reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfBCBitOT_isPPT n C hR hwS (hwI.unary_add' hwR) hC)

/-- Steadiness-free real-side `Computational.ExecCap` and closed strict-PPT real and ideal output
laws of the untruncated executions of `reactiveRandProtocolOfBCBitOT` (requiring only
`Adversary.IsPPT` and `AdversaryRequestCostBounded` on `A`, plus `HasPolyRequestCost` on `Z`). -/
theorem execCap_and_isPPT_exec_reactiveRandOfBCBitOT_of_cost
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits)
    {AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR}
    (hA : A.IsPPT (reactiveRandComposeRealNetPort n (reactiveSFEOfBCBitOTNetPort n)) ctl)
    (hcostA : AdversaryRequestCostBounded
      (reactiveRandComposeRealNetPort n (reactiveSFEOfBCBitOTNetPort n)) ctl A)
    (Cset : Finset (Fin n))
    {Z : Environment n ReactiveSFEInput (SFEOutput (List Bool)) AdvQ AdvR}
    (hZ : Z.IsPPT (reactiveSFEPartyPort n) ctl)
    (hcostZ : HasPolyRequestCost (reactiveSFEPartyPort n) ctl Z) :
    Computational.ExecCap (reactiveSFEPartyPort n)
        (reactiveRandComposeNetPort n (reactiveSFEOfBCBitOTNetPort n)) ctl
        (reactiveRandProtocolOfBCBitOT n cfg wRand C) A Cset Z ∧
      IsPPT encBool (fun κ z =>
        exec (reactiveRandProtocolOfBCBitOT n cfg wRand C) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fReactiveRandSFE n cfg wRand F).toProtocol
        (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) Cset Z κ z) :=
  execCap_and_isPPT_exec_reactiveRandCompose_of_cost hwI hwR
    (reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS (hwI.unary_add' hwR) hC)
    (reactiveSFESimOfBCBitOT_isPPT n C hR hwS (hwI.unary_add' hwR) hC)
    hR hwS (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS hC)
    hF hA hcostA Cset hZ hcostZ

variable (hCeval : ∀ κ x j, (C κ).eval Boolean.interpretation x j =
  (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false)
include hCeval

/-- Synchronous-barrier intermediate step (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool`; `SteadyAdversaryAdmissible` source, uncapped
`reactiveSFECallTarget`, neither `Computational.Realizes` nor `Computational.BoundedEmulation` nor
ITM UC [Canetti2020]): call-indexed `Computational.ConcreteWitness` with error
`reactiveSFEOfBCBitOTErr`. -/
theorem reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR)
    {A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
      (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR}
    (hA : (reactiveRandOfBCBitOTSource n ctl).Eligible ctl A) :
    Computational.ConcreteWitness
      (reactiveRandOfBCBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      A (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) (fun _ q => q)
      (reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C) where
  eligible := ⟨hA.2.isPPT_compSim (reactiveRandSimOfBCBitOT_isPPT n C hR hwS hwI hwR hC), trivial⟩
  carry _ _ _ _ _ _ := trivial
  bound κ q Cset Z draw h := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z hz =>
    h.elim
      (fun hdown => (advantage_reactiveRandOfBCBitOT_compSim_le_of_exact n cfg wRand C A κ
        (hCeval κ) hdown Z z).trans (le_add_of_nonneg_right zero_le))
      fun hq => advantage_reactiveRandOfBCBitOT_compSim_le n cfg wRand C A κ q (hCeval κ) Cset Z z
        (hq z hz)

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier`, not ITM UC [Canetti2020]): call-indexed
`Computational.ConcreteEmulates` into uncapped `reactiveSFECallTarget`. -/
theorem reactiveRandOfBCBitOT_concreteEmulates_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.ConcreteEmulates
      (reactiveRandOfBCBitOTCallSource n ctl) (reactiveSFECallTarget n ctl)
      (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      (fun _ q => q) (reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C) :=
  fun _ hA => ⟨_, reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hC hCeval
    ctl hA⟩

/-- Synchronous-barrier intermediate step (same synchronous-barrier, local-hybrid,
`SteadyAdversaryAdmissible`, and uncapped-target restrictions as
`reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): asymptotic `Computational.EmulatesOn`
into uncapped `Computational.Profile.all (reactiveSFEIdealNetPort n)`. -/
theorem reactiveRandOfBCBitOT_emulatesOn_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandOfBCBitOTSource n ctl) (Computational.Profile.all (reactiveSFEIdealNetPort n))
      (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol :=
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS (hwI.unary_add' hwR) hC).polynomiallyBounded
  fun _ hA => ⟨_, (reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier n C hR hwS hwI hwR hC hCeval
    ctl hA).toWitness PolynomiallyBounded id (fun _ _ h _ => ⟨h.1, trivial⟩)
    (fun _ _ hZ _ _ => hZ.2.elim
      (fun hdown => ⟨fun _ => 0, .const 0, .of_forall fun _ => .inl hdown⟩)
      fun ⟨q, hq, hbd⟩ => ⟨q, hq, .of_forall fun κ => .inr fun z _ => hbd κ z⟩)
    (fun _ hq => negligible_reactiveSFEOfBCBitOTErr n C hcap hq)⟩

/-- Synchronous-barrier intermediate step (retaining `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` over two separate local `fMultiBCWord`
instances and local bidirectional `fot Bool`; `SteadyAdversaryAdmissible` source with
`HasPolyRequestCost` environments; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): execution-cut witnesses into
`reactiveRandExecCutTarget`, both directly for `dummyAdversary` and for every eligible adversary
at every control port, obtained directly from `reactiveRandCompose_execCut_witness`. -/
theorem reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier :
    let net := reactiveSFEOfBCBitOTNetPort n
    let real := reactiveRandComposeRealNetPort n net
    Computational.Witness (reactiveSFEPartyPort n) real
      (reactiveRandComposeExecCutSource n net real)
      (reactiveRandExecCutTarget n cfg wRand F real)
      (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
      (dummyAdversary n _ _) (reactiveRandSimOfBCBitOT n cfg wRand C) ∧
    ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR)
      (A : ExecAdversary n ReactiveSFEInput (SFEOutput (List Bool))
        (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n))
        (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)) AdvQ AdvR),
      (reactiveRandComposeExecCutSource n net ctl).Eligible ctl A →
      Computational.Witness (reactiveSFEPartyPort n) ctl
        (reactiveRandComposeExecCutSource n net ctl) (reactiveRandExecCutTarget n cfg wRand F ctl)
        (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol
        A (compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A) :=
  have hwI' := hwI.unary_add' hwR
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS hwI' hC).polynomiallyBounded
  reactiveRandCompose_execCut_witness (F := F) hwI hwR
    (reactiveSFEProtocolOfBCBitOT_isPPT n C hR hwS hwI' hC)
    (reactiveSFESimOfBCBitOT_isPPT n C hR hwS hwI' hC)
    (computable_reactiveSFE_wOut_of_code n (cfg := reactiveRandDetCfg cfg wRand) hwS
      hC).polynomiallyBounded
    (fun κ q Cset _ Z z hq =>
      advantage_reactiveSFEOfBCBitOT_dummy_le n _ C κ q (hCeval κ) Cset Z z hq)
    fun _ hq => negligible_reactiveSFEOfBCBitOTErr n C hcap hq

/-- Synchronous-barrier intermediate step (same restrictions as
`reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier`; neither `Computational.Realizes` nor
`Computational.BoundedEmulation` nor ITM UC [Canetti2020]): asymptotic `Computational.EmulatesOn`
into `reactiveRandExecCutTarget` (`Computational.Profile.execCut`). -/
theorem reactiveRandOfBCBitOT_emulatesOn_execCut_of_syncBarrier {AdvQ AdvR : Type}
    (ctl : WordPort AdvQ AdvR) :
    Computational.EmulatesOn (reactiveSFEPartyPort n) ctl
      (reactiveRandComposeExecCutSource n (reactiveSFEOfBCBitOTNetPort n) ctl)
      (reactiveRandExecCutTarget n cfg wRand F ctl)
      (reactiveRandProtocolOfBCBitOT n cfg wRand C) (fReactiveRandSFE n cfg wRand F).toProtocol :=
  fun _ hA => ⟨_, (reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier n C hR hwS hwI hwR hC
    hCeval).2 ctl _ hA⟩

end Emulation

/-! ### Single-compilation existential realization for randomized reactive transitions -/

/-- Synchronous-barrier intermediate step (falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, a point-to-point-channel realization, and ITM UC [Canetti2020]):
**randomized multi-round reactive polynomial-time `n`-party SFE over explicit local broadcast
`fMultiBCWord` and local bidirectional `fot Bool`**, with no shared broadcast transcript, fresh
uniform per-round tapes `BitString.uniformBits (wRand κ)`, fixed `n ≥ 1`, threshold-free static
corruption, single session, retained `AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1`
`MultiHComNetQ.abort` barriers, inline authenticated channels, `SteadyAdversaryAdmissible`
adversaries, `HasPolyRequestCost` environments for `Profile.execCut`, and zero computational
hardness assumptions.

Compiles `reactiveRandDetF n cfg wRand F` **once** (via `exists_reactiveSFECircuitFamily`) before
quantifying over control ports, adversaries, corruption sets, environments, and auxiliary-input
samplers. -/
theorem exists_reactiveRandSFEOfBCBitOT_emulatesOn_of_syncBarrier (n : ℕ) [NeZero n]
    {cfg : ReactiveSFEParams} {wRand : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    (hR : ComputableInPolyTime cfg.maxRounds encUnary encUnary)
    (hwS : ComputableInPolyTime cfg.wState encUnary encUnary)
    (hwI : ComputableInPolyTime cfg.wIn encUnary encUnary)
    (hwR : ComputableInPolyTime wRand encUnary encUnary)
    (hwO : ComputableInPolyTime cfg.wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand),
      let pp := reactiveSFEPartyPort n
      let net := reactiveSFEOfBCBitOTNetPort n
      let real := reactiveRandComposeRealNetPort n net
      let ideal := (fReactiveRandSFE n cfg wRand F).toProtocol
      let π := reactiveRandProtocolOfBCBitOT n cfg wRand C
      let D := reactiveRandSimOfBCBitOT n cfg wRand C
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (reactiveRandDetF n cfg wRand F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT pp (reactiveRandComposeNetPort n net) ∧
      D.IsPPT (reactiveSFEIdealNetPort n) real ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C κ (q κ)) ∧
      Computational.Witness pp real (reactiveRandComposeExecCutSource n net real)
        (reactiveRandExecCutTarget n cfg wRand F real) π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn pp ctl (reactiveRandOfBCBitOTSource n ctl)
          (Computational.Profile.all (reactiveSFEIdealNetPort n)) π ideal ∧
        Computational.EmulatesOn pp ctl (reactiveRandComposeExecCutSource n net ctl)
          (reactiveRandExecCutTarget n cfg wRand F ctl) π ideal ∧
        (∀ A, (reactiveRandComposeExecCutSource n net ctl).Eligible ctl A →
          Computational.Witness pp ctl (reactiveRandComposeExecCutSource n net ctl)
            (reactiveRandExecCutTarget n cfg wRand F ctl) π ideal A (compSim D A) ∧
          Computational.ConcreteWitness (reactiveRandOfBCBitOTCallSource n ctl)
            (reactiveSFECallTarget n ctl) π ideal A (compSim D A) (fun _ q => q)
            (reactiveSFEOfBCBitOTErr n (reactiveRandDetCfg cfg wRand) C)) ∧
        ∀ A, A.IsPPT real ctl → AdversaryRequestCostBounded real ctl A →
          ∀ Cset Z, Z.IsPPT pp ctl → HasPolyRequestCost pp ctl Z →
            Computational.ExecCap pp (reactiveRandComposeNetPort n net) ctl π A Cset Z ∧
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hCeval⟩ :=
    exists_reactiveSFECircuitFamily n (cfg := reactiveRandDetCfg cfg wRand)
      hwS (hwI.unary_add' hwR) hwO (computable_reactiveRandDetF n hwS hwI hwR hF)
  have hcap := (computableInPolyTime_reactiveSFECap_unary n (cfg := reactiveRandDetCfg cfg wRand)
    hR hwS (hwI.unary_add' hwR) hcode).polynomiallyBounded
  have hw := reactiveRandOfBCBitOT_execCut_witness_of_syncBarrier n C hR hwS hwI hwR hcode hCeval
  exact ⟨C, hcode, hCeval, reactiveRandProtocolOfBCBitOT_isPPT n C hR hwS hwI hwR hcode,
    reactiveRandSimOfBCBitOT_isPPT n C hR hwS hwI hwR hcode,
    fun _ hq => negligible_reactiveSFEOfBCBitOTErr n C hcap hq, hw.1, fun ctl =>
      ⟨reactiveRandOfBCBitOT_emulatesOn_of_syncBarrier n C hR hwS hwI hwR hcode hCeval ctl,
        reactiveRandOfBCBitOT_emulatesOn_execCut_of_syncBarrier n C hR hwS hwI hwR hcode hCeval ctl,
        fun _ hA => ⟨hw.2 ctl _ hA, reactiveRandOfBCBitOT_concreteWitness_of_syncBarrier n C hR hwS
          hwI hwR hcode hCeval ctl hA⟩,
        fun _ hA hcostA Cset _ hZ hcostZ =>
          execCap_and_isPPT_exec_reactiveRandOfBCBitOT_of_cost n C hR hwS hwI hwR hcode hF
            hA hcostA Cset hZ hcostZ⟩⟩

/-! ### Inline non-vacuity, boundary, and echo-doubling separation witnesses -/

/-- Non-vacuity witness on a 3-party growing-round stateful XOR-latch (`maxRounds κ = κ + 1`,
`wRand = 1`): `F` depends on both state and fresh tape, `Profile.execCut` emulation holds, and
real/ideal `IsPPT` hold at non-downward-closed dishonest majority `{1, 2}` for an interactive
`z`-reading `HasPolyRequestCost` environment. -/
private example :
    let cfg : ReactiveSFEParams := ⟨(· + 1), fun _ => 1, fun _ => 1, fun _ => 1⟩
    let F : ℕ × List Bool → List Bool := fun p => [xor (p.2.getD 0 false) (p.2.getD 4 false)]
    let np := reactiveRandComposeRealNetPort 3 (reactiveSFEOfBCBitOTNetPort 3)
    let Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ z =>
      (fun o => o.isSome || z.headD false) <$> queryParty 0 (.query 0)
    F (0, [false, false, false, false, false]) ≠ F (0, [true, false, false, false, false]) ∧
    F (0, [false, false, false, false, false]) ≠ F (0, [false, false, false, false, true]) ∧
    ∃ C, let π := reactiveRandProtocolOfBCBitOT 3 cfg (fun _ => 1) C
      let D := compSim (reactiveRandSimOfBCBitOT 3 cfg (fun _ => 1) C) (dummyAdversary 3 _ _)
      Computational.EmulatesOn (reactiveSFEPartyPort 3) np
        (reactiveRandComposeExecCutSource 3 (reactiveSFEOfBCBitOTNetPort 3) np)
        (reactiveRandExecCutTarget 3 cfg (fun _ => 1) F np) π
        (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) {1, 2} Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fReactiveRandSFE 3 cfg (fun _ => 1) F).toProtocol D {1, 2} Z κ z) := by
  intro cfg F np Z
  have h1 : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have _ := (reactiveSFEPartyPort 3).replyDecoder.computableInPolyTime
  have hZ : Z.IsPPT (reactiveSFEPartyPort 3) np := ((IsOraclePPTOn.query_take
    (Operation := Unit ⊕ Unit) (.inl ()) (.const ((reactiveSFEPartyPort 3).query (0, .query 0)))
    (by fun_prop : ComputableInPolyTime EnvParam.replyBound _ _)).map_with
    (f := fun e u => ((reactiveSFEPartyPort 3).replyDecoder.decode u).isSome || e.aux.headD false)
    (by realize_ppt)).of_eq fun _ => rfl
  have hb := ComputableInPolyTime.snd encUnary encBits
  obtain ⟨C, _, _, _, _, _, _, hctl⟩ := exists_reactiveRandSFEOfBCBitOT_emulatesOn_of_syncBarrier 3
    (cfg := cfg) (wRand := fun _ => 1) (by realize_ppt [cfg]) h1 h1 h1 h1
    ((ComputableInPolyTime.bool_xor.comp ((hb.bitsGetDWithInput (.const 0) false).prod
      (hb.bitsGetDWithInput (.const 4) false))).of_enc_eq (encD := encBits) fun _ => rfl)
  obtain ⟨_, hEm, _, hLaws⟩ := hctl np
  obtain ⟨hA, hst⟩ := reactiveRandComposeSource_eligible_dummy 3 (reactiveSFEOfBCBitOTNetPort 3)
  exact ⟨by decide, by decide, C, hEm, (hLaws _ hA hst.requestCostBounded {1, 2} Z hZ
    ⟨_, .const _, fun _ _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)⟩).2⟩

/-- Exactness boundary witness: `n = 1` exactness for every `Cset` and `n = 3` full-corruption
exactness without `hCeval`. -/
private example (κ : ℕ) (Cset1 : Finset (Fin 1)) (z : List Bool) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1⟩
    let C1 : ReactiveSFECircuitFamily 1 (reactiveRandDetCfg cfg (fun _ => 1)) := fun _ =>
      ⟨.empty, fun _ => .input ⟨0, Nat.succ_pos _⟩⟩
    let C3 : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg cfg (fun _ => 1)) := fun _ =>
      ⟨.empty, fun _ => .input ⟨0, Nat.succ_pos _⟩⟩
    (exec (reactiveRandProtocolOfBCBitOT 1 cfg (fun _ => 1) C1) (dummyAdversary 1 _ _) Cset1
        (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveRandSFE 1 cfg (fun _ => 1) (fun p => [p.2.getD 0 false])).toProtocol
        (compSim (reactiveRandSimOfBCBitOT 1 cfg (fun _ => 1) C1) (dummyAdversary 1 _ _)) Cset1
        (fun _ _ => pure true) κ z).eval ∧
    (exec (reactiveRandProtocolOfBCBitOT 3 cfg (fun _ => 1) C3) (dummyAdversary 3 _ _) Finset.univ
        (fun _ _ => pure true) κ z).eval =
      (exec (fReactiveRandSFE 3 cfg (fun _ => 1) Prod.snd).toProtocol
        (compSim (reactiveRandSimOfBCBitOT 3 cfg (fun _ => 1) C3) (dummyAdversary 3 _ _))
        Finset.univ (fun _ _ => pure true) κ z).eval :=
  ⟨eval_exec_reactiveRandOfBCBitOT_eq_of_le_one le_rfl _ _ _ κ (fun _ ⟨0, _⟩ => rfl) _ Cset1 _ z,
    eval_exec_reactiveRandOfBCBitOT_eq_of_univ 3 _ _ _ _ Prod.snd _ κ z⟩

/-- Call-budget sharpness: `reactiveRandOfBCBitOTCallSource` accepts downward-closed `{0}` at
`q = 0`, accepts `{1}` at `q = 1`, and rejects `{1}` at `q = 0` for a 1-query environment. -/
private example :
    let np2 := reactiveRandComposeRealNetPort 2 (reactiveSFEOfBCBitOTNetPort 2)
    let Zq : Environment 2 ReactiveSFEInput (SFEOutput (List Bool)) _ _ := fun _ _ =>
      (fun _ => true) <$> queryParty 0 (.query 0)
    (reactiveRandOfBCBitOTCallSource 2 np2).tester 0 0 (dummyAdversary 2 _ _) {0} Zq
      (fun _ => pure []) ∧
    (reactiveRandOfBCBitOTCallSource 2 np2).tester 0 1 (dummyAdversary 2 _ _) {1} Zq
      (fun _ => pure []) ∧
    ¬ (reactiveRandOfBCBitOTCallSource 2 np2).tester 0 0 (dummyAdversary 2 _ _) {1} Zq
      (fun _ => pure []) := by
  intro np2 Zq
  refine ⟨.inl (by decide), .inr fun _ _ =>
    (absorbAdversary_dummy (C := {1}) (Z := Zq)).symm ▸
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _), ?_⟩
  rintro (hd | hq)
  · exact absurd (hd 0 1 (by decide) (by decide)) (by decide)
  · have h0 := hq [] (by simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff])
    rw [absorbAdversary_dummy] at h0
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
      ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)

/-- Non-vacuous quantitative bound `< 2⁻¹` at `n = 3, κ = 64, Cset = ∅`. -/
private example (Z : Environment 3 ReactiveSFEInput (SFEOutput (List Bool))
    (RoutedNetQ 3 ReactiveSFEInput (ReactiveRandComposeNetQ 3 (Unit ⊕ AuthGMWOfBCBitOTRealQ 3)))
    (RoutedNetR (SFEOutput (List Bool))
      (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR 3)))) (z : List Bool) :
    let cfg : ReactiveSFEParams := ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1⟩
    let F3 : ℕ × List Bool → List Bool := fun p => List.replicate 3 (p.2.getD 0 false)
    let C3 : ReactiveSFECircuitFamily 3 (reactiveRandDetCfg cfg (fun _ => 1)) := fun _ =>
      ⟨.empty, fun _ => .input ⟨0, Nat.succ_pos _⟩⟩
    advantage (reactiveRandProtocolOfBCBitOT 3 cfg (fun _ => 1) C3)
      (fReactiveRandSFE 3 cfg (fun _ => 1) F3).toProtocol (dummyAdversary 3 _ _)
      (compSim (reactiveRandSimOfBCBitOT 3 cfg (fun _ => 1) C3) (dummyAdversary 3 _ _))
      ∅ Z 64 z < 2⁻¹ := by
  intro cfg F3 C3
  refine (advantage_reactiveRandOfBCBitOT_compSim_le_of_empty 3 cfg _ C3 _ 64
    (fun _ j => by fin_cases j <;> rfl) Z z).trans_lt ?_
  have hp : (pairList 3).length = 3 := by decide
  simp only [authGMWPairCap, mpGMWPairStride, mulExtCap, mulSlotStride, mulCheckReps, mulOTLen,
    pairCount, hp]
  rw [reactiveSFECap, reactiveSFECodeStride_eq]
  simp only [reactiveRandDetCfg, cfg, C3]
  norm_num

/-- Echo-doubling separation: `(dynDoublingAdv, dynFeedbackEnv)` at `Cset = ∅` is admitted by both
uncapped `reactiveRandOfBCBitOTSource` and `reactiveRandOfBCBitOTCallSource`, yet fails
`HasPolyRequestCost`, `reactiveRandComposeExecCutSource`, real `ExecCap`,
`reactiveRandExecCutTarget`, and any `Computational.Witness` from the uncapped source into
`reactiveRandExecCutTarget`. -/
private example (n : ℕ) [NeZero n] (cfg : ReactiveSFEParams) (wRand : ℕ → ℕ)
    (C : ReactiveSFECircuitFamily n (reactiveRandDetCfg cfg wRand))
    (F : ℕ × List Bool → List Bool) :
    let pp := reactiveSFEPartyPort n
    let net := reactiveSFEOfBCBitOTNetPort n
    let src := reactiveRandOfBCBitOTSource n dynEchoBitsPort
    let tgt := reactiveRandExecCutTarget n cfg wRand F dynEchoBitsPort
    let π := reactiveRandProtocolOfBCBitOT n cfg wRand C
    let A := dynDoublingAdv n
      (RoutedNetQ n ReactiveSFEInput (ReactiveRandComposeNetQ n (Unit ⊕ AuthGMWOfBCBitOTRealQ n)))
      (RoutedNetR (SFEOutput (List Bool))
        (ReactiveRandComposeNetR (Unit ⊕ AuthGMWOfBCBitOTRealR n)))
    let Z := dynFeedbackEnv n ReactiveSFEInput (SFEOutput (List Bool))
    let S := compSim (reactiveRandSimOfBCBitOT n cfg wRand C) A
    src.Eligible dynEchoBitsPort A ∧ src.Tests pp dynEchoBitsPort A ∅ Z ∧
    (reactiveRandOfBCBitOTCallSource n dynEchoBitsPort).tester 0 0 A ∅ Z (fun _ => pure []) ∧
    ¬ HasPolyRequestCost pp dynEchoBitsPort Z ∧
    ¬ (reactiveRandComposeExecCutSource n net dynEchoBitsPort).Tests pp dynEchoBitsPort A ∅ Z ∧
    ¬ Computational.ExecCap pp (reactiveRandComposeNetPort n net) dynEchoBitsPort π A ∅ Z ∧
    ¬ tgt.Tests pp dynEchoBitsPort S ∅ Z ∧
    ¬ Nonempty (Computational.Witness pp dynEchoBitsPort src tgt π
        (fReactiveRandSFE n cfg wRand F).toProtocol A S) := by
  intro pp net src tgt π A Z S
  have hA := dynDoublingAdv_isPPT n (reactiveRandComposeRealNetPort n net)
  have hnoA := not_adversaryCap_dynFeedbackEnv pp (reactiveRandComposeRealNetPort n net)
    (T := A) ∅ fun _ _ _ => ⟨_, rfl⟩
  have hnoS := not_adversaryCap_dynFeedbackEnv pp (reactiveSFEIdealNetPort n)
    (T := S) ∅ fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩
  have hnoC : ¬ HasPolyRequestCost pp dynEchoBitsPort Z :=
    fun hc => hnoA ((hA.liftAdversary (party := pp)).replyCapOn_of_cost ∅ Z hc)
  have hT : src.Tests pp dynEchoBitsPort A ∅ Z :=
    ⟨dynFeedbackEnv_isPPT pp, .inl fun _ _ _ h => nomatch h⟩
  exact ⟨⟨hA, dynDoublingAdv_steady n _⟩, hT, (.inl fun _ _ _ h => nomatch h), hnoC,
    fun ⟨_, hc⟩ => hnoC hc, fun ⟨hc, _⟩ => hnoA hc, fun ⟨_, hc, _⟩ => hnoS hc,
    fun ⟨w⟩ => match w.carry ∅ Z hT with | ⟨_, hc, _⟩ => hnoS hc⟩

end Cslib.Crypto.Protocols.UC

end
