/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfEUFCMA
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionExecCut.Separations
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Secure Evaluation from EUF-CMA Signatures and Bit OT

Library-original synchronous-barrier intermediate step in the static-corruption, uniform strict-PPT
word-port UC model (background context: `#1212`, `#5285`, and `#10521`; no external source endpoint
is claimed). It falls short of unrestricted `Computational.Realizes`,
`Computational.BoundedEmulation`, `Computational.ConcreteEmulates`, a PKI-free,
point-to-point-channel, or OT-only realization, and interactive Turing machine UC [Canetti2020].
For fixed `n ≥ 1`, this module lifts the signature-based uniform circuit-family protocol
`maliciousGMWCircuitFamilyProtocolOfEUFCMA` directly to arbitrary deterministic polynomial-time
multiparty functions `fsfePolyTime n wIn wOut F`.

Given `S : WordSignatureScheme` satisfying `WordSignatureScheme.EUFCMA` and a deterministic
polynomial-time `F : ℕ × List Bool → List Bool` (with unary-computable input and output widths
`wIn`, `wOut`, both allowed to grow with `κ`), `F` is compiled once via
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` into a single uniform Boolean circuit family `C`
before selecting the corruption threshold `t`, control port, adversary, corruption set, environment,
or auxiliary-input sampler. (The proof compiles `C` from `n`, `wIn`, `wOut`, and `F` alone, without
inspecting `S`.) Neither `fAuthGMWWord`, nor ideal broadcast `fMultiBCWord`, nor either shared
broadcast transcript (`AuthGMWWordState.HybridState.pub` or `MultiHComHybridWordState.pub`), nor
ideal synchronous signatures `DolevStrong.fMultiSyncSigWord`, nor any ideal commitment or
multiplication-OT hybrid (`fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`,
`fMulOTWord`) remains. The only remaining ideal subroutines are two separate local instances of
`fMultiSyncNet` (with per-session round-`0` key registration) and local bidirectional 1-out-of-2 bit
OT `fot Bool`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_maliciousGMWOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma`: for fixed `n ≥ 1`
  (`NeZero n`) and any `WordSignatureScheme` `S` satisfying `WordSignatureScheme.EUFCMA`, compiles
  any deterministic polynomial-time `F` with unary-computable `wIn`, `wOut` once to a uniform
  circuit family `C` computing the output bits of `F` (padded with `false` or truncated to
  `n * wOut κ`), with negligible ideal-broadcast statistical error `authGMWOfBCBitOTErr` at
  `gmwCircuitFamilyCap` and `maliciousGMWCircuitFamilyComposeCalls` evaluated at `2 * q κ` for every
  polynomially bounded call schedule `q`, such that for every fixed threshold `t : ℕ`,
  `maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C` and
  `maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C` (written `D` below):
  (a) are uniform strict PPT (with implicit polynomial bounds quantified per fixed `t`);
  (b) satisfy both concrete pointwise two-forger bounds against `fsfePolyTime n wIn wOut F` for
  every (possibly unbounded) adversary, environment, `κ`, `z`, and static corruption set with
  `Cset.card ≤ t ∨ Cset = Finset.univ` (the call-free bound adding `authGMWEufCmaErr` to the
  remaining `maliciousGMWCircuitFamilyProtocolOfBCBitOT` advantage against `fsfePolyTime`, and the
  external-call-bounded form replacing that remainder by the statistical error at `2 * q` whenever
  `absorbAdversary Cset A Z κ z` satisfies `ProbOracleComp.IsQueryBounded` with bound `q`, with
  private coins uncharged);
  (c) admit a direct `dummyAdversary` `Computational.Witness` (with simulator `D` itself, not
  wrapped in `compSim`) into `Computational.Profile.execCut` of `fsfePolyTime n wIn wOut F`;
  (d) emulate `fsfePolyTime n wIn wOut F` over every control port from
  `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource` into `Computational.Profile.execCut` of
  `fsfePolyTime n wIn wOut F`, both as `Computational.EmulatesOn` (which existentially quantifies
  the simulator after `A`) and as an explicit `Computational.Witness` pinning `compSim D A` for
  every eligible adversary `A`; and
  (e) satisfy both real-side and ideal-side `Computational.ExecCap` (without `Environment.IsPPT`)
  and, assuming `Environment.IsPPT`, uniform strict-PPT untruncated real and ideal `IsPPT` output
  laws, for every strict-PPT `AdversaryRequestCostBounded` adversary, every static corruption set
  (including above threshold), and every `HasPolyRequestCost` environment (dropping
  `SteadyAdversaryAdmissible` and any external-call bound).

Only the `dummyAdversary` witness, explicit `compSim` witness, and `Computational.EmulatesOn`
conjuncts use `WordSignatureScheme.EUFCMA`. No separate pointwise or assumption-free wrapper
theorems are exported here: without `WordSignatureScheme.EUFCMA`, compilation, strict PPT,
statistical-error negligibility, the pointwise two-forger bounds (for all `n : ℕ`, including
`n = 0`), real-side `Computational.ExecCap`, and both closed `IsPPT` output laws follow directly
from `exists_circuitFamily_eval_exec_eq_fsfePolyTime` and `MaliciousGMWCircuitFamilyOfEUFCMA`
(and ideal-side `Computational.ExecCap` follows from `Computational.adversaryCap_compSim_of_cost`,
`Computational.protocolCap_of_eval_exec_eq`, and `fsfeCircuitFamily_replyCap`). Likewise, no
strictly weaker uncapped-target witness or emulation companion is exported, because
`maliciousGMWCircuitFamilyOfEUFCMAThresholdSource` already imposes `HasPolyRequestCost`.

## Inline boundary witnesses

Private examples at the end of the module verify:

* Zero-party boundary (`n = 0`, no `NeZero 0`): exact zero advantage against `fsfePolyTime` for
  every signature scheme, threshold, corruption set, adversary, and environment, since every
  `Finset (Fin 0)` is `Finset.univ` (`0 - 0 = 0`) and `pairCount 0 = 0`.
* Single-party boundary (`n = 1`): exact zero advantage at `Finset.univ` for every signature scheme,
  threshold, adversary, and environment (`1 - 1 = 0`, `pairCount 1 = 0`), together with
  `t = 0` threshold coverage of every `Finset (Fin 1)` (both `∅` and `{0}`).
* Closed three-party profile non-vacuity and threshold sharpness (`n = 3`): `dummyAdversary` is
  eligible, a concrete 1-query auxiliary-input-reading strict-PPT environment is admitted at the
  non-downward-closed singleton `{1}` for `t = 1` (and rejected at `t = 0`), `t = 1` excludes
  precisely the three two-party corruption sets, and `t = 2` admits every corruption set.
* Closed assumption-free three-party efficiency (`n = 3`, `t = 1`): using a concrete trivial
  insecure always-accepting `WordSignatureScheme` (not EUF-CMA) and scaling widths on bit-string
  reversal, checks strict PPT of protocol and simulator together with real and ideal
  `Computational.ExecCap` and closed `IsPPT` output laws at the above-threshold set `{0, 1}`.
* Closed assumption-free three-party full-corruption bound (`n = 3`): at `Finset.univ`,
  `authGMWEufCmaErr` vanishes (`3 - 3 = 0`), leaving the call-free committed-AND bound for every
  signature scheme, threshold, adversary, and environment (without claiming exactness for `n ≥ 2`).
* Closed input- and output-width sensitivity: `fsfePolyTime` rejects wrong-length inputs without
  locking the party's slot while accepting exact-width inputs (flipping between `wIn = 1` and
  `wIn = 2`), `polyTimeSFEEval` distinguishes zero width, truncation, and `false`-padding across
  `wOut ∈ {0, 1, 3}`, and a compiled circuit for `wIn = id`, `wOut = (· + 1)` matches both a
  reversed input bit and a `false`-padded tail bit.
* Conditional three-party single-compilation instantiation (`n = 3`, assuming
  `WordSignatureScheme.EUFCMA`): on distinct growing widths `wIn = id`, `wOut = (· + 1)` and
  bit-string reversal, one compiled circuit family `C` simultaneously yields the direct
  `dummyAdversary` witness at `t = 1`, execution-capped emulation at both `t = 1` and `t = 2`, and
  the concrete `2 * q` bound at `t = 1` on `{1}` for `dummyAdversary` and `D`.
* Closed echo-doubling separation (`#10521`, `n = 3`, `t = 1`, reusing `dynEchoBitsPort`,
  `dynDoublingAdv`, `dynFeedbackEnv`, and `not_adversaryCap_dynFeedbackEnv` from
  `DynamicMultiSessionExecCut.Separations`): `Computational.Profile.all` admits
  `(dynDoublingAdv, dynFeedbackEnv)` and `dynDoublingAdv` remains eligible in
  `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource`, yet for every corruption set both the source
  profile and `Computational.Profile.execCut` of `fsfePolyTime` reject `dynFeedbackEnv` (against
  both `dynDoublingAdv` and `compSim D dynDoublingAdv`).

## Model boundary

Every conclusion holds in this library's constant-party, single-session, static-corruption,
pull-based, adversary-scheduled, monolithic-state, uniform strict-PPT word-port UC model. Neither
`Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
`Computational.ConcreteEmulates` (nor `Computational.ConcreteWitness`), nor a PKI-free,
point-to-point-channel, or OT-only realization, nor equivalence with interactive Turing machine UC
[Canetti2020] is claimed. The `_of_syncBarrier_of_eufCma` suffix records the retained synchronous
barriers and the EUF-CMA assumption; synchronous barriers, local `fMultiSyncNet`, and unrestricted
emulation are not resolved here.

* **Hardness assumption and concrete bounds.** `WordSignatureScheme` bundles strict-PPT key
  generation and signing, deterministic polynomial-time verification, and perfect completeness on
  arbitrary `List Bool` messages. `WordSignatureScheme.EUFCMA` is standard unrestricted-message
  adaptive EUF-CMA against uniform strict oracle-PPT forgers ([BonehShoup2023], v0.6, §13.1, Attack
  Game 13.1 and Definition 13.2, pp. 529–530; [GoldwasserMicaliRivest1988]). The two concrete bounds
  are pointwise two-forger inequalities using `authGMWEufCmaErr` (each `broadcastEufCmaErr` term is
  `n - Cset.card` times the `WordSignatureScheme.eufCmaGame` success probability of an explicit
  `multiSyncSigForger` with round parameter `t + 1` and constant sampler `fun _ => pure z`), not
  `Computational.ConcreteEmulates` statements, and attach no explicit finite-control runtime bounds
  to the two forgers.
* **Deterministic functions and fixed `(n, t)` (`#1212`, `#5285`).** `F` is deterministic, and
  `n ≥ 1` (`NeZero n`; at `n = 0`, no total `WordPort` exists on the empty party port) and `t` are
  fixed constants rather than functions of `κ`. Although `C` is chosen before `t`, the strict-PPT
  certificates are quantified per fixed `t`, and implicit polynomial degrees and constants may grow
  with `n` and `t`. `DolevStrong.multiDSHybrid` omits the two-value relay cap of [DolevStrong1983],
  §4, Theorem 3, so no `O(n²)` communication bound is claimed.
* **Synchronous barriers (`#1212`).** Monolithic synchronous `AuthGMWNetQ.finalizeWire` (direct
  `i ∈ Cset` branching and implicit input-owner relay), `Finset.Nonempty`-gated synchronous
  `AuthGMWNetQ.abort`, and slot-`1` `Finset.Nonempty`-gated synchronous `MultiHComNetQ.abort` remain
  and are not derived from broadcast. In `fsfePolyTime`, `SFEBackdoor.abort` sets abort
  unconditionally while keeping already-delivered outputs.
* **Local ideal hybrids and inline channels (`#1212`).** Two separate local (non-global,
  simulator-emulated, not joint-state-merged) instances of `fMultiSyncNet` remain (beneath outer
  slot `0` and slot `1`'s inner slot `0` via `DolevStrong.multiDSWordProtocolOfEUFCMA` and
  `multiSyncSigProtocol`, each with `t + 1` synchronous rounds, opaque-packet delivery, per-session
  round-`0` first-write-wins rogue-key-capable public-key registration, and an independent
  `n`-party honest key table shared across that instance's sessions; the constant 1-bit payload caps
  `multiBCBitMsgCap` and `multiHComBCMsgCap` are enforced at the honest boundary of
  `multiSyncSigHybrid`, not inside `fMultiSyncNet` itself). Local bidirectional `fot Bool` remains
  in nested dynamic-SID sessions
  beneath each unordered pair `(pair0 e, pair1 e)` (both directions, no OT reversal). Authenticated
  point-to-point channels in `hComHybrid0Word`, `stringOTHybrid`, and `comAndHybridWord` are modeled
  inline, and challenge deliveries of `comAndHybridWord` and `hComMulHybridWord` accept
  adversary-supplied bit lists.
* **Threshold, exactness, adversaries, and environments (`#5293`, `#10521`).** Pointwise bounds,
  witnesses, and emulation require static corruption `Cset.card ≤ t ∨ Cset = Finset.univ` (at
  `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ` covers every subset). Exact zero-advantage
  simulation is not claimed for `n ≥ 2` (even at `Finset.univ`, where `authGMWEufCmaErr` vanishes
  but the committed-AND term remains) nor for `Cset = ∅` at `n ≥ 1`.
  `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource` restricts general adversaries to strict-PPT
  `SteadyAdversaryAdmissible` (`dummyAdversary` is eligible via
  `maliciousGMWCircuitFamilySteadySource_eligible_dummy`) and environments to strict-PPT
  `HasPolyRequestCost` over all reply sequences. The target `Computational.Profile.execCut`
  restricts ideal adversaries only to `Adversary.IsPPT` (no threshold restriction) and admits only
  tests whose untruncated ideal execution satisfies `Computational.ExecCap`. Both `ExecCap` and both
  closed `IsPPT` conjuncts drop `SteadyAdversaryAdmissible`, the threshold, and any call bound (and
  both `ExecCap` conjuncts also drop `Environment.IsPPT`). `Computational.Close` quantifies over
  uniform strict-PPT auxiliary-input samplers rather than non-uniform advice. Both
  `maliciousGMWCircuitFamilyProtocolOfEUFCMA` and `maliciousGMWCircuitFamilySimOfEUFCMA` are
  computable; `authGMWOfEUFCMARealNetPort`, `maliciousGMWCircuitFamilyOfEUFCMARealNetPort`,
  `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource`, `authGMWEufCmaErr`, and `authGMWOfBCBitOTErr`
  are `noncomputable`.

## Why execution equality suffices

`fsfeCircuitFamily` and `fsfePolyTime` may differ on unreachable states that record wrong-length
inputs. Pointwise bounds and closed ideal `IsPPT` rewrite via
`eval_exec_fsfeCircuitFamily_eq_fsfePolyTime` (supplied by
`exists_circuitFamily_eval_exec_eq_fsfePolyTime`), execution-capped witnesses compose with
`witness_fsfeCircuitFamily_fsfePolyTime`, and steadiness-free ideal-side `Computational.ExecCap`
pairs `Computational.adversaryCap_compSim_of_cost` with `Computational.protocolCap_of_eval_exec_eq`
and `fsfeCircuitFamily_replyCap`, transferring reachable reply caps without equating states,
changing the simulator, or imposing a constant bound on `wOut`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663): authenticated broadcast background.
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: EUF-CMA signature background.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §13.1
  (Attack Game 13.1 and Definition 13.2, pp. 529–530) for EUF-CMA, and §23.5.3 for the ideal
  functionality with abort adapted by `fsfePolyTime`.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [O. Goldreich, S. Micali, A. Wigderson,
  *How to Play any Mental Game*][GoldreichMicaliWigderson1987]: multi-party Boolean-circuit
  evaluation background.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-! ### Uniform emulation for deterministic polynomial-time functions -/

/-- Synchronous-barrier intermediate step for `n`-party deterministic polynomial-time SFE from
EUF-CMA signatures and bit OT (background context: `#1212`, `#5285`, and `#10521`; falls short of
`Computational.Realizes`, `Computational.BoundedEmulation`, `Computational.ConcreteEmulates`, a
PKI-free, point-to-point-channel, or OT-only realization, and ITM UC [Canetti2020]). Retains
monolithic synchronous `AuthGMWNetQ.finalizeWire`, `Finset.Nonempty`-gated `AuthGMWNetQ.abort`, and
slot-`1` `Finset.Nonempty`-gated `MultiHComNetQ.abort` over two separate local `fMultiSyncNet`
instances (per-session round-`0` first-write-wins rogue-key-capable key registration, independent
honest key tables, 1-bit payload caps `multiBCBitMsgCap` and `multiHComBCMsgCap` enforced at the
honest boundary of `multiSyncSigHybrid`) and local bidirectional `fot Bool` with inline
authenticated channels, with no
`fAuthGMWWord`, `fMultiBCWord`, shared broadcast transcript, `DolevStrong.fMultiSyncSigWord`,
`fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord`.

For every fixed `n ≥ 1`, any `WordSignatureScheme` `S` satisfying `WordSignatureScheme.EUFCMA`
(used only by items 5 and 6), and every deterministic polynomial-time `F` with unary-computable
widths `wIn`, `wOut`, there is a single uniform polynomial-time Boolean circuit family `C` (chosen
before `t`, the control port, adversary, corruption set, environment, and auxiliary-input sampler)
such that:

1. `C` has uniform polynomial-time circuit codes and computes the output bits of `F` (padded with
   `false` or truncated to `n * wOut κ`);
2. the ideal-broadcast statistical error `authGMWOfBCBitOTErr` at `gmwCircuitFamilyCap` and
   `maliciousGMWCircuitFamilyComposeCalls` evaluated at `2 * q κ` (independent of `t`) is negligible
   for every polynomially bounded call schedule `q`;
3. for every fixed `t : ℕ`, `maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C` and
   `maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C` are uniform strict PPT (with implicit
   polynomial bounds allowed to depend on `n` and `t`);
4. for every `t`, unbounded adversary `A`, static corruption set with
   `Cset.card ≤ t ∨ Cset = Finset.univ`, unbounded environment `Z`, `κ`, and `z`, both concrete
   pointwise two-forger bounds hold against `fsfePolyTime n wIn wOut F` (adding `authGMWEufCmaErr`
   to the remaining `maliciousGMWCircuitFamilyProtocolOfBCBitOT` advantage, and to the statistical
   error at `2 * q` whenever `absorbAdversary Cset A Z κ z` makes at most `q` external calls with
   private coins uncharged; no explicit finite-control runtime bounds on the two forgers);
5. for every `t`, `D` directly witnesses `dummyAdversary` from
   `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource` into `Computational.Profile.execCut` of
   `fsfePolyTime n wIn wOut F`;
6. for every `t` and control port `ctl`, the protocol satisfies `Computational.EmulatesOn` (which
   quantifies the simulator after `A`) and, for every eligible `SteadyAdversaryAdmissible` adversary
   `A` (`#5293`), an explicit `Computational.Witness` with simulator `compSim D A`, from
   `maliciousGMWCircuitFamilyOfEUFCMAThresholdSource` (`HasPolyRequestCost` environments `#10521`,
   `Cset.card ≤ t ∨ Cset = Finset.univ`) into `Computational.Profile.execCut` of
   `fsfePolyTime n wIn wOut F`; and
7. for every `t`, `ctl`, strict-PPT `AdversaryRequestCostBounded` adversary `A`, arbitrary static
   corruption set `Cset` (including above threshold), and `HasPolyRequestCost` environment `Z` (no
   `SteadyAdversaryAdmissible` or call bound), both the real execution (with `A`) and the ideal
   execution (with `compSim D A`) satisfy `Computational.ExecCap` (without `Environment.IsPPT`),
   and when `Environment.IsPPT` also holds, both untruncated executions have uniform strict-PPT
   `IsPPT` output laws. -/
theorem exists_maliciousGMWOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
    {S : WordSignatureScheme} (n : ℕ) [NeZero n] (eufCma : S.EUFCMA)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
      let protoNet := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
        (authGMWOfEUFCMARealNetPort n)
      let statErr := fun κ q => authGMWOfBCBitOTErr n (gmwCircuitFamilyCap n wIn wOut C) κ
        (maliciousGMWCircuitFamilyComposeCalls n wIn wOut C κ (2 * q))
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false) ∧
      (∀ q, PolynomiallyBounded q → Negligible fun κ => statErr κ (q κ)) ∧
      ∀ t : ℕ,
        let π := maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C
        let D := maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C
        π.IsPPT (sfeFamilyPartyPort n) protoNet ∧
        D.IsPPT (sfeFamilyIdealNetPort n) net ∧
        (∀ {Q R : Type}
          (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
            (Unit ⊕ AuthGMWOfEUFCMARealQ n) (Unit ⊕ AuthGMWOfEUFCMARealR n) Q R)
          {Cset : Finset (Fin n)}, Cset.card ≤ t ∨ Cset = Finset.univ →
          ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
            (κ : ℕ) (z : List Bool),
            let B := compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S n t wIn wOut C) A
            let sigErr := authGMWEufCmaErr S t (gmwCircuitFamilyCap n wIn wOut C) Cset
              (absorbHybrid Cset (maliciousGMWCircuitFamilyHybrid n wIn wOut C)
                (absorbAdversary Cset A Z)) κ z
            advantage π ideal A (compSim D A) Cset Z κ z ≤
              sigErr + advantage (maliciousGMWCircuitFamilyProtocolOfBCBitOT n wIn wOut C)
                ideal B (compSim (maliciousGMWCircuitFamilySimOfBCBitOT n wIn wOut C) B)
                Cset Z κ z ∧
            ∀ q : ℕ, ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
              advantage π ideal A (compSim D A) Cset Z κ z ≤ sigErr + statErr κ q) ∧
        Computational.Witness (sfeFamilyPartyPort n) net
          (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t net)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
          π ideal (dummyAdversary n _ _) D ∧
        ∀ {Q R : Type} (ctl : WordPort Q R),
          let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl
          let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
          Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
          (∀ A, src.Eligible ctl A →
            Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A)) ∧
          ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
            ∀ Cset Z, HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
              Computational.ExecCap (sfeFamilyPartyPort n) protoNet ctl π A Cset Z ∧
              Computational.ExecCap (sfeFamilyPartyPort n) (sfeBackPort n) ctl
                ideal (compSim D A) Cset Z ∧
              (Z.IsPPT (sfeFamilyPartyPort n) ctl →
                IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
                IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z)) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hcap := polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode
  refine ⟨C, hcode, hC, fun _ hq => negligible_authGMWOfBCBitOTErr n hcap
    (polynomiallyBounded_maliciousGMWCircuitFamilyComposeCalls n C hcap
      ((PolynomiallyBounded.const 2).mul hq)), fun t => ?_⟩
  let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort n
  have hD := maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S n t C hwIn hcode
  have hdw := maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma (t := t)
    n C hwIn hcode net eufCma
    (maliciousGMWCircuitFamilySteadySource_eligible_dummy n (authGMWOfEUFCMARealNetPort n))
  have hdummy : Computational.Witness (sfeFamilyPartyPort n) net
      (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t net)
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C net)
      (maliciousGMWCircuitFamilyProtocolOfEUFCMA S n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfEUFCMA S n t wIn wOut C) :=
    ⟨⟨hD, trivial⟩, fun Cset _ ⟨hZ, hZcost, _⟩ => ⟨hZ, execCap_fsfeCircuitFamily_of_cost n C
        hwOut.polynomiallyBounded hD Cset hZcost⟩,
      fun Cset Z hZ => (hdw.close Cset Z hZ).trans
        (Computational.Close.of_eval_eq fun _ _ => by rw [exec_compSim, absorbAdversary_dummy])⟩
  refine ⟨maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S n t C hwIn hcode, hD,
    fun {_ _} A {_} hCset Z κ z => ⟨?_, fun q hq => ?_⟩,
    hdummy.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hD), fun {_ _} ctl => ?_⟩
  · simpa only [advantage, hexec] using
      advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add S t hCset C A Z κ z
  · simpa only [advantage, hexec] using
      advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma S t hCset C A Z κ z hq
  · have hwit (A)
        (hA : (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource n t ctl).Eligible ctl A) :=
      let w := maliciousGMWCircuitFamilyOfEUFCMA_execCut_witness_of_syncBarrier_of_eufCma
        n C hwIn hcode ctl eufCma hA
      w.trans (witness_fsfeCircuitFamily_fsfePolyTime hC w.eligible.1)
    exact ⟨fun A hA => ⟨_, hwit A hA⟩, hwit, fun A hA hAcost Cset Z hZcost =>
      ⟨execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost S n t C hwIn hcode
          hA hAcost Cset hZcost,
        ⟨Computational.adversaryCap_compSim_of_cost (sfeFamilyPartyPort n) net
            (sfeFamilyIdealNetPort n) ctl hD hA hAcost Cset Z hZcost,
          Computational.protocolCap_of_eval_exec_eq (fun Z' κ => (hexec _ Cset Z' κ []).symm)
            (fsfeCircuitFamily_replyCap n C hwOut.polynomiallyBounded Cset _)⟩,
        fun hZ =>
          ⟨isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost S n t C hwIn hcode
              hA hAcost Cset hZ hZcost,
            (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost S n t C hwIn hcode
              hA hAcost Cset hZ hZcost).congr (hexec _ Cset Z)⟩⟩⟩

/-! ### Inline boundary and echo-doubling separation witnesses -/

-- Zero-party boundary (`n = 0`, no `NeZero 0`, no EUF-CMA): every corruption set is `Finset.univ`,
-- so both `authGMWEufCmaErr` and the remaining broadcast-layer gap vanish.
private example :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (0 * 1) (0 * 1),
      ∀ (S : WordSignatureScheme) (t : ℕ) {Q R : Type}
        (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (Unit ⊕ AuthGMWOfEUFCMARealQ 0) (Unit ⊕ AuthGMWOfEUFCMARealR 0) Q R)
        (Cset : Finset (Fin 0))
        (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
        (κ : ℕ) (z : List Bool),
        advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 0 t (fun _ => 1) (fun _ => 1) C)
          (fsfePolyTime 0 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol A
          (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 0 t (fun _ => 1) (fun _ => 1) C) A)
          Cset Z κ z = 0 := by
  obtain ⟨C, -, -, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 0
    (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
    (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  refine ⟨C, fun S t {_ _} A Cset Z κ z => ?_⟩
  rw [advantage, ← hexec, ← advantage]
  refine nonpos_iff_eq_zero.mp ((advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr (Subsingleton.elim Cset Finset.univ)) C A Z κ z).trans_eq ?_)
  rw [advantage, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one (Nat.zero_le 1)]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

-- Single-party boundary (`n = 1`, no EUF-CMA): zero advantage at `Finset.univ` (`1 - 1 = 0`,
-- `pairCount 1 = 0`), and `t = 0` already admits every `Finset (Fin 1)` (`∅` and `{0}`).
private example :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (1 * 1) (1 * 1),
      (∀ (Cset : Finset (Fin 1)), Cset.card ≤ 0 ∨ Cset = Finset.univ) ∧
      ∀ (S : WordSignatureScheme) (t : ℕ) {Q R : Type}
        (A : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (Unit ⊕ AuthGMWOfEUFCMARealQ 1) (Unit ⊕ AuthGMWOfEUFCMARealR 1) Q R)
        (Z : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
        (κ : ℕ) (z : List Bool),
        advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 1 t (fun _ => 1) (fun _ => 1) C)
          (fsfePolyTime 1 (fun _ => 1) (fun _ => 1) Prod.snd).toProtocol A
          (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 1 t (fun _ => 1) (fun _ => 1) C) A)
          Finset.univ Z κ z = 0 := by
  obtain ⟨C, -, -, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 1
    (wIn := fun _ => 1) (wOut := fun _ => 1) (F := Prod.snd)
    (.const 1) (.const 1) (ComputableInPolyTime.snd encUnary encBits)
  refine ⟨C, DolevStrong.card_le_pred_or_eq_univ, fun S t {_ _} A Z κ z => ?_⟩
  rw [advantage, ← hexec, ← advantage]
  refine nonpos_iff_eq_zero.mp ((advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr rfl) C A Z κ z).trans_eq ?_)
  rw [advantage, eval_exec_maliciousGMWCircuitFamilyOfBCBitOT_eq_of_le_one le_rfl]
  simp [authGMWEufCmaErr, broadcastEufCmaErr]

-- Closed `n = 3` profile non-vacuity and threshold sharpness (`t = 0, 1, 2`) with a 1-query,
-- auxiliary-input-reading strict-PPT environment at the non-downward-closed singleton `{1}`.
private example :
    let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let src (t : ℕ) := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 t net
    let Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) _ _ := fun _ z =>
      (fun r => r.isSome != decide (z = [])) <$> queryParty 0 .query
    (¬ ∀ i j : Fin 3, i < j → j ∈ ({1} : Finset (Fin 3)) → i ∈ ({1} : Finset (Fin 3))) ∧
      (src 1).Eligible net (dummyAdversary 3 _ _) ∧
      ¬ (src 0).Tests (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) {1} Z ∧
      (src 1).Tests (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) {1} Z ∧
      (∀ Cset : Finset (Fin 3), (src 1).Tests (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _)
        Cset Z ↔ Cset ≠ {0, 1} ∧ Cset ≠ {0, 2} ∧ Cset ≠ {1, 2}) ∧
      ∀ Cset : Finset (Fin 3),
        (src 2).Tests (sfeFamilyPartyPort 3) net (dummyAdversary 3 _ _) Cset Z := by
  intro net src Z
  let q0 : Fin 3 × SFEInput (List Bool) := (0, .query)
  have hcost : HasPolyRequestCost (sfeFamilyPartyPort 3) net Z :=
    ⟨fun _ => ((sfeFamilyPartyPort 3).query q0).length + 1, .const _, fun _ _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query (Sum.inr (Sum.inl q0)))⟩
  have hZ : Z.IsPPT (sfeFamilyPartyPort 3) net := by
    have hq := IsOraclePPTOn.query_take (Operation := Unit ⊕ Unit) (Sum.inl ())
      (ComputableInPolyTime.const (encIn := encEnvParam) ((sfeFamilyPartyPort 3).query q0))
      (by fun_prop : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary)
    have hdec := (sfeFamilyPartyPort 3).replyDecoder.computableInPolyTime
    exact (hq.map_with (f := fun (e : EnvParam) u =>
        ((sfeFamilyPartyPort 3).replyDecoder.decode u).isSome != decide (e.aux = []))
      (by realize_ppt)).of_eq fun _ => rfl
  refine ⟨by decide, maliciousGMWCircuitFamilySteadySource_eligible_dummy 3 _,
    fun ⟨_, _, h⟩ => absurd h (by decide), ⟨hZ, hcost, .inl (by decide)⟩,
    fun Cset => (and_iff_right hZ).trans ((and_iff_right hcost).trans ?_),
    fun Cset => ⟨hZ, hcost, DolevStrong.card_le_pred_or_eq_univ Cset⟩⟩
  change Cset.card ≤ 1 ∨ Cset = Finset.univ ↔ _
  revert Cset
  decide

-- Closed assumption-free `n = 3, t = 1` witness using an insecure always-accepting
-- `WordSignatureScheme` (not EUF-CMA): protocol/simulator strict PPT, plus above-threshold `{0, 1}`
-- real/ideal `ExecCap` and closed `IsPPT` output laws on scaling widths and bit-string reversal.
private example :
    let S : WordSignatureScheme := ⟨fun _ => pure ([], []), fun _ _ => pure [], fun _ _ _ => true,
      (ComputableInPolyTime.const ([], [])).isPPTOn, (ComputableInPolyTime.const []).isPPTOn,
      .const true, fun _ _ _ _ _ _ _ => rfl⟩
    let ideal := (fsfePolyTime 3 id id fun p => p.2.reverse).toProtocol
    let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let pnet := (WordPort.ofDecoder Decoder.unit Decoder.unit).sum (authGMWOfEUFCMARealNetPort 3)
    let Z0 : Environment 3 _ _ _ _ := fun _ _ => pure true
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * κ),
      let π := maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 id id C
      let D := maliciousGMWCircuitFamilySimOfEUFCMA S 3 1 id id C
      π.IsPPT (sfeFamilyPartyPort 3) pnet ∧ D.IsPPT (sfeFamilyIdealNetPort 3) net ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) pnet net π (dummyAdversary 3 _ _) {0, 1} Z0 ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal
        (compSim D (dummyAdversary 3 _ _)) {0, 1} Z0 ∧
      IsPPT encBool (fun κ z => exec π (dummyAdversary 3 _ _) {0, 1} Z0 κ z) ∧
      IsPPT encBool (fun κ z => exec ideal (compSim D (dummyAdversary 3 _ _)) {0, 1} Z0 κ z) := by
  intro S ideal net pnet Z0
  obtain ⟨C, hcode, -, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 3 (wIn := id)
    (wOut := id) .id' .id' (ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits))
  have hA := Adversary.isPPT_dummyAdversary 3 net
  have hAc := (steadyAdversaryAdmissible_dummy 3 net).requestCostBounded
  have hD := maliciousGMWCircuitFamilySimOfEUFCMA_isPPT S 3 1 C .id' hcode
  have hZc : HasPolyRequestCost (sfeFamilyPartyPort 3) net Z0 := ⟨_, .const 0, fun _ _ => .pure _ 0⟩
  have hZp : Z0.IsPPT (sfeFamilyPartyPort 3) net := (ComputableInPolyTime.const true).isOraclePPTOn
  refine ⟨C, maliciousGMWCircuitFamilyProtocolOfEUFCMA_isPPT S 3 1 C .id' hcode, hD,
    execCap_maliciousGMWCircuitFamilyProtocolOfEUFCMA_of_cost S 3 1 C .id' hcode hA hAc {0, 1} hZc,
    ⟨Computational.adversaryCap_compSim_of_cost _ net _ net hD hA hAc _ Z0 hZc,
      Computational.protocolCap_of_eval_exec_eq (fun Z' κ => (hexec _ {0, 1} Z' κ []).symm)
        (fsfeCircuitFamily_replyCap 3 C ComputableInPolyTime.id'.polynomiallyBounded {0, 1} _)⟩,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost S 3 1 C .id' hcode hA hAc _ hZp hZc,
    (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfEUFCMA_of_cost S 3 1 C .id' hcode
      hA hAc {0, 1} hZp hZc).congr (hexec _ {0, 1} Z0)⟩

-- Closed assumption-free `n = 3` full-corruption bound: `authGMWEufCmaErr` vanishes at
-- `Finset.univ` (`3 - 3 = 0`), leaving the call-free committed-AND bound (exactness not claimed).
private example :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * κ),
      ∀ (S : WordSignatureScheme) (t : ℕ) {Q R : Type}
        (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (Unit ⊕ AuthGMWOfEUFCMARealQ 3) (Unit ⊕ AuthGMWOfEUFCMARealR 3) Q R)
        (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R)
        (κ : ℕ) (z : List Bool),
        advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 t id id C)
            (fsfePolyTime 3 id id fun p => p.2.reverse).toProtocol A
            (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 3 t id id C) A) Finset.univ Z κ z ≤
          (pairCount 3 : ℝ≥0) *
            ((mulExtCap (authGMWPairCap (gmwCircuitFamilyCap 3 id id C)) κ : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ κ) := by
  obtain ⟨C, -, -, hexec⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 3 (wIn := id)
    (wOut := id) (F := fun p => p.2.reverse) .id' .id'
    (ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits))
  refine ⟨C, fun S t {_ _} A Z κ z => ?_⟩
  rw [advantage, ← hexec, ← advantage]
  refine (advantage_maliciousGMWCircuitFamilyOfEUFCMA_compSim_le_eufCma_add
    S t (.inr rfl) C A Z κ z).trans ?_
  have h2 := advantage_maliciousGMWCircuitFamilyOfBCBitOT_compSim_le_of_empty_or_univ 3 id id C
    (compSim (maliciousGMWCircuitFamilyBroadcastSimOfEUFCMA S 3 t id id C) A) (.inr rfl) Z κ z
  simpa [authGMWEufCmaErr, broadcastEufCmaErr] using h2

-- Closed `wIn`/`wOut` sensitivity: `fsfePolyTime` rejects wrong-length inputs without locking the
-- slot (flipping between `wIn = 1` and `wIn = 2`), `polyTimeSFEEval` separates zero width,
-- truncation, and `false`-padding, and a compiled circuit for `wIn = id`, `wOut = (· + 1)` matches
-- both a reversed input bit and a padded tail bit at `κ = 1`.
private example :
    let s0 : SFEFamilyState 2 := { secParam := 2 }
    let x : Fin 2 → List Bool := ![[true, false], [true, true]]
    let f (w : ℕ) := fsfePolyTime 2 (fun _ => w) (fun _ => 1) Prod.snd
    (f 2).onInput 0 (.input [true]) s0 = pure (none, s0) ∧
      (f 1).onInput 0 (.input [true]) s0 = pure (none,
        { s0 with sfe := { inputs := Function.update s0.sfe.inputs 0 (some [true]) } }) ∧
      (f 2).onInput 0 (.input [true, false]) s0 = pure (none,
        { s0 with sfe := { inputs := Function.update s0.sfe.inputs 0 (some [true, false]) } }) ∧
      polyTimeSFEEval 2 0 List.reverse x 0 = [] ∧
      polyTimeSFEEval 2 1 List.reverse x 1 = [true] ∧
      polyTimeSFEEval 2 3 List.reverse x 1 = [true, false, false] ∧
      ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * κ) (2 * (κ + 1)),
        (C 1).eval Boolean.interpretation ![false, true] ⟨0, by omega⟩ = true ∧
        (C 1).eval Boolean.interpretation ![false, true] ⟨3, by omega⟩ = false := by
  obtain ⟨C, -, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2
    (wIn := id) (wOut := fun κ => κ + 1) (F := fun p => p.2.reverse)
    .id' (by realize_ppt) (ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits))
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, C, ?_, ?_⟩
  · simpa using hC 1 ![false, true] ⟨0, by omega⟩
  · simpa using hC 1 ![false, true] ⟨3, by omega⟩

-- Conditional `n = 3` instantiation of the headline theorem on distinct growing widths `wIn = id`,
-- `wOut = (· + 1)` and bit-string reversal: one compiled `C` serves both `t = 1` and `t = 2`.
private example (S : WordSignatureScheme) (eufCma : S.EUFCMA) :
    let wOut : ℕ → ℕ := fun κ => κ + 1
    let ideal := (fsfePolyTime 3 id wOut fun p => p.2.reverse).toProtocol
    let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3) net ideal
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (3 * κ) (3 * wOut κ),
      Computational.Witness (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 net) tgt
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 id wOut C) ideal
        (dummyAdversary 3 _ _) (maliciousGMWCircuitFamilySimOfEUFCMA S 3 1 id wOut C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 net) tgt
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 id wOut C) ideal ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 3) net
        (maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 2 net) tgt
        (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 2 id wOut C) ideal ∧
      ∀ Z κ q z, ProbOracleComp.IsQueryBounded (Z κ z) q →
        advantage (maliciousGMWCircuitFamilyProtocolOfEUFCMA S 3 1 id wOut C) ideal
            (dummyAdversary 3 _ _) (maliciousGMWCircuitFamilySimOfEUFCMA S 3 1 id wOut C)
            {1} Z κ z ≤
          authGMWEufCmaErr S 1 (gmwCircuitFamilyCap 3 id wOut C) {1}
            (absorbHybrid {1} (maliciousGMWCircuitFamilyHybrid 3 id wOut C) Z) κ z +
          authGMWOfBCBitOTErr 3 (gmwCircuitFamilyCap 3 id wOut C) κ
            (maliciousGMWCircuitFamilyComposeCalls 3 id wOut C κ (2 * q)) := by
  obtain ⟨C, -, -, -, ht⟩ :=
    exists_maliciousGMWOfEUFCMA_emulatesOn_fsfePolyTime_of_syncBarrier_of_eufCma
      (wIn := id) (wOut := fun κ => κ + 1) (F := fun p => p.2.reverse) 3 eufCma
      .id' (by realize_ppt) (ComputableInPolyTime.bitsReverse.comp (.snd encUnary encBits))
  obtain ⟨-, -, hbd1, hd1, hctl1⟩ := ht 1
  obtain ⟨-, -, -, -, hctl2⟩ := ht 2
  refine ⟨C, hd1, (hctl1 _).1, (hctl2 _).1, fun Z κ q z hq => ?_⟩
  obtain ⟨-, hqbd⟩ := hbd1 (dummyAdversary 3 _ _) (Cset := {1}) (.inl (by decide)) Z κ z
  simpa only [advantage_compSim_dummy, absorbAdversary_dummy] using
    hqbd q (by rwa [absorbAdversary_dummy])

-- Closed echo-doubling separation (`#10521`) at `n = 3, t = 1` (reusing
-- `DynamicMultiSessionExecCut.Separations`): `Profile.all` admits `(dynDoublingAdv,
-- dynFeedbackEnv)` and `dynDoublingAdv` is eligible in the threshold source, yet both the source
-- and `Profile.execCut` of `fsfePolyTime` reject `dynFeedbackEnv` (including under `compSim D A`).
private example :
    let net := maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3
    let src := maliciousGMWCircuitFamilyOfEUFCMAThresholdSource 3 1 dynEchoBitsPort
    let A := dynDoublingAdv 3 _ _
    let Z := dynFeedbackEnv 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (Computational.Profile.all net).Eligible dynEchoBitsPort A ∧
      src.Eligible dynEchoBitsPort A ∧
      ∀ Cset : Finset (Fin 3),
        (Computational.Profile.all net).Tests (sfeFamilyPartyPort 3) dynEchoBitsPort A Cset Z ∧
        ¬ src.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort A Cset Z ∧
        ∀ (S : WordSignatureScheme) (wIn wOut : ℕ → ℕ)
          (C : (κ : ℕ) → Circuit Boolean.signature (3 * wIn κ) (3 * wOut κ))
          (F : ℕ × List Bool → List Bool),
          let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 3) (sfeBackPort 3)
            dynEchoBitsPort (fsfePolyTime 3 wIn wOut F).toProtocol
          ¬ tgt.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort (dynDoublingAdv 3 _ _) Cset Z ∧
          ¬ tgt.Tests (sfeFamilyPartyPort 3) dynEchoBitsPort
              (compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 3 1 wIn wOut C) A) Cset Z := by
  have hA := dynDoublingAdv_isPPT 3 (maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3)
  have hst := dynDoublingAdv_steady 3 (maliciousGMWCircuitFamilyOfEUFCMARealNetPort 3)
  refine ⟨⟨hA, trivial⟩, ⟨hA, hst⟩, fun Cset => ⟨⟨dynFeedbackEnv_isPPT _, trivial⟩,
    fun ⟨_, hcost, _⟩ => not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 3) _ Cset
      (fun _ _ _ => ⟨_, rfl⟩)
      ((hA.liftAdversary (party := sfeFamilyPartyPort 3)).replyCapOn_of_cost Cset _ hcost),
    fun S wIn wOut C _ => ⟨fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv
        (sfeFamilyPartyPort 3) _ Cset (fun _ _ _ => ⟨_, rfl⟩) hc,
      fun ⟨_, hc, _⟩ => not_adversaryCap_dynFeedbackEnv (sfeFamilyPartyPort 3) _
        (T := compSim (maliciousGMWCircuitFamilySimOfEUFCMA S 3 1 wIn wOut C)
          (dynDoublingAdv 3 _ _)) Cset (fun _ _ ⟨⟨⟩, sD⟩ => ⟨(PUnit.unit, sD), rfl⟩) hc⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end
