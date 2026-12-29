/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrongBitOT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT

/-!
# Polynomial-Time Secure Evaluation over Threshold Dolev–Strong and Bit OT

Original intermediate step toward `#1212`, `#5285`, and `#10521`, not an OT-only realization and not
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. For fixed `n ≥ 1` and
threshold `t`, this module lifts the broadcast-free, commitment-free uniform circuit-family protocol
`maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT` directly to arbitrary deterministic
polynomial-time multiparty functions `fsfePolyTime n wIn wOut F`.

The function `F : ℕ × List Bool → List Bool` (with unary-computable input and output widths
`wIn`, `wOut`, both allowed to grow with `κ`) is compiled once via
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` before selecting the control port, adversary,
corruption set, environment, or auxiliary-input sampler. No `fAuthGMWWord`, no ideal broadcast
functionality (`fMultiBCWord`), no shared broadcast transcript (`AuthGMWWordState.HybridState.pub`
or `MultiHComHybridWordState.pub`), and no `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`,
`fHCom2Word`, or `fMulOTWord` remains. By
`eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose`, both
`DolevStrong.multiDSWordProtocol` slots expand into two separate local ideal instances of
`DolevStrong.fMultiSyncSigWord`, and all remaining ideal subroutines are local bidirectional
1-out-of-2 bit OT (`fot Bool`).

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`:
  compiles any deterministic polynomial-time `F` with unary-computable `wIn`, `wOut` to a uniform
  circuit family `C` such that `maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C`
  is uniform strict PPT, has negligible external-call-indexed error
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr` at every polynomially bounded call schedule,
  admits a direct `dummyAdversary` `Computational.Witness` into `Computational.Profile.execCut` of
  `fsfePolyTime n wIn wOut F` (reusing `witness_fsfeCircuitFamily_fsfePolyTime`), emulates
  `fsfePolyTime n wIn wOut F` over every control port in both the uncapped threshold profile
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource` and the execution-capped profile
  `maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource`, satisfies the
  external-call-indexed `Computational.ConcreteWitness` bound (into the uncapped
  `maliciousGMWCircuitFamilyCallTarget`) for every eligible adversary with simulator
  `compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A`, and has strict-PPT
  untruncated real and ideal output laws for every strict-PPT `AdversaryRequestCostBounded`
  adversary, every corruption set (including above threshold), and every strict-PPT
  `HasPolyRequestCost` environment.

## Model boundary

Every conclusion holds in this library's constant-party, single-session, static-corruption,
pull-based, monolithic-state, uniform strict-PPT word-port UC model, with zero computational
hardness assumptions. Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor
an OT-only or point-to-point-channel realization, nor equivalence with interactive Turing machine
UC [Canetti2020] is claimed. The `_of_syncBarrier_of_card_le` suffix marks both the retained
synchronous barriers and the corruption-threshold restriction; `#1212`, `#5285`, `#5293`, and
`#10521` remain open.

* **Deterministic functions and fixed `(n, t)` (`#1212`, `#5285`).** `F` is deterministic, and
  `n ≥ 1` (`[NeZero n]`) and `t` are fixed constants rather than functions of `κ` (at `n = 0`, no
  total `WordPort` exists on the empty party port). Implicit strict-PPT constants can be exponential
  in `n * (t + 2)` via `DolevStrong.dsGrowthConst`, because `DolevStrong.dsHybrid` omits the
  two-value relay cap and per-round deduplication of [DolevStrong1983], §4, Theorem 3; no quadratic
  communication bound is claimed.
* **Synchronous barriers (`#1212`).** Neither `fMultiBCWord` nor either shared broadcast transcript
  remains, and no commitment or multiplication-OT hybrid remains, but monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit input-owner relay),
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort`, and slot-`1` `Finset.Nonempty`-gated
  synchronous `MultiHComNetQ.abort` remain. None of these barriers is derived from Dolev–Strong
  broadcast.
* **Local ideal hybrids and inline channels (`#1212`).** Two separate local (non-global,
  simulator-emulated, not joint-state-merged) instances of `DolevStrong.fMultiSyncSigWord` remain
  (outer slot `0` and slot `1`'s inner slot `0`, each with `t + 1` synchronous rounds and 1-bit
  payload cap `multiBCBitMsgCap` and `multiHComBCMsgCap`), together with local bidirectional
  `fot Bool` in nested dynamic-SID sessions beneath each unordered pair `(pair0 e, pair1 e)` (both
  directions, with no OT reversal). Authenticated point-to-point channels in `hComHybrid0Word`,
  `stringOTHybrid`, and `comAndHybridWord` are modeled inline, and challenge deliveries of
  `comAndHybridWord` and `hComMulHybridWord` accept adversary-supplied bit lists.
* **Threshold, adversaries, and environments (`#5293`, `#10521`).** Emulation, the concrete
  call-indexed witness, and the `dummyAdversary` witness require static corruption sets satisfying
  `Cset.card ≤ t ∨ Cset = Finset.univ` (for `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ`
  covers all corruption sets). All three source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`. When `Cset` is not downward closed, the uncapped asymptotic source
  profile requires a `z`-uniform polynomial external-call bound (`ProbOracleComp.IsQueryBounded`,
  private coins uncharged) on `absorbAdversary Cset A Z`, and the concrete call-indexed source
  profile `maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource` bounds those calls by
  `q` over the sampler's support against the uncapped `maliciousGMWCircuitFamilyCallTarget` (no
  `Computational.ExecCap`). The execution-capped source profile instead requires
  `HasPolyRequestCost` (bounding total request cost over all reply sequences) with no separate
  call-bound clause; at non-downward-closed corruption sets within the threshold, the uncapped and
  execution-capped source profiles are incomparable. The closed untruncated real and ideal
  strict-PPT output laws drop `SteadyAdversaryAdmissible`, the threshold condition, and any call
  bound, requiring only `Adversary.IsPPT`, `AdversaryRequestCostBounded`, `Environment.IsPPT`, and
  `HasPolyRequestCost`. `Computational.Close` quantifies over uniform strict-PPT auxiliary-input
  samplers rather than non-uniform advice.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfePolyTime`.
* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Threshold Dolev–Strong and bit-OT `n`-party step toward `#1212`, `#5285`, and `#10521`** under
the module's model boundary (synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` and slot-`1` `MultiHComNetQ.abort` barriers retained; two separate local ideal
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` with inline
authenticated channels, and no `fMultiBCWord`, shared broadcast transcript, `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord`; fixed `n ≥ 1` and `t`, constants
exponential in `n * (t + 2)`; static corruption `Cset.card ≤ t ∨ Cset = Finset.univ` and
`SteadyAdversaryAdmissible` adversaries `#5293` for the emulation and concrete-witness profiles,
external-call bounds when `Cset` is not downward closed in the uncapped profiles, and
`HasPolyRequestCost` `#10521` with no separate call-bound clause for
`Computational.Profile.execCut`; neither `Computational.Realizes`, `Computational.BoundedEmulation`,
an OT-only realization, nor ITM UC [Canetti2020]; `#1212`, `#5285`, `#5293`, and `#10521` remain
open).

For every fixed `n ≥ 1`, threshold `t`, and deterministic polynomial-time `F` with unary-computable
widths `wIn`, `wOut`, there is a uniform polynomial-time Boolean circuit family `C` such that
`maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C`:

1. is uniform strict PPT;
2. has negligible error `maliciousGMWCircuitFamilyOfDolevStrongBitOTErr` (independent of `t`) at
   every polynomially bounded external-call schedule;
3. is simulated against `dummyAdversary` into `Computational.Profile.execCut` of `fsfePolyTime` by
   `maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C`;
4. emulates `fsfePolyTime n wIn wOut F` over every control port in both the uncapped threshold
   profile and the `Computational.Profile.execCut` threshold profile;
5. meets, for every eligible adversary `A`, the external-call-indexed
   `Computational.ConcreteWitness` bound of item 2 with simulator
   `compSim (maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C) A` (targeting the
   uncapped `maliciousGMWCircuitFamilyCallTarget`); and
6. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary, every corruption set (including above threshold), and
   every strict-PPT `HasPolyRequestCost` environment (neither steadiness, nor the threshold, nor a
   call bound is required). -/
theorem exists_maliciousGMWOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongBitOTRealNetPort n)) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src₀ := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl
        let src := maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n Q R) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource n t ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl) π ideal A (compSim D A)
            (fun _ q => q) (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
      n t C hwIn hcode
  refine ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t C hwIn hcode,
    fun _ hq => negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode) hq,
    hd.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hd.eligible.1), fun ctl => ?_⟩
  have huncap :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
      n t C hwIn hcode ctl
  have hcut :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le
      n t C hwIn hcode ctl
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp huncap,
    hcut.trans (fun _ hS => ⟨_, witness_fsfeCircuitFamily_fsfePolyTime hC hS.1⟩),
    fun _ hA => ?_, fun _ hA hAcost Cset Z hZ hZcost =>
      ⟨isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost n t C hwIn hcode
          hA hAcost Cset hZ hZcost,
        (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost n t C hwIn hcode
          hA hAcost Cset hZ hZcost).congr (hexec _ Cset Z)⟩⟩
  have w :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
      n t C hwIn hcode ctl hA
  simpa only [add_zero] using w.trans
    (Computational.ConcreteWitness.of_eval_eq (Φ := fun _ q => q) w.eligible
      (fun _ _ _ _ _ h => h) (hexec _))

end Cslib.Crypto.Protocols.UC

end
