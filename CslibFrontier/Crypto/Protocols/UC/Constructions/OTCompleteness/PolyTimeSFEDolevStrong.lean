/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT

/-!
# Polynomial-Time Secure Evaluation over Threshold Dolev–Strong

Original intermediate step toward `#1212`, `#5285`, and `#10521`, not an OT-only realization and not
unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. For fixed `n ≥ 1` and
threshold `t`, this module lifts the broadcast-free uniform circuit-family protocol
`maliciousGMWCircuitFamilyProtocolOfDolevStrong` directly to arbitrary deterministic
polynomial-time multiparty functions `fsfePolyTime n wIn wOut F`.

The function `F : ℕ × List Bool → List Bool` (with unary-computable input and output widths
`wIn`, `wOut`, both allowed to grow with `κ`) is compiled once via
`exists_circuitFamily_eval_exec_eq_fsfePolyTime` before selecting the control port, adversary,
corruption set, environment, or auxiliary-input sampler. No ideal broadcast functionality
(`fMultiBCWord`) and no shared broadcast transcript (`AuthGMWWordState.HybridState.pub`) remain:
broadcast runs through slot-`0` `DolevStrong.multiDSWordProtocol`, which expands via
`eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrong_eq_compose` into local ideal
`DolevStrong.fMultiSyncSigWord` alongside slot-`1` `fMultiHComWord` and pairwise `fHComMulWord`.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`:
  compiles any deterministic polynomial-time `F` with unary-computable `wIn`, `wOut` to a uniform
  circuit family `C` such that `maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C` is
  uniform strict PPT, admits a direct `dummyAdversary` `Computational.Witness` into
  `Computational.Profile.execCut` of `fsfePolyTime n wIn wOut F`, emulates
  `fsfePolyTime n wIn wOut F` over every control port in both the uncapped threshold profile
  `maliciousGMWCircuitFamilyOfDolevStrongThresholdSource` and the execution-capped profile
  `maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource` (reusing
  `witness_fsfeCircuitFamily_fsfePolyTime`), and has strict-PPT untruncated real and ideal output
  laws for every strict-PPT `AdversaryRequestCostBounded` adversary, every corruption set (including
  above threshold), and every strict-PPT `HasPolyRequestCost` environment.

## Model boundary

Every conclusion holds in this library's constant-party, single-session, static-corruption,
pull-based, uniform strict-PPT word-port UC model, with zero computational hardness assumptions.
Neither `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor a point-to-point-channel
realization, nor equivalence with interactive Turing machine UC [Canetti2020] is claimed. The
`_of_syncBarrier_of_card_le` suffix marks both the retained synchronous barriers and the
corruption-threshold restriction; `#1212`, `#5285`, `#5293`, and `#10521` remain open.

* **Deterministic functions and fixed `(n, t)` (`#1212`, `#5285`).** `F` is deterministic, and
  `n ≥ 1` (`[NeZero n]`) and `t` are fixed constants rather than functions of `κ`. Implicit
  strict-PPT constants can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`.
* **Synchronous barriers and local hybrids (`#1212`).** Neither `fMultiBCWord` nor a shared
  `AuthGMWWordState.HybridState.pub` transcript remains, but monolithic synchronous
  `AuthGMWNetQ.finalizeWire` (direct `i ∈ Cset` branching and implicit input-owner relay) and
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` remain. Local ideal
  `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` remain as
  subroutines.
* **Threshold, adversaries, and environments (`#5293`, `#10521`).** Emulation and the
  `dummyAdversary` witness require static corruption sets satisfying
  `Cset.card ≤ t ∨ Cset = Finset.univ` (for `t = n - 1`, `DolevStrong.card_le_pred_or_eq_univ`
  covers all corruption sets). Both emulation source profiles restrict general adversaries to
  `SteadyAdversaryAdmissible`; the execution-capped profile additionally restricts environments by
  `HasPolyRequestCost` (bounding total request cost over all reply sequences). The closed
  untruncated real and ideal strict-PPT output laws drop both `SteadyAdversaryAdmissible` and the
  threshold condition, requiring only `Adversary.IsPPT`, `AdversaryRequestCostBounded`,
  `Environment.IsPPT`, and `HasPolyRequestCost`. `Computational.Close` quantifies over uniform
  strict-PPT auxiliary-input samplers rather than non-uniform advice.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: context for the UC
  execution model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5: background on secure evaluation of polynomial-time functions by circuits.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfePolyTime`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Threshold Dolev–Strong `n`-party step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers retained; local ideal `DolevStrong.fMultiSyncSigWord`,
`fMultiHComWord`, and pairwise `fHComMulWord` subroutines with no `fMultiBCWord` or shared broadcast
transcript; fixed `n ≥ 1` and `t`, constants exponential in `n * (t + 2)`; static corruption
`Cset.card ≤ t ∨ Cset = Finset.univ` and `SteadyAdversaryAdmissible` adversaries `#5293` for the
emulation profiles, plus `HasPolyRequestCost` `#10521` for `Computational.Profile.execCut`; neither
`Computational.Realizes`, `Computational.BoundedEmulation`, nor ITM UC [Canetti2020]; `#1212`,
`#5285`, `#5293`, and `#10521` remain open).

For every fixed `n ≥ 1`, threshold `t`, and deterministic polynomial-time `F` with unary-computable
widths `wIn`, `wOut`, there is a uniform polynomial-time Boolean circuit family `C` such that
`maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C`:

1. is uniform strict PPT;
2. is simulated against `dummyAdversary` into `Computational.Profile.execCut` of `fsfePolyTime` by
   `maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C`;
3. emulates `fsfePolyTime n wIn wOut F` over every control port in both the uncapped threshold
   profile and the `Computational.Profile.execCut` threshold profile; and
4. has uniform strict-PPT untruncated real and ideal output laws for every strict-PPT
   `AdversaryRequestCostBounded` adversary, every corruption set (including above threshold), and
   every strict-PPT `HasPolyRequestCost` environment (neither steadiness nor the threshold is
   required). -/
theorem exists_maliciousGMWOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongRealNetPort n)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t ctl
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource n t ctl)
          (maliciousGMWCircuitFamilyTarget n Q R) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hS := maliciousGMWCircuitFamilySimOfDolevStrong_isPPT n t C hwIn hcode
  have hdw :=
    (maliciousGMWCircuitFamilyOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
      n t _ C hwIn hcode
      (maliciousGMWCircuitFamilyOfDolevStrongThresholdSource_eligible_dummy n t)).toWitness_runtime
        (.const 0) fun _ _ => negligible_authGMWWordErr n
          (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hcode)
  have hdummy : Computational.Witness (sfeFamilyPartyPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n)
      (maliciousGMWCircuitFamilyOfDolevStrongExecCutThresholdSource n t
        (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n))
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C
        (maliciousGMWCircuitFamilyOfDolevStrongRealNetPort n))
      (maliciousGMWCircuitFamilyProtocolOfDolevStrong n t wIn wOut C)
      (fsfeCircuitFamily n wIn wOut C).toProtocol
      (dummyAdversary n _ _) (maliciousGMWCircuitFamilySimOfDolevStrong n t wIn wOut C) :=
    ⟨⟨hS, trivial⟩, fun Cset _ hZ => ⟨hZ.1, execCap_fsfeCircuitFamily_of_cost n C
        (polynomiallyBounded_gmwCircuitFamily_wOut n hcode) hS Cset hZ.2.2⟩,
      fun Cset Z hZ => (hdw.close Cset Z hZ).trans
        (Computational.Close.of_eval_eq fun κ z => by rw [exec_compSim, absorbAdversary_dummy])⟩
  exact ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfDolevStrong_isPPT n t C hwIn hcode,
    hdummy.trans (witness_fsfeCircuitFamily_fsfePolyTime hC hS), fun ctl =>
      ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
          (maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_admissible_of_syncBarrier_of_card_le
            n t ctl C hwIn hcode),
        (maliciousGMWCircuitFamilyOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
          n t ctl C hwIn hcode).trans
            (fun _ hS' => ⟨_, witness_fsfeCircuitFamily_fsfePolyTime hC hS'.1⟩),
        fun _ hA hAcost Cset Z hZ hZcost =>
          ⟨isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost n t C hwIn hcode
              hA hAcost Cset hZ hZcost,
            (isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrong_of_cost n t C hwIn hcode
              hA hAcost Cset hZ hZcost).congr (hexec _ Cset Z)⟩⟩⟩

end Cslib.Crypto.Protocols.UC

end
