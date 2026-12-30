/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.OfDolevStrong
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.RandSFE.PolyTime

/-!
# Randomized Polynomial-Time SFE over Threshold Dolev–Strong

Original library step toward `#1212`, `#5285`, and `#10521` (not a registered textbook endpoint;
neither unrestricted `Computational.Realizes`, nor `Computational.BoundedEmulation`, nor an OT-only
realization, nor interactive Turing machine UC [Canetti2020] is claimed; `#1212`, `#5285`, `#5293`,
and `#10521` remain open).

This module removes the Boolean circuit family from both broadcast-free `n`-party randomized SFE
constructions in `OfDolevStrong.lean`, lifting them directly to arbitrary randomized
polynomial-time multiparty functions `fsfeRandPolyTime n wIn wRand wOut F`. The function
`F : ℕ × List Bool → List Bool` (with unary-computable input, random-tape, and output widths) is
compiled once via `exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime` before selecting the control
port, adversary, corruption set, environment, or auxiliary-input sampler, and all execution-cut
transports reuse `execCap_fsfeRandPolyTime_of_eval`,
`witness_fsfeRandCircuitFamily_fsfeRandPolyTime`,
`witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero`, and `witness_dummy_fsfeRandPolyTime`
from `PolyTime.lean` without modifying either simulator.

1. **Threshold Dolev–Strong hybrid
   (`exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`).**
   Composes `randSFEProtocolOfDolevStrong` (no `fMultiBCWord` or shared broadcast transcript; local
   ideal `DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` remain)
   with `fsfeRandPolyTime`, yielding strict PPT, the call-independent threshold advantage bound
   (exact for `Cset = ∅ ∨ Cset = Finset.univ`, hence `n ≤ 1`), a direct `dummyAdversary` witness
   into `Computational.Profile.execCut`, both uncapped and `Computational.Profile.execCut`
   `Computational.EmulatesOn` and `Computational.RuntimeBudget`-indexed
   `Computational.ConcreteWitness` results (error `authGMWWordErr`), and closed strict-PPT
   untruncated real and ideal execution laws.
2. **Commitment-free threshold Dolev–Strong and bit-OT hybrid
   (`exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`).**
   Composes `randSFEProtocolOfDolevStrongBitOT` (two separate local instances of
   `DolevStrong.fMultiSyncSigWord` and local bidirectional `fot Bool`; no `fMultiBCWord`, shared
   broadcast transcript, `fMultiHComWord`, `fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or
   `fMulOTWord` remains) with `fsfeRandPolyTime`, yielding strict PPT, negligible
   external-call-indexed error `randSFEOfDolevStrongBitOTErr`, a direct `dummyAdversary` witness
   into `Computational.Profile.execCut`, both uncapped and `Computational.Profile.execCut`
   `Computational.EmulatesOn`, the designated execution-cut `Computational.Witness`, the
   call-indexed `Computational.ConcreteWitness` (into the uncapped
   `maliciousGMWCircuitFamilyCallTarget`), and closed strict-PPT untruncated real and ideal
   execution laws.
3. **Zero-tape deterministic specialization.**
   Reuses `witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero` from `PolyTime.lean` to
   specialize both protocols to emulate deterministic `fsfePolyTime` whenever `∀ κ, wRand κ = 0`
   under the retained synchronous-barrier and corruption-threshold
   (`Cset.card ≤ t ∨ Cset = Finset.univ`) boundary (`#1212`)
   (`exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le` and
   `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`).

## Model boundary

All conclusions inherit the model boundary of `OfDolevStrong.lean` and
`PolyTime.lean`:

* **Fixed `(n, t)`, uniform-tape one-shot functions, and constants (`#1212`, `#5285`).** `n ≥ 1`
  (`[NeZero n]`) and `t` are fixed constants, not functions of `κ`, and `F` is evaluated once on
  `(κ, x₀ ‖ ⋯ ‖ xₙ₋₁ ‖ r)` with an exact uniform `wRand κ`-bit tape. Implicit strict-PPT constants
  can be exponential in `n * (t + 2)` via `DolevStrong.dsGrowthConst`.
* **Synchronous barriers and local hybrids (`#1212`).** Neither `fMultiBCWord` nor any shared
  broadcast transcript remains, but monolithic synchronous `AuthGMWNetQ.finalizeWire` and
  `Finset.Nonempty`-gated synchronous `AuthGMWNetQ.abort` remain (plus slot-`1`
  `MultiHComNetQ.abort` in the bit-OT variant). All remaining ideal subroutines are local, and
  point-to-point channels in the bit-OT subprotocols are modeled inline.
* **Threshold, adversaries, and environments (`#5293`, `#10521`).** Emulation, concrete witnesses,
  and the `dummyAdversary` witnesses require `Cset.card ≤ t ∨ Cset = Finset.univ` (at `t = n - 1`,
  `DolevStrong.card_le_pred_or_eq_univ` covers all subsets) and `SteadyAdversaryAdmissible`
  adversaries. Execution-cut profiles require `HasPolyRequestCost` over all reply sequences. On the
  bit-OT variant, uncapped profiles require a polynomial external-call bound unless `Cset` is
  downward closed, and the call-indexed concrete witness targets the uncapped
  `maliciousGMWCircuitFamilyCallTarget`. Both closed untruncated strict-PPT output laws drop
  steadiness, the corruption threshold, and any separate call bound.
* **UC model.** Static corruption, one session, pull-based binary word ports, and zero computational
  hardness assumptions; `Computational.Close` quantifies over uniform strict-PPT samplers rather
  than non-uniform advice.

## Main results

In `Cslib.Crypto.Protocols.UC`:

* `exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`:
  threshold Dolev–Strong emulation of `fsfeRandPolyTime` under the retained synchronous barriers
  and `Cset.card ≤ t ∨ Cset = Finset.univ`.
* `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`:
  commitment-free threshold Dolev–Strong and bit-OT emulation of `fsfeRandPolyTime` under the
  retained synchronous barriers and `Cset.card ≤ t ∨ Cset = Finset.univ`.
* `exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`,
  `exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le`:
  zero-tape deterministic `fsfePolyTime` emulation specializations under the retained
  synchronous barriers and `Cset.card ≤ t ∨ Cset = Finset.univ` (`#1212`).

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987]: string OT from bit OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.1–6.3: UC
  emulation and composition context.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4, Theorem 3 (pp. 662–663).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.3.1 (Proposition 7.3.4, pp. 639–640), Section 7.5.2.4 (Eq. 7.48, p. 707), and
  Sections 7.5.3–7.5.4: coin shares and malicious multi-party security background.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3:
  the ideal functionality with abort adapted by `fsfeRandPolyTime`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared zero-tape specialization helper -/

private theorem liftEmulatesOnZero {n : ℕ} [NeZero n] {wIn wRand wOut : ℕ → ℕ}
    {F : ℕ × List Bool → List Bool} (hwRand : ∀ κ, wRand κ = 0)
    {NetQ NetR AdvQ AdvR : Type} {ctl : WordPort AdvQ AdvR}
    {src : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {srcCut : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      NetQ NetR AdvQ AdvR}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) NetQ NetR}
    (huncap : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol)
    (hcut : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl srcCut
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) π
      (fsfeRandPolyTime n wIn wRand wOut F).toProtocol) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
      (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π (fsfePolyTime n wIn wOut F).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl srcCut
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol) π (fsfePolyTime n wIn wOut F).toProtocol :=
  ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) fun S Cset Z κ z =>
      eval_exec_fsfeRandPolyTime_eq_fsfePolyTime_of_wRand_eq_zero (wIn := wIn) (wOut := wOut)
        F (hwRand κ) S Cset Z z).mp huncap,
    hcut.trans fun _ hS => ⟨_, witness_fsfeRandPolyTime_fsfePolyTime_of_wRand_eq_zero hwRand hS.1⟩⟩

/-! ### Part 1: Randomized polynomial-time SFE over threshold Dolev–Strong -/

section Protocols

variable {wIn wRand wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

/-- **Threshold Dolev–Strong `n`-party step toward `#1212`, `#5285`, and `#10521`** under the
module's model boundary (synchronous `AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated
`AuthGMWNetQ.abort` barriers retained; no `fMultiBCWord` or shared broadcast transcript; local ideal
`DolevStrong.fMultiSyncSigWord`, `fMultiHComWord`, and pairwise `fHComMulWord` subroutines; fixed
`n ≥ 1` and `t`, constants exponential in `n * (t + 2)`; static corruption
`Cset.card ≤ t ∨ Cset = Finset.univ` and `SteadyAdversaryAdmissible` adversaries `#5293` for
emulation and concrete witnesses, plus `HasPolyRequestCost` `#10521` for
`Computational.Profile.execCut`; neither `Computational.Realizes`, `Computational.BoundedEmulation`,
nor ITM UC [Canetti2020]).

Compiles `F` once to a uniform circuit family `C` such that `randSFEProtocolOfDolevStrong` is
uniform strict PPT, satisfies the call-independent threshold advantage bound (exact for
`Cset = ∅ ∨ Cset = Finset.univ`, hence `n ≤ 1`), admits a direct `dummyAdversary` witness into
`Computational.Profile.execCut` of `fsfeRandPolyTime`, emulates `fsfeRandPolyTime` concretely
(`Computational.RuntimeBudget`, error `authGMWWordErr`) and asymptotically in both uncapped and
`Computational.Profile.execCut` profiles, and has closed strict-PPT untruncated real and ideal
execution laws for every corruption set (dropping steadiness and the threshold). -/
theorem exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let D := randSFESimOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongRealNetPort n
      let cap := gmwCircuitFamilyCap n (fun κ => wIn κ + wRand κ) wOut
        (xorRandCircuit n wIn wRand wOut C)
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongNetPort n) ∧
      (∀ {AdvQ AdvR : Type}
        (A : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RandSFEOfDolevStrongNetQ n) (RandSFEOfDolevStrongNetR n) AdvQ AdvR)
        {Cset : Finset (Fin n)}, Cset.card ≤ t ∨ Cset = Finset.univ →
        ∀ (Z : Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
          (κ : ℕ) (z : List Bool),
          advantage π ideal A (compSim D A) Cset Z κ z ≤
            (cap κ : ℝ≥0) * ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) *
              (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongThresholdSource n t ctl
        let src := randSFEOfDolevStrongExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src₀ (fun _ => 0))
            (maliciousGMWCircuitFamilyRuntimeTarget n ctl)
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => authGMWWordErr n cap κ)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.ConcreteWitness
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl src (fun _ => 0))
            (Computational.ConcreteProfile.ofRuntime (sfeFamilyPartyPort n) ctl tgt (fun _ => 0))
            π ideal A (compSim D A) (fun _ b => b) (fun κ _ => authGMWWordErr n cap κ)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hD := randSFESimOfDolevStrong_isPPT (t := t) C hwIn hwRand hcode
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hd := (randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode
    (randSFEOfDolevStrongThresholdSource_eligible_dummy n t)).toWitness_runtime (.const 0)
    fun _ _ => negligible_authGMWWordErr n hcap
  refine ⟨C, hcode, hC, randSFEProtocolOfDolevStrong_isPPT (t := t) C hwIn hwRand hcode,
    fun A _ hCset Z κ z => ?_,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2.2) hd.close,
    fun ctl => ?_⟩
  · simpa only [advantage, hexec] using
      advantage_randSFEOfDolevStrong_compSim_le n t wIn wRand wOut C A hCset Z κ z
  · refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
        (randSFEOfDolevStrong_emulatesOn_of_syncBarrier_of_card_le (t := t) C hwIn hwRand hcode),
      (randSFEOfDolevStrong_emulatesOn_execCut_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode).trans
        (fun _ hS => ⟨_, witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC hS⟩),
      fun A hA => ?_, fun A hA => ?_, fun A hA hcostA Cset Z hZ hcostZ =>
        ⟨isPPT_real_exec_randSFEOfDolevStrong_of_cost (t := t) C hwIn hwRand hcode
            hA hcostA Cset hZ hcostZ,
          (isPPT_ideal_exec_randSFEOfDolevStrong_of_cost (t := t) C hwIn hwRand hcode
            hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩
    · have cw := randSFEOfDolevStrong_concreteWitness_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode hA
      exact ⟨cw.eligible, cw.carry, fun κ b Cset Z draw h => by
        simpa only [Computational.sampled, hexec] using cw.bound κ b Cset Z draw h⟩
    · have cw := randSFEOfDolevStrong_execCut_concreteWitness_of_syncBarrier_of_card_le
        (t := t) C hwIn hwRand hcode hA
      exact ⟨cw.eligible, fun κ b Cset Z draw h =>
        let hc := cw.carry κ b Cset Z draw h
        ⟨execCap_fsfeRandPolyTime_of_eval hC hc.1, hc.2⟩,
        fun κ b Cset Z draw h => by
          simpa only [Computational.sampled, hexec] using cw.bound κ b Cset Z draw h⟩

/-- Zero-tape deterministic specialization of
`exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`: whenever
`∀ κ, wRand κ = 0`, `randSFEProtocolOfDolevStrong` emulates deterministic `fsfePolyTime` in both
uncapped and `Computational.Profile.execCut` profiles under the retained synchronous-barrier
(`AuthGMWNetQ.finalizeWire` and `Finset.Nonempty`-gated `AuthGMWNetQ.abort`) and
corruption-threshold (`Cset.card ≤ t ∨ Cset = Finset.univ`) boundary (`#1212`, same model
boundary as above). -/
theorem exists_randSFEOfDolevStrong_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrong n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongThresholdSource n t ctl)
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongExecCutThresholdSource n t ctl)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrong_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  exact ⟨C, hcode, hC, fun ctl => liftEmulatesOnZero hwRand (hall ctl).1 (hall ctl).2.1⟩

/-! ### Part 2: Commitment-free randomized polynomial-time SFE over Dolev–Strong and bit OT -/

/-- **Commitment-free threshold Dolev–Strong and bit-OT `n`-party step toward `#1212`, `#5285`,
and `#10521`** under the module's model boundary (synchronous `AuthGMWNetQ.finalizeWire`,
`AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort` barriers retained; two separate local ideal
`DolevStrong.fMultiSyncSigWord` instances and local bidirectional `fot Bool` with inline
authenticated channels; no `fMultiBCWord`, shared broadcast transcript, `fMultiHComWord`,
`fHComMulWord`, `fHComAndWord`, `fHCom2Word`, or `fMulOTWord`; fixed `n ≥ 1` and `t`, constants
exponential in `n * (t + 2)`; static corruption `Cset.card ≤ t ∨ Cset = Finset.univ` and
`SteadyAdversaryAdmissible` adversaries `#5293`, external-call bounds when `Cset` is not downward
closed in the uncapped profiles, and `HasPolyRequestCost` `#10521` with no separate call-bound
clause for `Computational.Profile.execCut`; neither `Computational.Realizes`,
`Computational.BoundedEmulation`, an OT-only realization, nor ITM UC [Canetti2020]).

Compiles `F` once to a uniform circuit family `C` such that `randSFEProtocolOfDolevStrongBitOT` is
uniform strict PPT, has negligible error `randSFEOfDolevStrongBitOTErr` at every polynomially
bounded call schedule, admits a direct `dummyAdversary` witness into
`Computational.Profile.execCut` of `fsfeRandPolyTime`, emulates `fsfeRandPolyTime` in both uncapped
and `Computational.Profile.execCut` profiles, pairs every eligible adversary with the designated
execution-cut `Computational.Witness` and call-indexed `Computational.ConcreteWitness` (targeting
the uncapped `maliciousGMWCircuitFamilyCallTarget`), and has closed strict-PPT untruncated real and
ideal execution laws for every corruption set (dropping steadiness, the threshold, and any call
bound). -/
theorem exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwRand : ComputableInPolyTime wRand encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let D := randSFESimOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfeRandPolyTime n wIn wRand wOut F).toProtocol
      let net := randSFEOfDolevStrongBitOTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      π.IsPPT (sfeFamilyPartyPort n) (randSFEOfDolevStrongBitOTNetPort n) ∧
      (∀ q, PolynomiallyBounded q →
        Negligible fun κ => randSFEOfDolevStrongBitOTErr n wIn wRand wOut C κ (q κ)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (randSFEOfDolevStrongBitOTExecCutThresholdSource n t net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        let src₀ := randSFEOfDolevStrongBitOTThresholdSource n t ctl
        let src := randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl
        let tgt := Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          src₀ (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src tgt π ideal ∧
        (∀ A, src₀.Eligible ctl A →
          Computational.ConcreteWitness
            (randSFEOfDolevStrongBitOTThresholdCallSource n t ctl)
            (maliciousGMWCircuitFamilyCallTarget n ctl)
            π ideal A (compSim D A) (fun _ q => q)
            (randSFEOfDolevStrongBitOTErr n wIn wRand wOut C)) ∧
        (∀ A, src.Eligible ctl A →
          Computational.Witness (sfeFamilyPartyPort n) ctl src tgt π ideal A (compSim D A)) ∧
        ∀ A, A.IsPPT net ctl → AdversaryRequestCostBounded net ctl A →
          ∀ Cset Z, Z.IsPPT (sfeFamilyPartyPort n) ctl →
            HasPolyRequestCost (sfeFamilyPartyPort n) ctl Z →
            IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
            IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, hexec⟩ :=
    exists_circuitFamily_eval_exec_eq_fsfeRandPolyTime n hwIn hwRand hwOut hF
  have hcap := polynomiallyBounded_randSFECap C hwIn hwRand hcode
  have hD := randSFESimOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hcode
  have hd := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode (randSFEOfDolevStrongBitOTThresholdSource_eligible_dummy n t)
  refine ⟨C, hcode, hC, randSFEProtocolOfDolevStrongBitOT_isPPT (t := t) C hwIn hwRand hcode,
    fun _ hq => negligible_randSFEOfDolevStrongBitOTErr C hcap hq,
    witness_dummy_fsfeRandPolyTime hC hwOut.polynomiallyBounded hD (fun _ _ hZ => hZ.2.1) hd.close,
    fun ctl => ?_⟩
  have hwit (A) (hA : (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl).Eligible ctl A) :=
    let w := randSFEOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
      (t := t) C hwIn hwRand hcode hA
    w.trans (witness_fsfeRandCircuitFamily_fsfeRandPolyTime hC w.eligible)
  refine ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl) hexec).mp
      (randSFEOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le (t := t) C hwIn hwRand hcode),
    fun A hA => ⟨_, hwit A hA⟩,
    fun A hA => ?_,
    hwit,
    fun A hA hcostA Cset Z hZ hcostZ =>
      ⟨isPPT_real_exec_randSFEOfDolevStrongBitOT_of_cost (t := t) C hwIn hwRand hcode
          hA hcostA Cset hZ hcostZ,
        (isPPT_ideal_exec_randSFEOfDolevStrongBitOT_of_cost (t := t) C hwIn hwRand hcode
          hA hcostA Cset hZ hcostZ).congr (hexec _ Cset Z)⟩⟩
  have cw := randSFEOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
    (t := t) C hwIn hwRand hcode hA
  exact ⟨cw.eligible, cw.carry, fun κ q Cset Z draw h => by
    simpa only [Computational.sampled, hexec] using cw.bound κ q Cset Z draw h⟩

/-- Zero-tape deterministic specialization of
`exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le`: whenever
`∀ κ, wRand κ = 0`, `randSFEProtocolOfDolevStrongBitOT` emulates deterministic `fsfePolyTime` in
both uncapped and `Computational.Profile.execCut` profiles under the retained synchronous-barrier
(`AuthGMWNetQ.finalizeWire`, `AuthGMWNetQ.abort`, and slot-`1` `MultiHComNetQ.abort`) and
corruption-threshold (`Cset.card ≤ t ∨ Cset = Finset.univ`) boundary (`#1212`, same model
boundary as above). -/
theorem exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfePolyTime_of_syncBarrier_of_card_le
    (n t : ℕ) [NeZero n] (hwRand : ∀ κ, wRand κ = 0)
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ + wRand κ) (n * wOut κ),
      let π := randSFEProtocolOfDolevStrongBitOT n t wIn wRand wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      (∀ κ x j, (C κ).eval Boolean.interpretation x j =
        (F (κ, List.ofFn x)).getD j.val false) ∧
      ∀ {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR),
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongBitOTThresholdSource n t ctl)
          (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (randSFEOfDolevStrongBitOTExecCutThresholdSource n t ctl)
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal)
          π ideal := by
  have hwR : ComputableInPolyTime wRand encUnary encUnary :=
    (ComputableInPolyTime.const 0).of_enc_eq fun κ => by rw [hwRand κ]
  obtain ⟨C, hcode, hC, -, -, -, hall⟩ :=
    exists_randSFEOfDolevStrongBitOT_emulatesOn_fsfeRandPolyTime_of_syncBarrier_of_card_le
      n t hwIn hwR hwOut hF
  exact ⟨C, hcode, hC, fun ctl => liftEmulatesOnZero hwRand (hall ctl).1 (hall ctl).2.1⟩

end Protocols

end Cslib.Crypto.Protocols.UC
