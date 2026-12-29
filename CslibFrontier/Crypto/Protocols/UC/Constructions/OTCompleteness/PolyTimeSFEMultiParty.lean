/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfBC
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfHCom2OT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFE
import CslibFrontier.Crypto.Protocols.UC.PPT.RepliesFitPost

/-!
# Polynomial-time secure evaluation with explicit or implicit broadcast

Original intermediate steps toward `#1212`, `#5285`, and `#10521`, not OT completeness. For fixed
`n ≥ 1`, compile a deterministic polynomial-time function of unary `κ` and the concatenated inputs
once, before choosing the control port, adversary, corruption set, environment or sampler. The real
protocol uses the resulting circuit family, but the ideal `fsfePolyTime` evaluates the function
itself. Input and output widths may grow with `κ`.

## Main results

In `Cslib.Crypto.Protocols.UC`, the following results differ in their local ideal subroutines:

* `exists_maliciousGMWOfBC_emulatesOn_fsfePolyTime_of_syncBarrier` uses explicit `fMultiBCWord`,
  `fMultiHComWord` and pairwise `fHComMulWord`. Broadcast goes through slot zero, not a shared
  `AuthGMWWordState.HybridState.pub` transcript.
* `exists_maliciousGMWOfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier` uses pairwise `fHCom2Word`
  and `fHComMulWord` with implicit authenticated broadcast.
* `exists_maliciousGMWOfHCom2OT_emulatesOn_fsfePolyTime_of_syncBarrier` uses pairwise `fHCom2Word`
  and `fot Bool` with inline authenticated channels and implicit authenticated broadcast.

## Model boundary

These are single-session, static-corruption, pull-based word-port results, not interactive Turing
machine UC, unrestricted `Computational.Realizes` or `Computational.BoundedEmulation`. All retain
synchronous cross-party `finalizeWire` and abort gated by a nonempty corruption set. The two
implicit variants retain shared transcripts in both authenticated GMW and multi-party commitment,
and synchronous commitment abort. None implements broadcast from point-to-point channels.

Adversaries must be strict PPT and `SteadyAdversaryAdmissible` (`#5293`). Tests require strict PPT;
the bit-OT variant additionally requires a polynomial bound on calls after absorbing the adversary
unless the corruption set is downward closed. The `Computational.Profile.execCut` results also
require `HasPolyRequestCost`, a bound over all reply sequences, and give strict-PPT output laws for
both untruncated executions. Each includes a dummy-adversary witness for this target.

## Why execution equality suffices

`fsfeCircuitFamily` and `fsfePolyTime` may differ on unreachable states. For the uncapped profiles
we use `Computational.emulatesOn_congr_exec`. For execution cuts, we also need the same reachable
reply caps. A Boolean caller can test whether any reply exceeds a proposed cap. Running this caller
through the dummy adversary lets `RepliesFitOn.of_eval_run_eq` transfer the cap without equating
states, changing the simulator, or imposing a global length bound on the output width.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

variable {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}

section Transport

variable {n : ℕ} [NeZero n]
  {C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ)}
  {Q R : Type} {ctl : WordPort Q R}

-- An exact intermediate witness: `Witness.trans` preserves any source and designated simulator.
private theorem circuitToFunction
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    {S : ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R}
    (hS : (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl).Eligible ctl S) :
    Computational.Witness (sfeFamilyPartyPort n) ctl
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl)
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol)
      (fsfeCircuitFamily n wIn wOut C).toProtocol (fsfePolyTime n wIn wOut F).toProtocol S S where
  eligible := hS
  carry Cset Z hZ := by
    obtain ⟨hZ, hA, cap, hcap, hfit⟩ := hZ
    refine ⟨hZ, hA, cap, hcap, fun e σ oracle t s hs => ?_⟩
    apply RepliesFitOn.of_eval_run_eq (M₂ := corruptRouter Cset
      ((fsfeCircuitFamily n wIn wOut C).toProtocol e.secParam Cset)) _ hs (hfit e σ oracle t)
    intro p
    simpa only [exec_dummyAdversary] using
      (eval_exec_fsfeCircuitFamily_eq_fsfePolyTime e.secParam (hC e.secParam)
        (dummyAdversary n _ _) Cset (fun _ _ => p) []).symm
  close Cset Z _ := Computational.Close.of_eval_eq fun κ =>
    eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) S Cset Z

-- Use the same specified simulator for emulation and the untruncated output laws.
private theorem liftEmulation {N M : Type}
    {π : Protocol n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M}
    {p₀ p : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool)) N M Q R}
    {t : Computational.Profile n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor n) (SFEBackdoorReply n) Q R}
    (D : Adversary n (RoutedNetQ n (SFEInput (List Bool)) N) (RoutedNetR (SFEOutput (List Bool)) M)
      (GMWCircuitFamilyIdealQ n) (GMWCircuitFamilyIdealR n))
    (hC : ∀ κ x j, (C κ).eval Boolean.interpretation x j = (F (κ, List.ofFn x)).getD j.val false)
    (hF : (fsfePolyTime n wIn wOut F).IsPPT (sfeFamilyPartyPort n) (sfeBackPort n))
    (he : Computational.EmulatesOn (sfeFamilyPartyPort n) ctl p₀ t π
      (fsfeCircuitFamily n wIn wOut C).toProtocol)
    (hw : ∀ A, p.Eligible ctl A → Computational.Witness (sfeFamilyPartyPort n) ctl p
      (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) π
      (fsfeCircuitFamily n wIn wOut C).toProtocol A (compSim D A))
    (hr : ∀ A, p.Eligible ctl A → ∀ Cset Z, p.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      IsPPT encBool (fun κ z => exec π A Cset Z κ z)) :
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl p₀ t π
      (fsfePolyTime n wIn wOut F).toProtocol ∧
    Computational.EmulatesOn (sfeFamilyPartyPort n) ctl p
      (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl
        (fsfePolyTime n wIn wOut F).toProtocol) π (fsfePolyTime n wIn wOut F).toProtocol ∧
    ∀ A, p.Eligible ctl A → ∀ Cset Z, p.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
      IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec (fsfePolyTime n wIn wOut F).toProtocol
        (compSim D A) Cset Z κ z) := by
  have lifted (A) (ha : p.Eligible ctl A) :=
    (hw A ha).trans (circuitToFunction hC (hw A ha).eligible)
  exact ⟨(Computational.emulatesOn_congr_exec (fun _ _ _ _ _ => rfl)
    (fun S Cset Z κ => eval_exec_fsfeCircuitFamily_eq_fsfePolyTime κ (hC κ) S Cset Z)).mp he,
    fun A hA => ⟨_, lifted A hA⟩, fun A hA Cset Z hZ => ⟨hr A hA Cset Z hZ,
    (lifted A hA).isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hZ⟩⟩

end Transport

/-- Explicit broadcast via local `fMultiBCWord` with `fMultiHComWord` and pairwise `fHComMulWord`.
No implicit broadcast transcript remains.
Intermediate static-corruption step toward `#1212` for fixed `n ≥ 1`, retaining synchronous
finalization and abort, `SteadyAdversaryAdmissible` adversaries, and `HasPolyRequestCost` for the
execution-cut witness, execution-cut emulation and closed execution laws (see model boundary). -/
theorem exists_maliciousGMWOfBC_emulatesOn_fsfePolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfBC n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfBC n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfBCRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWBCRealNetPort n)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfBCExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMWCircuitFamilyOfBCExecCutSource n ctl
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (maliciousGMWCircuitFamilyOfBCSource n ctl) (maliciousGMWCircuitFamilyTarget n Q R)
          π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal) π ideal ∧
        ∀ A, src.Eligible ctl A → ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
          IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfBC_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfBC_isPPT n C hwIn hcode,
    hd.trans (circuitToFunction hC hd.eligible), fun ctl =>
    liftEmulation (maliciousGMWCircuitFamilySimOfBC n wIn wOut C) hC
      (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (maliciousGMWCircuitFamilyOfBC_emulatesOn_admissible_of_syncBarrier n C hwIn hcode ctl)
      (fun _ hA => maliciousGMWCircuitFamilyOfBC_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl hA)
      (fun _ hA Cset _ hZ => isPPT_real_exec_maliciousGMWCircuitFamilyOfBC_of_cost n C hwIn hcode
        hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2)⟩

/-- Implicit broadcast at both layers with local pairwise `fHCom2Word` and `fHComMulWord`.
Intermediate static-corruption step toward `#1212` for fixed `n ≥ 1`, retaining synchronous
finalization and abort, `SteadyAdversaryAdmissible` adversaries, and `HasPolyRequestCost` for the
execution-cut witness, execution-cut emulation and closed execution laws (see model boundary). -/
theorem exists_maliciousGMWOfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfHCom2 n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfHCom2RealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfHCom2RealNetPort n)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfHCom2ExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMWCircuitFamilyOfHCom2ExecCutSource n ctl
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (maliciousGMWCircuitFamilyOfHCom2Source n ctl) (maliciousGMWCircuitFamilyTarget n Q R)
          π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal) π ideal ∧
        ∀ A, src.Eligible ctl A → ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
          IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfHCom2_isPPT n C hwIn hcode,
    hd.trans (circuitToFunction hC hd.eligible), fun ctl =>
    liftEmulation (maliciousGMWCircuitFamilySimOfHCom2 n wIn wOut C) hC
      (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (maliciousGMWCircuitFamilyOfHCom2_emulatesOn_admissible_of_syncBarrier n C hwIn hcode ctl)
      (fun _ hA => maliciousGMWCircuitFamilyOfHCom2_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl hA)
      (fun _ hA Cset _ hZ => isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2 n C hwIn hcode ctl
        hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2)⟩

/-- Implicit broadcast at both layers with local pairwise `fHCom2Word` and `fot Bool`. Unless the
corruption set is downward closed, both profiles require a polynomial call bound after absorption.
Intermediate static-corruption step toward `#1212` for fixed `n ≥ 1`, retaining synchronous
finalization and abort, `SteadyAdversaryAdmissible` adversaries, and `HasPolyRequestCost` for the
execution-cut witness, execution-cut emulation and closed execution laws (see model boundary). -/
theorem exists_maliciousGMWOfHCom2OT_emulatesOn_fsfePolyTime_of_syncBarrier (n : ℕ) [NeZero n]
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hwOut : ComputableInPolyTime wOut encUnary encUnary)
    (hF : ComputableInPolyTime F (encProd encUnary encBits) encBits) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ),
      let π := maliciousGMWCircuitFamilyProtocolOfHCom2OT n wIn wOut C
      let D := maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C
      let ideal := (fsfePolyTime n wIn wOut F).toProtocol
      let net := maliciousGMWCircuitFamilyOfHCom2OTRealNetPort n
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfHCom2OTRealNetPort n)) ∧
      Computational.Witness (sfeFamilyPartyPort n) net
        (maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n net)
        (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) net ideal)
        π ideal (dummyAdversary n _ _) D ∧
      ∀ {Q R : Type} (ctl : WordPort Q R),
        let src := maliciousGMWCircuitFamilyOfHCom2OTExecCutSource n ctl
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
          (maliciousGMWCircuitFamilyOfHCom2OTSource n ctl) (maliciousGMWCircuitFamilyTarget n Q R)
          π ideal ∧
        Computational.EmulatesOn (sfeFamilyPartyPort n) ctl src
          (Computational.Profile.execCut (sfeFamilyPartyPort n) (sfeBackPort n) ctl ideal) π ideal ∧
        ∀ A, src.Eligible ctl A → ∀ Cset Z, src.Tests (sfeFamilyPartyPort n) ctl A Cset Z →
          IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
          IsPPT encBool (fun κ z => exec ideal (compSim D A) Cset Z κ z) := by
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime n hwIn hwOut hF
  have hd := maliciousGMWCircuitFamilyOfHCom2OT_execCut_dummy_witness_of_syncBarrier n C hwIn hcode
  exact ⟨C, hcode, maliciousGMWCircuitFamilyProtocolOfHCom2OT_isPPT n C hwIn hcode,
    hd.trans (circuitToFunction hC hd.eligible), fun ctl =>
    liftEmulation (maliciousGMWCircuitFamilySimOfHCom2OT n wIn wOut C) hC
      (fsfePolyTime_isPPT n (ComputableInPolyTime.unary_to_binary.comp hwIn) hwOut hF)
      (maliciousGMWCircuitFamilyOfHCom2OT_emulatesOn_admissible_of_syncBarrier n C hwIn hcode ctl)
      (fun _ hA => maliciousGMWCircuitFamilyOfHCom2OT_execCut_admissible_witness_of_syncBarrier
        n C hwIn hcode ctl hA)
      (fun _ hA Cset _ hZ => isPPT_real_exec_maliciousGMWCircuitFamilyOfHCom2OT n C hwIn hcode
        hA.1 hA.2.requestCostBounded Cset hZ.1 hZ.2.2)⟩

end Cslib.Crypto.Protocols.UC
