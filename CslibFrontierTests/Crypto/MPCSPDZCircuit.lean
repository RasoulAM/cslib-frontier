/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.SPDZBridge
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.SuppCases
meta import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit

/-!
# Tests for Multi-Gate SPDZ Online Circuit Evaluation and Active Static-Shift Boundaries

Concrete evaluations and negative corruption witnesses for:
1. Depth-2 arithmetic circuit `(x * y + 3) * (x + z)` over `ZMod 7`: honest evaluation (`5`),
   wire-level `AuthShare.Valid` preservation, and tampered intermediate shift altering output (`3`).
2. Active static-shift SPDZ full-corruption (`I = Finset.univ`) negative boundary: corrupting all
   parties lets the adversary forge a nonzero output shift (`outShifts 0 = 1`) with probability `1`.
3. External `module` transparency of SPDZCircuit definitions.
4. Unauthenticated-opening forgery negative witness and SPDZ/per-party MAC `grind` bounds.
5. High-depth (`35`-gate and `67`-gate, avoiding `ZMod 17` periodicity) executable `#guard`
   scaling checks across all intermediate gates, zero-gate/zero-party boundaries, runtime
   `-initShare17` / `tamperParty` / scalar-op `#guard` checks, tampered-shift negative witnesses,
   and `evalAuthProgramGates` / `@[csimp]` agreement checks.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.MPCSPDZCircuit

open scoped ENNReal
open Cslib Cslib.Circuits Cslib.Probability Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ

/-! ### 1. Multi-gate honest evaluation and intermediate-shift tampering over `ZMod 7` -/

private def mkShare3 {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) : AuthShare q 3 where
  delta := d
  valShares := ![v0, v1, v - v0 - v1]
  macShares := ![m0, m1, alpha * (v + d) - m0 - m1]

private theorem mkShare3_secret {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).secret = v := by
  simp [mkShare3, AuthShare.secret, Fin.sum_univ_three]

private theorem mkShare3_valid {q : ℕ} (alpha v d v0 v1 m0 m1 : ZMod q) :
    (mkShare3 alpha v d v0 v1 m0 m1).Valid alpha := by
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, mkShare3, Fin.sum_univ_three]

private def C7 : Circuit (arithSignature (ZMod 7)) 3 1 where
  program :=
    let p0 : Program (arithSignature (ZMod 7)) 3 0 := .empty
    let p1 := p0.gate ⟨.mul, ![.input 0, .input 1]⟩
    let p2 := p1.gate ⟨.const 3, Fin.elim0⟩
    let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
    let p4 := p3.gate ⟨.add, ![.input 0, .input 2]⟩
    p4.gate ⟨.mul, ![.gate 2, .gate 3]⟩
  outputs := ![.gate 4]

private def alpha7 : ZMod 7 := 5

private def inputs7 : Fin 3 → AuthShare 7 3 :=
  ![mkShare3 alpha7 2 1 5 4 3 1, mkShare3 alpha7 4 2 1 6 4 0, mkShare3 alpha7 1 0 3 2 5 6]

private def triples7 : ProgramMulGate C7.program → AuthTriple 7 3 := fun g =>
  if g.val.val = 0 then
    ⟨mkShare3 alpha7 3 0 2 6 1 4, mkShare3 alpha7 5 0 4 0 2 3, mkShare3 alpha7 1 0 3 5 6 2⟩
  else
    ⟨mkShare3 alpha7 2 0 1 1 5 0, mkShare3 alpha7 6 0 2 3 4 1, mkShare3 alpha7 5 0 4 4 3 6⟩

example :
    let res := evalAuthCircuit C7 inputs7 triples7
    (∀ w, (res.wireShares w).Valid alpha7) ∧ res.openedOutputs 0 = 5 ∧
      (evalAuthCircuitWith C7 inputs7 triples7
        (fun g => if g.val.val = 0 then (1, 0) else (0, 0)) (fun _ => 0)).openedOutputs 0 = 3 := by
  have hi : ∀ i, (inputs7 i).Valid alpha7 := fun i => by fin_cases i <;> exact mkShare3_valid ..
  have ht : ∀ g, (triples7 g).Valid alpha7 := fun g => by
    by_cases hg : g.val.val = 0 <;> simp only [triples7, hg, ↓reduceIte] <;>
      exact ⟨mkShare3_valid .., mkShare3_valid .., mkShare3_valid .., by
        simp only [mkShare3_secret]
        decide⟩
  have hsec :=
    (evalAuthCircuit_secret C7 inputs7 triples7 (fun g => (ht g).secret_mul)).openedOutputs_eq 0
  have hinp : (fun i => (inputs7 i).secret) = ![2, 4, 1] := by
    ext i
    fin_cases i <;> simp [inputs7, mkShare3_secret]
  rw [hinp] at hsec
  exact ⟨(evalAuthCircuit_valid C7 inputs7 triples7 hi ht).wireShares,
    hsec.trans (by decide : C7.eval (arithInterpretation (ZMod 7)) ![2, 4, 1] 0 = 5), by decide⟩

/-! ### 2. Full-corruption (`I = Finset.univ`) active MAC-forgery boundary -/

example :
    let C : Circuit (arithSignature (ZMod 11)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let x : Fin 1 → ZMod 11 := fun _ => 0
    let zeroS : AuthShare 11 2 := ⟨0, 0, 0⟩
    let zeroT : AuthTriple 11 2 := ⟨zeroS, zeroS, zeroS⟩
    let err := circuitBatchError (evalAuthCircuitWith C (fun _ => zeroS) (fun _ => zeroT)
      (fun _ => (0, 0)) (fun _ => 1))
    let adv : AuthCircuitStaticShiftAdversary C (Finset.univ : Finset (Fin 2)) :=
      { mulShifts := fun _ => (0, 0), outShifts := fun _ => 1
        deltaShift := fun tr w =>
          (∑ i : (Finset.univ : Finset (Fin 2)), tr.corruptKeyShares i) *
            linearCombAddHom err w }
    ∀ v ∈ (ProbComp.eval
        (spdzStaticShiftSingleBatchReal C (Finset.univ : Finset (Fin 2)) x adv)).support,
      v.outcome = some (fun _ => 1) := by
  intro C x zeroS zeroT err adv v hv
  simp only [spdzStaticShiftSingleBatchReal, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, ProbComp.eval_sampleEach, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, PMF.mem_support_uniformOfFintype, true_and] at hv
  rcases hv with ⟨alpha, keyShares, hk, inputs, hi, triples, ht, weights, rfl⟩
  have hkey : ∑ i : Fin 2, keyShares i = alpha :=
    (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  have hkeyI : ∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val = alpha := by
    simpa [Finset.sum_coe_sort] using hkey
  have hinputs : ∀ i, (inputs i).Valid alpha := fun i =>
    (mem_support_sampleAuthShare alpha (x i) ((PMF.mem_support_pi_iff _ _).mp hi i)).1
  have hinp0 : (inputs 0).secret = 0 :=
    (mem_support_sampleAuthShare alpha (x 0) ((PMF.mem_support_pi_iff _ _).mp hi 0)).2.1
  have htriples : ∀ g, (triples g).Valid alpha := fun g =>
    mem_support_sampleCircuitTriples_valid C alpha ht g
  have hvalid := evalAuthCircuitWith_valid C inputs triples adv.mulShifts adv.outShifts hinputs
    (fun g => (htriples g).aValid) (fun g => (htriples g).bValid) (fun g => (htriples g).cValid)
  have hauth := circuitPartyCheckInput_authenticFor
    (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) keyShares weights hvalid hkey
  have hsum : (∑ i : Fin 2, checkResidual (circuitPartyCheckInput
      (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts)
      keyShares weights i)) +
      (∑ i : (Finset.univ : Finset (Fin 2)), keyShares i.val) *
        linearCombAddHom err weights = 0 := by
    rw [sum_checkResidual_add_eq_zero_iff hauth, hkeyI]
    have herr : (fun l => (circuitBatchOpened
        (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).value -
        (circuitBatchShares
          (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts) l).secret) = err := by
      simpa only [← circuitBatchError_apply] using
        circuitBatchError_congr C inputs (fun _ => zeroS) triples (fun _ => zeroT)
          (fun _ => (0, 0)) (fun _ => 1)
    rw [herr]
  simp only [adv, Finset.restrict, hsum, decide_true, ↓reduceIte]
  congr 1
  ext j
  fin_cases j
  simp [C, evalAuthCircuitWith, hinp0]

/-! ### 3. External `module` transparency of SPDZCircuit definitions -/

example (keyShares : Fin 3 → ZMod 7) (weights : Fin (circuitBatchLen C7) → ZMod 7) (i : Fin 3)
    (ci : Fin 3 → CorruptAuthShare (∅ : Finset (Fin 3)) 7) (pubOut : Fin 1 → ZMod 7) :
    circuitBatchLen C7 = 2 * Fintype.card (ProgramMulGate C7.program) + 1 ∧
    (circuitPartyCheckInput (evalAuthCircuit C7 inputs7 triples7) keyShares weights i).keyShare =
      keyShares i ∧
    (∀ tr ∈ (ProbComp.eval (sampleAuthTriple 7 3 alpha7)).support, tr.a.delta = 0) ∧
    ProbComp.eval (sampleCircuitTriples 7 3 C7 alpha7) =
      PMF.pi (fun _ : ProgramMulGate C7.program => ProbComp.eval (sampleAuthTriple 7 3 alpha7)) ∧
    ProbComp.eval (spdzOnlineSim C7 ∅ ci pubOut) =
      (ProbComp.eval (spdzOnlineTraceSimWith C7 ∅ ci (fun _ => (0, 0)))).map
        (fun tr => ⟨tr.corruptTriples, tr.mulMsgs, tr.corruptOutputs, pubOut⟩) := by
  refine ⟨?_, rfl, fun tr htr => (mem_support_sampleAuthTriple_hasZeroDelta alpha7 htr).aDelta,
    ?_, ?_⟩
  · simp [circuitBatchLen, CircuitOpenIdx, Fintype.card_sum, Fintype.card_prod, mul_comm]
  · simp [sampleCircuitTriples]
  · simp only [spdzOnlineSim, spdzOnlineTraceSimWith, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]

/-! ### 4. Unauthenticated-opening forgery negative witness & SPDZ/per-party MAC `grind` bounds -/

section UnauthOpeningAndBridgeWitness

open Cslib.Crypto Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.FairnessAndAbort
open scoped NNReal Cslib.Crypto.Protocols.MPC.FairnessAndAbort

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Live `grind` witness exercising `spdz_error_lt_one` and `perPartyMac_error_lt_one` together
with the `ZMod 7` circuit `C7` unanimous-abort (`2 / 7 < 1`) and standalone per-party MAC
output-opening identifiable-abort (`1 / 7 < 1`) bridges. -/
example (q : ℕ) (hq : 3 ≤ q) (owner : Fin 3 → Fin 3)
    (fOut : ((i : Fin 3) → Option (SPDZPartyInput 7 owner i)) → Fin 1 → ZMod 7) :
    ((2 : ℝ≥0) / q) < 1 ∧ ((1 : ℝ≥0) / q) < 1 ∧
      UnanimousAbort 2 ((2 : ℝ≥0) / 7)
        (spdzStaticShiftSingleBatchRealModel C7 owner) (spdzCircuitFunctionality C7 owner) ∧
      IdentifiableAbort 2 ((1 : ℝ≥0) / 7)
        (perPartyMacOpeningRealModel (q := 7) fOut)
        (OptFunctionality.ofDeterministic fun x _ => fOut x) :=
  ⟨by grind, by grind, spdzStaticShiftSingleBatch_unanimousAbort C7 owner,
    perPartyMacOpeningGadget_identifiableAbort 2 fOut⟩

/-- Negative witness (`adv = 1`): omitting MAC verification over `ZMod 7` allows corrupt party `0`
to shift honest party `1`'s input wire by `+1`, breaking both `IdentifiableAbort 1 ε` and
`StatisticallyMaliciousSecure .withAbort 1 ε` for every `ε < 1`. -/
example :
    let idC : Circuit (arithSignature (ZMod 7)) 1 1 :=
      { program := Program.empty, outputs := ![Wire.input 0] }
    let owner : Fin 1 → Fin 2 := fun _ => 1
    let unauthModel :
        DetectableFairModel.{0, 0} (Fin 2) (SPDZPartyInput 7 owner) (fun _ => Fin 1 → ZMod 7) :=
      { Adv _ := ZMod 7, baseline _ := 0, AdvOut _ := PUnit
        exec {C} shift t :=
          let d : ZMod 7 := if C.Nonempty then shift else 0
          PMF.pure ⟨⟨fun _ _ => some (fun _ => assembleSPDZInputs owner t 0 + d), ()⟩, none⟩ }
    ∀ ε : ℝ≥0, ε < 1 →
      ¬ IdentifiableAbort 1 ε unauthModel (spdzCircuitFunctionality idC owner) ∧
        ¬ StatisticallyMaliciousSecure .withAbort 1 ε unauthModel.toRealModel
          (spdzCircuitFunctionality idC owner) := by
  intro idC owner unauthModel ε hε
  have hnotSel : ¬ StatisticallyMaliciousSecure .withAbort 1 ε unauthModel.toRealModel
      (spdzCircuitFunctionality idC owner) := by
    intro hsec
    let A1 : unauthModel.toRealModel.Adv {0} := (1 : ZMod 7)
    obtain ⟨S, hS⟩ := hsec {0} (by simp) A1
    let t0 : ∀ i, SPDZPartyInput 7 owner i := fun _ _ => 0
    let E : Set (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit) :=
      {o | o.honestOut 1 (by decide) = some (fun _ => (1 : ZMod 7))}
    have hclose := hS t0 E
    have hreal : (unauthModel.toRealModel.exec A1 t0).toOuterMeasure E = 1 := by
      let o1 : ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit :=
        ⟨fun _ _ => some (fun _ => 1), ()⟩
      have hto : (PMF.pure o1).toOuterMeasure E = 1 := by
        rw [PMF.toOuterMeasure_pure_apply]; simp [E, o1]
      have hexec : (unauthModel.toRealModel.exec A1 t0 :
          PMF (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0} PUnit)) = PMF.pure o1 := by
        simp [DetectableFairModel.toRealModel_exec, unauthModel, A1, t0, o1]
        rfl
      exact (congrArg (fun p => p.toOuterMeasure E) hexec).trans hto
    have hideal : (idealExec .withAbort (spdzCircuitFunctionality idC owner) {0} S
        t0).toOuterMeasure E = 0 := by
      refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
        fun o ho hE => ?_
      supp_cases ho [idealExec, idealWithAbort, spdzCircuitFunctionality,
        OptFunctionality.ofDeterministic] with ⟨⟨t'C, st⟩, -, ⟨deliv, a⟩, -, rfl⟩
      change (if deliv 1 (by decide) = true then some _ else none) = some (fun _ => (1 : ZMod 7))
        at hE
      split_ifs at hE
      have h01 := congrFun (Option.some.inj hE) 0
      simp only [idC, Circuit.eval, arithInterpretation, owner, patchOptInput, t0] at h01
      exact (by decide : (0 : ZMod 7) ≠ 1) h01
    rw [hreal, hideal, zero_add] at hclose
    exact not_le_of_gt (show (ε : ENNReal) < 1 from ENNReal.coe_lt_one_iff.mpr hε) hclose
  exact ⟨fun hid => hnotSel hid.toUnanimousAbort.toWithAbort, hnotSel⟩

private theorem publicPerPartyMacBlame_fin2_eq_some_zero {q outCount : ℕ}
    (tr : PerPartyMacOpeningTranscript q 2 outCount)
    (h0 : publicPerPartyMacCheck tr 0 = false) (h1 : publicPerPartyMacCheck tr 1 = true) :
    publicPerPartyMacBlame tr = some 0 := by
  have hbad : (Finset.univ.filter fun j : Fin 2 => !publicPerPartyMacCheck tr j) = {0} := by
    ext j
    fin_cases j <;> simp [h0, h1]
  unfold publicPerPartyMacBlame
  rw [hbad]
  simp

private theorem publicPerPartyMacBlame_fin2_eq_none {q outCount : ℕ}
    (tr : PerPartyMacOpeningTranscript q 2 outCount)
    (hall : ∀ j : Fin 2, publicPerPartyMacCheck tr j = true) :
    publicPerPartyMacBlame tr = none := by
  unfold publicPerPartyMacBlame
  have hne : ¬ (Finset.univ.filter fun j : Fin 2 => !publicPerPartyMacCheck tr j).Nonempty :=
    fun ⟨j, hj⟩ => by simp [hall j] at hj
  rw [dite_eq_right hne]

private def sumOut7 : (∀ _ : Fin 2, Option (ZMod 7)) → Fin 1 → ZMod 7 :=
  fun x _ => (x 0).getD 0 + (x 1).getD 0

private noncomputable def zeroBroadAdv7 :
    PerPartyMacOpeningAdversary (fun _ : Fin 2 => ZMod 7) 7 1 ({0} : Finset (Fin 2)) where
  InputState := PUnit
  State := Bool
  chooseInput tI := PMF.pure (fun j => some (tI j), ())
  broadcast _ _ _ :=
    (PMF.uniformOfFintype Bool).map fun b => (b, fun _ => some fun _ => (0, 0))

private noncomputable def refuseInputAdv7 :
    PerPartyMacOpeningAdversary (fun _ : Fin 2 => ZMod 7) 7 1 ({0} : Finset (Fin 2)) where
  InputState := PUnit
  State := PUnit
  chooseInput _ := PMF.pure (fun _ => none, ())
  broadcast _ v tTag := PMF.pure ((), fun j => some fun w => (v j.val w, tTag j.val w))

private noncomputable def explicitAbortAdv0 :
    PerPartyMacOpeningAdversary (fun _ : Fin 2 => Unit) 7 0 ({0} : Finset (Fin 2)) where
  InputState := PUnit
  State := PUnit
  chooseInput tI := PMF.pure (fun j => some (tI j), ())
  broadcast _ _ _ := PMF.pure ((), fun _ => none)

/-- Positive witness for `PerPartyMacOpeningAdvView` and randomized rushing adversaries:
even when corrupt party `0` broadcasts `(0, 0)`, `AdvOut` retains party `0`'s original share
`(v 0 0, tTag 0 0)` so `(corruptShares 0).1 + opened 1 = t 0 + t 1` on every supported outcome,
and aborted outcomes (`blame = some 0`) exhibit both randomized states `b ∈ {false, true}` with a
nonzero retained corrupt share. -/
example :
    (∀ (t : Fin 2 → ZMod 7),
      ∀ o ∈ ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 t).support,
        ∃ view, o.outcome.advOut = some view ∧
          (view.corruptShares ⟨0, by decide⟩ 0).1 +
            (match view.transcript.opened 1 with | some f => (f 0).1 | none => 0) =
              t 0 + t 1) ∧
    (∀ b : Bool,
      ∃ o ∈ ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 1]).support,
        o.outcome.Aborted ∧ o.blame = some 0 ∧
          ∃ view, o.outcome.advOut = some view ∧ view.state = b ∧
            (view.corruptShares ⟨0, by decide⟩ 0).1 ≠ 0) := by
  have hne0 : ({0} : Finset (Fin 2)).Nonempty := by decide
  refine ⟨fun t o ho => ?_, fun b => ?_⟩
  · supp_cases ho [perPartyMacOpeningRealModel, zeroBroadAdv7, patchOptInput_some_self] with
      ⟨v, hv, α, β, br, ⟨b, rfl⟩, rfl⟩
    have hsum : v 0 0 + v 1 0 = t 0 + t 1 := by
      have hs := congrFun (ProbComp.sum_sampleAdditiveShares (sumOut7 (fun i => some (t i))) hv) 0
      simpa [sumOut7, Fin.sum_univ_two] using hs
    refine ⟨⟨b, fun j w => (v j.val w, α * v j.val w + β j.val w),
        mkPerPartyOpeningTranscript (I := ({0} : Finset (Fin 2))) v β α
          (fun j w => α * v j w + β j w) (fun _ => some fun _ => (0, 0))⟩, ?_, ?_⟩
    · simp only [hne0, ↓reduceIte]
      rfl
    · simpa [mkPerPartyOpeningTranscript] using hsum
  · let v : Fin 2 → Fin 1 → ZMod 7 := fun j _ => if j = 0 then 1 else 0
    have hv : v ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (sumOut7 (fun i => some ((![0, 1] : Fin 2 → ZMod 7) i))))).support := by
      rw [ProbComp.mem_support_sampleAdditiveShares_iff]
      funext w
      fin_cases w
      simp [v, sumOut7]
    let tr := mkPerPartyOpeningTranscript (I := ({0} : Finset (Fin 2))) v (fun _ _ => 1) 1
      (fun j w => 1 * v j w + 1) (fun _ => some fun _ => (0, 0))
    have hbl : publicPerPartyMacBlame tr = some 0 :=
      publicPerPartyMacBlame_fin2_eq_some_zero tr
        (by simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript])
        (by simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript])
    let view : PerPartyMacOpeningAdvView 7 2 1 ({0} : Finset (Fin 2)) Bool :=
      ⟨b, fun j w => (v j.val w, 1 * v j.val w + 1), tr⟩
    let o0 : DetectableOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) ({0} : Finset (Fin 2))
        ((perPartyMacOpeningRealModel (q := 7) sumOut7).AdvOut zeroBroadAdv7) :=
      ⟨⟨fun _ _ => (publicPerPartyMacReconstruct tr).1,
        if ({0} : Finset (Fin 2)).Nonempty then some view else none⟩,
        (publicPerPartyMacReconstruct tr).2⟩
    refine ⟨o0, ?_, fun _ _ => by simp [o0, publicPerPartyMacReconstruct, hbl],
      by simp [o0, publicPerPartyMacReconstruct, hbl], view,
      ite_eq_left (e := none) hne0, rfl, show (1 : ZMod 7) ≠ 0 by decide⟩
    have hmem : o0 ∈ ((ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (sumOut7 (fun i => some ((![0, 1] : Fin 2 → ZMod 7) i))))).bind fun v' =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun α =>
          (PMF.uniformOfFintype (Fin 2 → Fin 1 → ZMod 7)).bind fun β =>
            (zeroBroadAdv7.broadcast () v' (fun j w => α * v' j w + β j w)).map fun ⟨st, br⟩ =>
              let tr' := mkPerPartyOpeningTranscript v' β α (fun j w => α * v' j w + β j w) br
              let dec := publicPerPartyMacReconstruct tr'
              ⟨⟨fun _ _ => dec.1,
                if ({0} : Finset (Fin 2)).Nonempty then
                  some ⟨st, fun j w => (v' j.val w, α * v' j.val w + β j.val w), tr'⟩
                else none⟩, dec.2⟩).support := by
      refine (PMF.mem_support_bind_iff ..).mpr ⟨v, hv, (PMF.mem_support_bind_iff ..).mpr
        ⟨1, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).mpr
          ⟨fun _ _ => 1, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).mpr
            ⟨(b, fun _ => some fun _ => (0, 0)),
              (PMF.mem_support_map_iff ..).mpr ⟨b, PMF.mem_support_uniformOfFintype _, rfl⟩,
              rfl⟩⟩⟩⟩
    simpa [perPartyMacOpeningRealModel, zeroBroadAdv7, patchOptInput_some_self] using hmem

/-- Positive witness for adversary input refusal (`chooseInput = none`) and explicit `none` abort
at `outCount = 0`: refusing party `0`'s input shifts the evaluated sum from `3 + 2 = 5` to `2` with
`blame = none`, and broadcasting `none` at `outCount = 0` aborts with `blame = some 0`. -/
example :
    (∀ o ∈ ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec refuseInputAdv7 ![3, 2]).support,
      o.outcome.honestOut 1 (by decide) = some (fun _ => 2) ∧ o.blame = none) ∧
    (∀ o ∈ ((perPartyMacOpeningRealModel (q := 7)
        (fun (_ : Fin 2 → Option Unit) => Fin.elim0)).exec explicitAbortAdv0 (fun _ => ())).support,
      o.outcome.Aborted ∧ o.blame = some 0) := by
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · supp_cases ho [perPartyMacOpeningRealModel, refuseInputAdv7] with ⟨v, hv, α, β, rfl⟩
    let tr := mkPerPartyOpeningTranscript (I := ({0} : Finset (Fin 2))) v β α
      (fun j w => α * v j w + β j w) (fun j => some fun w => (v j.val w, α * v j.val w + β j.val w))
    have hbl : publicPerPartyMacBlame tr = none :=
      publicPerPartyMacBlame_fin2_eq_none tr fun j => by
        fin_cases j <;> simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript]
    have hsum : (fun w => ∑ j : Fin 2,
        match tr.opened j with | some f => (f w).1 | none => 0) = fun _ => (2 : ZMod 7) := by
      funext w
      fin_cases w
      have hs := congrFun (ProbComp.sum_sampleAdditiveShares _ hv) 0
      simpa [tr, mkPerPartyOpeningTranscript, sumOut7, patchOptInput, Fin.sum_univ_two] using hs
    refine ⟨?_, ?_⟩
    · change (publicPerPartyMacReconstruct tr).1 = some (fun _ => 2)
      rw [publicPerPartyMacReconstruct, hbl]
      exact congrArg some hsum
    · change (publicPerPartyMacReconstruct tr).2 = none
      rw [publicPerPartyMacReconstruct, hbl]
  · supp_cases ho [perPartyMacOpeningRealModel, explicitAbortAdv0] with ⟨v, hv, α, β, rfl⟩
    let tr := mkPerPartyOpeningTranscript (I := ({0} : Finset (Fin 2))) v β α
      (fun j w => α * v j w + β j w) (fun _ => none)
    have hbl : publicPerPartyMacBlame tr = some 0 :=
      publicPerPartyMacBlame_fin2_eq_some_zero tr
        (by simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript])
        (by simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript])
    refine ⟨fun _ _ => ?_, ?_⟩
    · change (publicPerPartyMacReconstruct tr).1 = none
      simp [publicPerPartyMacReconstruct, hbl]
    · change (publicPerPartyMacReconstruct tr).2 = some 0
      simp [publicPerPartyMacReconstruct, hbl]

/-- Negative witness (`Game.advantage = 1`): because `PerPartyMacOpeningAdvView` preserves corrupt
party `0`'s dealer-issued share `v 0 0` alongside honest party `1`'s broadcast `v 1 0`, a
distinguisher reading only `AdvOut` recovers `y = v 0 0 + v 1 0` under `zeroBroadAdv7` and
distinguishes `t = ![0, 1]` from `t = ![0, 0]` with exact advantage `1`. -/
example :
    let extractSum :
        DetectableOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) ({0} : Finset (Fin 2))
          ((perPartyMacOpeningRealModel (q := 7) sumOut7).AdvOut zeroBroadAdv7) → PMF Bool :=
      fun o =>
        match (o.outcome.advOut : Option (PerPartyMacOpeningAdvView 7 2 1 ({0} : Finset (Fin 2))
          Bool)) with
        | none => PMF.pure false
        | some view =>
          let v0 := (view.corruptShares ⟨0, by decide⟩ 0).1
          let v1 := match view.transcript.opened 1 with | some f => (f 0).1 | none => 0
          PMF.pure (decide (v0 + v1 = 1))
    Game.advantage
      (((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 1]).bind extractSum)
      (((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 0]).bind
        extractSum) = 1 := by
  intro extractSum
  have hne : ({0} : Finset (Fin 2)).Nonempty := by decide
  have h1 : (((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 1]).bind
      extractSum) = PMF.pure true := by
    rw [← PMF.bind_const ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 1])
      (PMF.pure true)]
    refine PMF.ext fun x => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun o => ?_
    by_cases ho :
        ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 1]) o = 0
    · simp [ho]
    · have hsupp := (PMF.mem_support_iff _ o).mpr ho
      supp_cases hsupp [perPartyMacOpeningRealModel, zeroBroadAdv7, patchOptInput_some_self] with
        ⟨v, hv, α, β, br, ⟨b, rfl⟩, rfl⟩
      have hsum : v 0 0 + v 1 0 = 1 := by
        simpa [sumOut7, Fin.sum_univ_two] using congrFun (ProbComp.sum_sampleAdditiveShares _ hv) 0
      simp [extractSum, hne, mkPerPartyOpeningTranscript, hsum]
  have h0 : (((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 0]).bind
      extractSum) = PMF.pure false := by
    rw [← PMF.bind_const ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 0])
      (PMF.pure false)]
    refine PMF.ext fun x => ?_
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun o => ?_
    by_cases ho :
        ((perPartyMacOpeningRealModel (q := 7) sumOut7).exec zeroBroadAdv7 ![0, 0]) o = 0
    · simp [ho]
    · have hsupp := (PMF.mem_support_iff _ o).mpr ho
      supp_cases hsupp [perPartyMacOpeningRealModel, zeroBroadAdv7, patchOptInput_some_self] with
        ⟨v, hv, α, β, br, ⟨b, rfl⟩, rfl⟩
      have hsum : v 0 0 + v 1 0 = 0 := by
        simpa [sumOut7, Fin.sum_univ_two] using congrFun (ProbComp.sum_sampleAdditiveShares _ hv) 0
      simp [extractSum, hne, mkPerPartyOpeningTranscript, hsum]
  rw [h1, h0, Game.advantage, Game.succProbability, Game.succProbability]
  simp

private def honestInOut7 : (∀ _ : Fin 2, Option (ZMod 7)) → Fin 1 → ZMod 7 :=
  fun x _ => (x 1).getD 0

private noncomputable def leakedDealerModel7 :
    DetectableFairModel.{0, 0} (Fin 2) (fun _ => ZMod 7) (fun _ => Fin 1 → ZMod 7) where
  Adv I := (Fin 2 → Fin 1 → ZMod 7) → ZMod 7 → (Fin 2 → Fin 1 → ZMod 7) →
    (j : I) → Option (Fin 1 → ZMod 7 × ZMod 7)
  baseline _ := fun v α β j => some fun w => (v j.val w, α * v j.val w + β j.val w)
  AdvOut _ := PUnit
  exec {_} adv t :=
    (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (honestInOut7 (fun i => some (t i))))).bind
      fun v =>
        (PMF.uniformOfFintype (ZMod 7)).bind fun α =>
          (PMF.uniformOfFintype (Fin 2 → Fin 1 → ZMod 7)).map fun β =>
            let tr := mkPerPartyOpeningTranscript v β α (fun j w => α * v j w + β j w) (adv v α β)
            let dec := publicPerPartyMacReconstruct tr
            ⟨⟨fun _ _ => dec.1, ()⟩, dec.2⟩

/-- Negative witness (`ε < 1` impossibility): if the online dealer reveals `(α, β)` to the
adversary BEFORE broadcasts are fixed, corrupt party `0` forges `(v 0 0 + 1, α * (v 0 0 + 1) +
β 0 0)` so `publicPerPartyMacReconstruct` accepts with `blame = none` and delivers forged output
`1` on honest input `0` with probability `1`, breaking `IdentifiableAbort 1 ε` for every `ε < 1`. -/
example :
    ∀ ε : ℝ≥0, ε < 1 →
      ¬ IdentifiableAbort 1 ε leakedDealerModel7
          (OptFunctionality.ofDeterministic fun x _ => honestInOut7 x) := by
  intro ε hε hid
  let forger : leakedDealerModel7.toRealModel.Adv {0} :=
    fun v α β j => some fun w => (v j.val w + 1, α * (v j.val w + 1) + β j.val w)
  obtain ⟨S, hS⟩ := hid.toUnanimousAbort.toWithAbort {0} (by decide) forger
  let t0 : Fin 2 → ZMod 7 := fun _ => 0
  let E : Set (ExecutionOutcome (Fin 2) (fun _ => Fin 1 → ZMod 7) {0}
      (leakedDealerModel7.toRealModel.AdvOut forger)) :=
    {o | o.honestOut 1 (by decide) = some (fun _ => (1 : ZMod 7))}
  have hall : ∀ o ∈ (leakedDealerModel7.toRealModel.exec forger t0).support, o ∈ E := by
    intro o ho
    supp_cases ho [DetectableFairModel.toRealModel_exec, leakedDealerModel7, forger] with
      ⟨_, ⟨v, hv, α, β, rfl⟩, rfl⟩
    let tr := mkPerPartyOpeningTranscript (I := ({0} : Finset (Fin 2))) v β α
      (fun j w => α * v j w + β j w)
      (fun j => some fun w => (v j.val w + 1, α * (v j.val w + 1) + β j.val w))
    have hbl : publicPerPartyMacBlame tr = none :=
      publicPerPartyMacBlame_fin2_eq_none tr fun j => by
        fin_cases j <;> simp [tr, publicPerPartyMacCheck, mkPerPartyOpeningTranscript]
    have hsum : (fun w => ∑ j : Fin 2,
        match tr.opened j with | some f => (f w).1 | none => 0) = fun _ => (1 : ZMod 7) := by
      funext w
      fin_cases w
      have hs0 : v 0 0 + v 1 0 = 0 := by
        simpa [honestInOut7, t0, Fin.sum_univ_two] using
          congrFun (ProbComp.sum_sampleAdditiveShares _ hv) 0
      have h0m : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
      have h1m : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
      simp only [tr, mkPerPartyOpeningTranscript, Fin.sum_univ_two, h0m, h1m, ↓reduceDIte]
      change v 0 0 + 1 + v 1 0 = 1
      rw [add_right_comm, hs0, zero_add]
    change (publicPerPartyMacReconstruct tr).1 = some (fun _ => (1 : ZMod 7))
    rw [publicPerPartyMacReconstruct, hbl]
    exact congrArg some hsum
  have hreal : (leakedDealerModel7.toRealModel.exec forger t0).toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator (leakedDealerModel7.toRealModel.exec forger t0) o) =
        ∑' o, leakedDealerModel7.toRealModel.exec forger t0 o := tsum_congr fun o => by
      by_cases hm : leakedDealerModel7.toRealModel.exec forger t0 o = 0
      · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
      · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff _ o).mpr hm)) _
    rw [hcongr, PMF.tsum_coe]
  have hideal : (idealExec .withAbort
      (OptFunctionality.ofDeterministic fun x _ => honestInOut7 x) {0} S t0).toOuterMeasure E =
      0 := by
    refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hE => ?_
    supp_cases ho [idealExec, idealWithAbort, OptFunctionality.ofDeterministic] with
      ⟨⟨t'C, st⟩, -, ⟨deliv, a⟩, -, rfl⟩
    change (if deliv 1 (by decide) = true then some _ else none) = some (fun _ => (1 : ZMod 7))
      at hE
    split_ifs at hE
    have h01 := congrFun (Option.some.inj hE) 0
    simp only [honestInOut7, patchOptInput, t0] at h01
    exact (by decide : (0 : ZMod 7) ≠ 1) h01
  have hclose := hS t0 E
  rw [hreal, hideal, zero_add] at hclose
  exact not_le_of_gt (show (ε : ENNReal) < 1 from ENNReal.coe_lt_one_iff.mpr hε) hclose

end UnauthOpeningAndBridgeWitness

/-! ### 5. High-depth executable `#guard` scaling, boundary, and `@[csimp]` witnesses -/

section MaterializedScalingWitnesses

private def addChainProg17 : (s : ℕ) → Program (arithSignature (ZMod 17)) 1 s
  | 0 => .empty
  | 1 => Program.empty.gate ⟨.add, ![.input 0, .input 0]⟩
  | k + 2 => (addChainProg17 (k + 1)).gate ⟨.add, ![.gate (Fin.last k), .gate (Fin.last k)]⟩

private def mixedChainProg17 : (s : ℕ) → Program (arithSignature (ZMod 17)) 1 s
  | 0 => .empty
  | 1 => Program.empty.gate ⟨.add, ![.input 0, .input 0]⟩
  | k + 2 =>
    if k % 2 = 0 then
      (mixedChainProg17 (k + 1)).gate ⟨.mul, ![.gate (Fin.last k), .input 0]⟩
    else
      (mixedChainProg17 (k + 1)).gate ⟨.add, ![.gate (Fin.last k), .gate (Fin.last k)]⟩

private def initShare17 : AuthShare 17 2 where
  delta := 0
  valShares := ![1, 2]
  macShares := ![3, 6]

private def validTriple17 : AuthTriple 17 2 where
  a := ⟨0, ![2, 1], ![6, 3]⟩
  b := ⟨0, ![1, 3], ![3, 9]⟩
  c := ⟨0, ![5, 7], ![15, 4]⟩

private def checkHighDepthAddChain (s : ℕ) (init : AuthShare 17 2) : Bool :=
  let k := s - 1
  let p := addChainProg17 (k + 1)
  let C : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨p, ![.gate (Fin.last k)]⟩
  let res := evalAuthCircuit C (fun _ => init) (fun _ => default)
  let outSh := res.outputShares 0
  let expected : ZMod 17 := init.secret * (2 : ZMod 17) ^ (k + 1)
  let I : Finset (Fin 2) := {0}
  let initC := CorruptAuthShare.ofAuthShare I init
  let sim := evalSimProgram p (fun _ => initC) (fun _ => default)
    (fun _ _ => (0, 0)) (fun _ => (0, 0))
  let gates := evalAuthProgramWith p (fun _ => init) (fun _ => default) (fun _ => (0, 0))
  let allGatesOk := (List.finRange (k + 1)).all fun idx =>
    let expIdx : ZMod 17 := init.secret * (2 : ZMod 17) ^ (idx.val + 1)
    let g := gates idx
    let sg := sim.fst idx
    (g.secret == expIdx) &&
      (g.macSum == (3 : ZMod 17) * (g.secret + g.delta)) &&
      (sg.valShares ⟨0, by decide⟩ == g.valShares 0) &&
      (sg.macShares ⟨0, by decide⟩ == g.macShares 0)
  let directAdd := Nat.iterate (fun sh => sh + sh) (k + 1) init
  (res.openedOutputs 0 == expected) &&
    (expected != init.secret) &&
    (outSh.macSum == (3 : ZMod 17) * (outSh.secret + outSh.delta)) &&
    allGatesOk &&
    (directAdd.secret == expected)

private def checkHighDepthMixedAndTamper (s : ℕ) (init : AuthShare 17 2)
    (tr : AuthTriple 17 2) : Bool :=
  let k := s - 1
  let p := mixedChainProg17 (k + 1)
  let C : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨p, ![.gate (Fin.last k)]⟩
  let honest := evalAuthCircuit C (fun _ => init) (fun _ => tr)
  let plain := C.eval (arithInterpretation (ZMod 17)) (fun _ => init.secret) 0
  let tampered := evalAuthCircuitWith C (fun _ => init) (fun _ => tr)
    (fun g => if g.val.val == 1 then (1, 0) else (0, 0)) (fun _ => 0)
  let I : Finset (Fin 2) := {0}
  let initC := CorruptAuthShare.ofAuthShare I init
  let complMsgs : ProgramMulGate p → (Iᶜ : Finset (Fin 2)) → ZMod 17 × ZMod 17 := fun g j =>
    ((honest.dShares g).valShares j.val, (honest.eShares g).valShares j.val)
  let sim := evalSimProgram p (fun _ => initC) (fun _ => tr.restrict I)
    complMsgs (fun _ => (0, 0))
  let simLast := sim.fst (Fin.last k)
  (honest.openedOutputs 0 == plain) &&
    (plain != init.secret) &&
    ((honest.outputShares 0).macSum ==
      (3 : ZMod 17) * ((honest.outputShares 0).secret + (honest.outputShares 0).delta)) &&
    (simLast.valShares ⟨0, by decide⟩ == (honest.outputShares 0).valShares 0) &&
    (simLast.macShares ⟨0, by decide⟩ == (honest.outputShares 0).macShares 0) &&
    -- Negative check: nonzero multiplication mask shift alters output while keeping MAC valid.
    (tampered.openedOutputs 0 != plain) &&
    ((tampered.outputShares 0).macSum ==
      (3 : ZMod 17) * ((tampered.outputShares 0).secret + (tampered.outputShares 0).delta))

private def checkShareOpsRuntime (init : AuthShare 17 2) : Bool :=
  let negS := -init
  let subS := init - negS
  let smulS := (5 : ZMod 17) • init
  let constS := AuthShare.addConst 4 init
  let tamperOk := init.tamperParty 0 2 6
  let tamperBad := init.tamperParty 0 2 1
  let I : Finset (Fin 2) := {0}
  let c0 := CorruptAuthShare.ofAuthShare I init
  let cSmul := CorruptAuthShare.smul 5 c0
  let cConst := CorruptAuthShare.addConst 4 c0
  (negS.secret == -init.secret) &&
    (negS.valShares 0 == -init.valShares 0) &&
    (negS.valShares 1 == -init.valShares 1) &&
    (negS.macSum == (3 : ZMod 17) * (negS.secret + negS.delta)) &&
    (subS.secret == init.secret + init.secret) &&
    (smulS.secret == 5 * init.secret) &&
    (constS.secret == init.secret + 4) &&
    (tamperOk.valShares 0 == init.valShares 0 + 2) &&
    (tamperOk.valShares 1 == init.valShares 1) &&
    (tamperOk.macShares 0 == init.macShares 0 + 6) &&
    (tamperOk.macSum == (3 : ZMod 17) * (tamperOk.secret + tamperOk.delta)) &&
    (tamperBad.secret == init.secret + 2) &&
    (tamperBad.macSum != (3 : ZMod 17) * (tamperBad.secret + tamperBad.delta)) &&
    (cSmul.valShares ⟨0, by decide⟩ == smulS.valShares 0) &&
    (cConst.valShares ⟨0, by decide⟩ == constS.valShares 0) &&
    (cConst.delta == constS.delta)

private def checkZeroBoundaries : Bool :=
  let C0 : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨.empty, ![.input 0]⟩
  let r0 := evalAuthCircuitWith C0 (fun _ => initShare17) (fun g => g.val.elim0)
    (fun g => g.val.elim0) (fun _ => 2)
  let Cempty : Circuit (arithSignature (ZMod 17)) 1 1 := ⟨addChainProg17 4, ![.gate (Fin.last 3)]⟩
  let zeroPartyIn : Fin 1 → AuthShare 17 0 := fun _ => ⟨0, Fin.elim0, Fin.elim0⟩
  let rEmpty := evalAuthCircuit Cempty zeroPartyIn (fun _ => default)
  let sim0 := evalSimProgram (I := (∅ : Finset (Fin 0))) (addChainProg17 4)
    (fun _ => ⟨0, fun i => i.val.elim0, fun i => i.val.elim0⟩)
    (fun _ => default) (fun _ j => j.val.elim0) (fun _ => (0, 0))
  (r0.openedOutputs 0 == 5) && (rEmpty.openedOutputs 0 == 0) &&
    ((sim0.fst (Fin.last 3)).delta == 0)

#guard checkHighDepthAddChain 35 initShare17
#guard checkHighDepthAddChain 67 initShare17
#guard checkHighDepthMixedAndTamper 35 initShare17 validTriple17
#guard checkHighDepthMixedAndTamper 67 initShare17 validTriple17
#guard checkShareOpsRuntime initShare17
#guard checkZeroBoundaries

/-- Positive witness checking that `evalAuthProgramGates` agrees pointwise with
`Vector.ofFn (evalAuthProgramWith ...)` on the concrete `ZMod 7` circuit `C7`. -/
example :
    evalAuthProgramGates C7.program inputs7 triples7 (fun _ => (0, 0)) =
      Vector.ofFn (evalAuthProgramWith C7.program inputs7 triples7 (fun _ => (0, 0))) := by
  have h : evalAuthProgramWithImpl C7.program inputs7 triples7 (fun _ => (0, 0)) =
      evalAuthProgramWith C7.program inputs7 triples7 (fun _ => (0, 0)) := by
    rw [← evalAuthProgramWith_eq_evalAuthProgramWithImpl]
  refine Vector.ext fun k hk => ?_
  simpa [evalAuthProgramWithImpl, Thunk.get] using congrFun h ⟨k, hk⟩

/-- Negative boundary witness: mismatched party tampering via `tamperPartyImpl` breaks
`AuthShare.Valid alpha7`, while nonzero `mulShifts` in `evalAuthCircuitWithImpl` shifts the
opened output of `C7` away from `C7.eval`. -/
example :
    ¬ (AuthShare.tamperPartyImpl (inputs7 0) 0 1 0).Valid alpha7 ∧
    (AuthShare.tamperPartyImpl (inputs7 0) 0 1 alpha7).Valid alpha7 ∧
    (evalAuthCircuitWithImpl C7 inputs7 triples7
        (fun g => if g.val.val = 0 then (1, 0) else (0, 0)) (fun _ => 0)).openedOutputs 0 ≠
      C7.eval (arithInterpretation (ZMod 7)) ![2, 4, 1] 0 := by
  rw [← AuthShare.tamperParty_eq_tamperPartyImpl, ← evalAuthCircuitWith_eq_evalAuthCircuitWithImpl]
  have hvalid0 : (inputs7 0).Valid alpha7 := mkShare3_valid ..
  refine ⟨?_, ?_, by decide⟩
  · rw [AuthShare.valid_tamperParty_iff hvalid0]
    decide
  · rw [AuthShare.valid_tamperParty_iff hvalid0]
    decide

end MaterializedScalingWitnesses

end CslibFrontierTests.Crypto.MPCSPDZCircuit
