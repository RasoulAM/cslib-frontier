/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.HelperOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCompleteness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Cost
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.EquivCore
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.PurePolyTime
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Completeness
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.HComMulSound
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2CircuitFamilyOfHCom2
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.MaliciousGMW2WordOfBitOTExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimOneCorrupt
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWCircuitFamilyOfDolevStrongBitOT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.Concrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.CircuitFamily.HybridPPT
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.PolyTimeSFETwoParty
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.ExecCut
import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.MaskConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.AndWordState -- shake: keep
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.PPT.CompAdversaryCap
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# UC GMW 2PC, receiver AND, OT-completeness malicious GMW, and helper OT tests
-/

set_option linter.privateModule false

/-!
## Behavioral tests for `UC.GMW2PC` hybrid protocol and active-OT separation

Tests concrete Boolean circuit evaluation (`andCircuit`, 4-gate `xorCircuit`, asymmetric
distinct-output `asymAndNotCircuit`), additive wire-share stepping (`stepLocalGate`,
`stepPrepMulGate`, `stepFinishMulGate`), `readView` honesty boundaries, repeated and out-of-order
request no-ops, symmetric mid-gate OT abort behavior, and the `C = {1}` active deadlock.
-/
namespace CslibFrontierTests.Crypto.UCGMW2PCProtocol

open Cslib Cslib.Circuits Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC
open Cslib.Crypto.Protocols.MPC (circuitFunctionality)

/-- Helper packing two single-bit party inputs into `Fin 2 → BitString 1`. -/
private def pairBit (a b : Bool) : Fin 2 → BitString 1 :=
  fun i _ => if i = 0 then a else b

/-- 2-gate asymmetric circuit delivering distinct outputs per party: party `0` gets `a ∧ b`
(gate `0`), party `1` gets `¬(a ∧ b)` (gate `1`). -/
private def asymAndNotCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0 else w1⟩
    p1.gate ⟨Boolean.Op.not, fun _ => .gate 0⟩
  outputs := fun outIdx =>
    if (finProdFinEquiv.symm outIdx).1 = 0 then .gate 0 else .gate 1

/-- 4-gate De Morgan XOR circuit `(a ∨ b) ∧ ¬(a ∧ b)`. -/
private def xorCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 4
  program :=
    let w0 : Wire (2 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let p1 : Program Boolean.signature (2 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.or, fun j => if j = 0 then w0 else w1⟩
    let p2 : Program Boolean.signature (2 * 1) 2 :=
      p1.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0.castSucc else w1.castSucc⟩
    let p3 : Program Boolean.signature (2 * 1) 3 :=
      p2.gate ⟨Boolean.Op.not, fun _ => .gate 1⟩
    p3.gate ⟨Boolean.Op.and, fun j => if j = 0 then .gate 0 else .gate 2⟩
  outputs := fun _ => .gate 3

-- `andCircuit` computes Boolean conjunction for both parties on all four input pairs.
example (a b : Bool) (i : Fin 2) :
    circuitFunctionality 2 1 1 andCircuit (pairBit a b) i 0 = (a && b) := by
  cases a <;> cases b <;> fin_cases i <;> rfl

-- Stepping `xorCircuit` gate-by-gate using `stepPrepMulGate`, `stepFinishMulGate`, and
-- `stepLocalGate` reconstructs `a ⊕ b` for every input pair and mask pair.
example (a b m₀ m₁ : Bool) (i : Fin 2) :
    let w0 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) xorCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin xorCircuit.size := ⟨0, by decide⟩
    let g1 : Fin xorCircuit.size := ⟨1, by decide⟩
    let g2 : Fin xorCircuit.size := ⟨2, by decide⟩
    let g3 : Fin xorCircuit.size := ⟨3, by decide⟩
    let st0 : GMWState 1 xorCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t00 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t01 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .or w0 w1
      (some (.delivered t00)) (some (.delivered t01))
    let p1 := stepPrepMulGate st1 g1 w0 w1 false true
    let t10 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st1.wireShare1 w1)
    let t11 := ((p1.gateOTSent g1).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st1.wireShare1 w0)
    let st2 := stepFinishMulGate p1 g1 .and w0 w1
      (some (.delivered t10)) (some (.delivered t11))
    let st3 := stepLocalGate xorCircuit st2 (show (2 : ℕ) < 4 by decide)
    let p3 := stepPrepMulGate st3 g3 (.gate g0) (.gate g2) true true
    let t30 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st3.wireShare1 (.gate g2))
    let t31 := ((p3.gateOTSent g3).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st3.wireShare1 (.gate g0))
    let st4 := stepFinishMulGate p3 g3 .and (.gate g0) (.gate g2)
      (some (.delivered t30)) (some (.delivered t31))
    st4.ctrl.gateDone = 4 ∧ st4.reconstructOutput xorCircuit i 0 = xor a b := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;> fin_cases i <;> exact ⟨rfl, rfl⟩

-- `readView` boundary witness: in `gmwHybrid andCircuit` at `C = {0}`, `readView 1` (honest party)
-- returns `GMWNetR.view none`, while `readView 0` (corrupted party) returns `some (.party0 _)`.
example (κ : ℕ) (s : GMWState 1 andCircuit.size) :
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 1))).run s =
      pure (.view none, s)) ∧
    (((gmwHybrid andCircuit κ {0}).handle (.inr (.readView 0))).run s =
      pure (.view (some (s.extractView andCircuit 0)), s)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_right (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)))]
  · dsimp only [gmwHybrid, StateT.run]
    rw [ite_eq_left (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))]

-- Asymmetric distinct-output circuit: `reconstructOutput` agrees with `circuitFunctionality` on
-- distinct per-party outputs (`a ∧ b` for party `0`, `¬(a ∧ b)` for party `1`).
example (a b m₀ m₁ : Bool) :
    let w0 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) asymAndNotCircuit.size := .input (finProdFinEquiv (1, 0))
    let g0 : Fin asymAndNotCircuit.size := ⟨0, by decide⟩
    let st0 : GMWState 1 asymAndNotCircuit.size :=
      { ctrl := { inMask := fun p => some fun _ => if p = 0 then m₀ else m₁ }
        inputs := fun p => some fun _ => if p = 0 then a else b }
    let p0 := stepPrepMulGate st0 g0 w0 w1 true false
    let t0 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).first.select
      (st0.wireShare1 w1)
    let t1 := ((p0.gateOTSent g0).getD ⟨⟨false, false⟩, ⟨false, false⟩⟩).second.select
      (st0.wireShare1 w0)
    let st1 := stepFinishMulGate p0 g0 .and w0 w1
      (some (.delivered t0)) (some (.delivered t1))
    let st2 := stepLocalGate asymAndNotCircuit st1 (show (1 : ℕ) < 2 by decide)
    let stDel0 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 0 true } }
    let stDel1 : GMWState 1 asymAndNotCircuit.size :=
      { st2 with ctrl := { st2.ctrl with delivered := Function.update st2.ctrl.delivered 1 true } }
    st2.reconstructOutput asymAndNotCircuit 0 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 0 0 ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 =
      circuitFunctionality 2 1 1 asymAndNotCircuit (pairBit a b) 1 0 ∧
    st2.reconstructOutput asymAndNotCircuit 0 0 = (a && b) ∧
    st2.reconstructOutput asymAndNotCircuit 1 0 = !(a && b) ∧
    (match stDel0.extractView asymAndNotCircuit 0, stDel0.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        (v0.peerOutShare.map fun p => xor (st2.wireShare0 (.gate g0)) (p 0)) = some (a && b) ∧
        v1.peerOutShare = none
      | _, _ => False) ∧
    (match stDel1.extractView asymAndNotCircuit 0, stDel1.extractView asymAndNotCircuit 1 with
      | .party0 v0, .party1 v1 =>
        v0.peerOutShare = none ∧
        (v1.peerOutShare.map fun p => xor (p 0) (st2.wireShare1 (.gate ⟨1, by decide⟩))) =
          some (!(a && b))
      | _, _ => False) := by
  cases a <;> cases b <;> cases m₀ <;> cases m₁ <;>
    exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

-- Repeated and out-of-order model boundaries: a second `.input` for the same party is ignored,
-- `finishMulGate` before `prepMulGate` is a no-op, and `deliverOutput` before `gateDone = size`
-- is a no-op.
example (κ : ℕ) (C : Finset (Fin 2)) (x x' : BitString 1) :
    let s1 : GMWState 1 andCircuit.size :=
      { inputs := Function.update (fun _ => none) 0 (some x) }
    (((gmwHybrid andCircuit κ C).handle (.inl (0, .input x'))).run s1 = pure (none, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr .finishMulGate)).run s1 = pure (.ack, s1)) ∧
    (((gmwHybrid andCircuit κ C).handle (.inr (.deliverOutput 0))).run s1 = pure (.ack, s1)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gmwHybrid, StateT.run]
    simp only [Function.update_self, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, handleFinishMulGate, StateT.run, GMWControl.canFinishMul]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [gmwHybrid, StateT.run, GMWControl.canDeliver, GMWControl.inputsShared]
    simp only [Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

-- Mid-gate OT abort witness (both slots): when either the first or second OT session returns
-- `some .aborted`, `stepFinishMulGate` sets `ctrl.aborted = true` and `partyOutput` returns
-- `some .aborted` for both undelivered parties.
example (o : Option (OTOutput Bool)) (s : GMWState 1 andCircuit.size)
    (hndel : ∀ i, s.ctrl.delivered i = false) (i : Fin 2) :
    let g0 : Fin andCircuit.size := ⟨0, Nat.zero_lt_one⟩
    let w0 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (2 * 1) andCircuit.size := .input (finProdFinEquiv (1, 0))
    let sAb0 := stepFinishMulGate s g0 .and w0 w1 (some .aborted) o
    let sAb1 := stepFinishMulGate s g0 .and w0 w1 o (some .aborted)
    sAb0.ctrl.aborted = true ∧ sAb0.partyOutput andCircuit i = some .aborted ∧
    sAb1.ctrl.aborted = true ∧ sAb1.partyOutput andCircuit i = some .aborted := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
  · cases o with
    | none => rfl
    | some o' => cases o' <;> rfl
  · cases o with
    | none =>
      simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]
    | some o' =>
      cases o' <;>
        simp only [stepFinishMulGate, GMWState.partyOutput, hndel i, Bool.false_eq_true, ↓reduceIte]

-- Concrete `C = {1}` active deadlock witness: even when both `fot` sessions have valid delivered
-- sender messages and receiver choices, `finishMulGate` under `gmwFotProtocol andCircuit` at
-- `C = {1}` leaves `s` unchanged (`gateDone = 0`).
example (κ : ℕ) (m₀ m₁ : BitString 1) (r sc : Bool) :
    let sIn : GMWState 1 andCircuit.size :=
      { ctrl := { inMask :=
          Function.update (Function.update (fun _ => none) 0 (some m₀)) 1 (some m₁) }
        inputs := Function.update (Function.update (fun _ => none) 0 (some fun _ => true))
          1 (some fun _ => true) }
    let sP := stepPrepMulGate sIn ⟨0, Nat.zero_lt_one⟩
      (.input (finProdFinEquiv (0, 0))) (.input (finProdFinEquiv (1, 0))) r sc
    let otDel : Fin (2 * andCircuit.size) → OTState Bool := fun _ =>
      { senderMsgs := some ⟨false, true⟩, receiverChoice := some true, delivered := true }
    Machine.closeEval
        (((corruptRouter ({1} : Finset (Fin 2)) (gmwFotProtocol andCircuit κ {1})).handle
          (.inr (.inr (.outer .finishMulGate)))).run (sP, otDel)) =
      PMF.pure (.inr (.inl .ack), (sP, otDel)) ∧ sP.ctrl.gateDone = 0 := by
  intro sIn sP otDel
  refine ⟨?_, rfl⟩
  have hmem1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
  have hcan : sP.ctrl.canFinishMul = true := rfl
  have hgd : sP.ctrl.gateDone = 0 := rfl
  have hlt : sP.ctrl.gateDone < andCircuit.size := Nat.zero_lt_one
  have hbw : binaryWires (andCircuit.program.lines ⟨0, Nat.zero_lt_one⟩) =
      some (.and, .input (finProdFinEquiv (0, 0)), .input (finProdFinEquiv (1, 0))) := rfl
  erw [closeEval_corruptRouter_inr_inr]
  dsimp only [gmwFotProtocol, composeMulti, composeFamily]
  erw [Machine.closeEval_comp_handle, multiHybridWrap_handle_inr_outer, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp, PMF.map_comp]
  dsimp only [gmwHybrid, handleFinishMulGate, StateT.run]
  rw [ite_eq_left hcan, dite_eq_left hlt,
    show (⟨sP.ctrl.gateDone, hlt⟩ : Fin andCircuit.size) = ⟨0, Nat.zero_lt_one⟩ from
      Fin.ext hgd,
    hbw]
  dsimp only
  simp only [queryOT]
  have hdrop (b : Bool) : Machine.closeEval (((corruptRouter ({1} : Finset (Fin 2))
      ((fot Bool).toProtocol κ {1})).handle (.inl (1, OTInput.query))).run
        (otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b))) =
      PMF.pure (none, otDel (GMW2PC.slot ⟨0, Nat.zero_lt_one⟩ b)) := by
    rw [corruptRouter_handle_inl_of_mem _ _ hmem1]; rfl
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop false), Function.update_eq_self]
  erw [closeEval_runFrom_sessionRouter_liftMultiParty_query_pure {1} _ _ _ _ _ _
    (hdrop true), Function.update_eq_self]
  erw [liftMultiParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

section ConcreteGMW2PC

open Cslib.Crypto
open scoped NNReal

private def nandCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) where
  size := 2
  program :=
    ((Program.empty : Program Boolean.signature (2 * 1) 0).gate
      ⟨.and, fun j => if j = 0 then .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
        else .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))⟩).gate
      ⟨.not, fun _ => .gate ⟨0, Nat.zero_lt_one⟩⟩
  outputs := fun _ => .gate ⟨1, by decide⟩

private theorem sharedInputState_wireInv {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (x : Fin 2 → BitString n) (m₀ m₁ : BitString n) (r sc : Bool) :
    GMWState.WireInv C_circ x
      { ctrl := { inMask := fun i => if i = 0 then some m₀ else some m₁ }
        inputs := fun i => some (x i)
        gateMasks := fun _ => some ⟨r, sc⟩ } where
  input0 := rfl
  input1 := rfl
  mask0 := rfl
  mask1 := rfl
  gateDone_le := Nat.zero_le _
  gate_xor_eq := fun _ hlt => nomatch hlt

example (x : Fin 2 → BitString 1) (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0N : GMWState 1 nandCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀N : Wire 2 nandCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁N : Wire 2 nandCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀N := xor r (s0N.wireShare0 w₀N && s0N.wireShare1 w₁N)
    let t₁N := xor sc (s0N.wireShare1 w₀N && s0N.wireShare0 w₁N)
    let s1N := stepFinishMulGate s0N ⟨0, Nat.zero_lt_two⟩ .and w₀N w₁N
      (some (.delivered t₀N)) (some (.delivered t₁N))
    let s2N := stepLocalGate nandCircuit s1N (by exact Nat.one_lt_two)
    s2N.reconstructOutput nandCircuit i 0 = !(x 0 0 && x 1 0) := by
  intro s0N w₀N w₁N t₀N t₁N s1N s2N
  have h0 : s0N.WireInv nandCircuit x := sharedInputState_wireInv nandCircuit x m₀ m₁ r sc
  have h1 : s1N.WireInv nandCircuit x :=
    wireInv_stepFinishMulGate nandCircuit h0 Nat.zero_lt_two
      (op := .and) (w₀ := w₀N) (w₁ := w₁N) rfl
  have h2 : s2N.WireInv nandCircuit x :=
    wireInv_stepLocalGate nandCircuit h1 (by exact Nat.one_lt_two)
  rw [gmwState_reconstructOutput_eq h2 (by dsimp only [s2N, nandCircuit]; rfl) i]
  fin_cases i <;> rfl

example (x : Fin 2 → BitString 1) (m₀ m₁ : BitString 1) (r sc : Bool) (i : Fin 2) :
    let s0A : GMWState 1 andCircuit.size :=
      { ctrl := { inMask := fun j => if j = 0 then some m₀ else some m₁ }
        inputs := fun j => some (x j)
        gateMasks := fun _ => some ⟨r, sc⟩ }
    let w₀A : Wire 2 andCircuit.size := .input (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))
    let w₁A : Wire 2 andCircuit.size := .input (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)))
    let t₀A := xor r (s0A.wireShare0 w₀A && s0A.wireShare1 w₁A)
    let t₁A := xor sc (s0A.wireShare1 w₀A && s0A.wireShare0 w₁A)
    let s1A := stepFinishMulGate s0A andGate0 .and w₀A w₁A
      (some (.delivered t₀A)) (some (.delivered t₁A))
    s1A.reconstructOutput andCircuit i 0 = (x 0 0 && x 1 0) := by
  intro s0A w₀A w₁A t₀A t₁A s1A
  have h0 : s0A.WireInv andCircuit x := sharedInputState_wireInv andCircuit x m₀ m₁ r sc
  have h1 : s1A.WireInv andCircuit x :=
    wireInv_stepFinishMulGate andCircuit h0 Nat.zero_lt_one
      (op := .and) (w₀ := w₀A) (w₁ := w₁A) rfl
  rw [gmwState_reconstructOutput_eq h1 rfl i]
  fin_cases i <;> rfl

example (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) ActiveNetQ ActiveNetR)
    (pD : Polynomial ℕ) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (gmwFotProtocol andCircuit))
        (ucGame (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol S)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ EmulatesDummyWithin (gmwFotProtocol andCircuit)
          (fsfe (circuitFunctionality 2 1 1 andCircuit)).toProtocol pD
          (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨not_indistinguishableWithin_gmwFot_andCircuit S ⟨0, 13, le_rfl, by norm_num⟩,
    not_emulatesDummyWithin_gmwFot_andCircuit
      (ε := fun _ _ => (1 / 2 : ℝ≥0)) ⟨0, by norm_num⟩⟩

end ConcreteGMW2PC

end CslibFrontierTests.Crypto.UCGMW2PCProtocol


/-! ## Receiver-output AND execution witnesses -/

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

private abbrev real (C : Finset (Fin 2)) :=
  corruptRouter C (compose inOT (fot Bool).toProtocol 0 C)

private abbrev port := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR

private def raw (i : Fin 2) (x : OTInput Bool) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inl (i, x))))

private def schedule (cmd : OTBackdoor) : ProbOracleComp port NetR :=
  queryAdv (.inr (.inr (.inr cmd)))

-- The ideal computes the truth table, and the all-honest OT execution delivers a true result.
example (a b : Bool) :
    let s : SFEState 2 Bool :=
      { inputs := fun i => some (if i = 0 then a else b), delivered := fun i => decide (i = 1) }
    (functionality.onInput 1 .query).run s = pure (some (.output (a && b)), s) := rfl

example :
    (real ∅).run (do
      let _ ← queryParty 0 (.input true)
      let _ ← queryParty 1 (.input true)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output true)) := rfl

-- A corrupted sender can set its first entry to one. An honest receiver choosing zero masks it.
example :
    (real {0}).run (do
      let _ ← raw 0 (.send ⟨true, false⟩)
      let _ ← queryParty 1 (.input false)
      let _ ← schedule .deliver
      queryParty 1 .query) = pure (some (.output false)) := rfl

-- The simulator replays the raw first entry when both parties are corrupt.
private def bothCorrupt : ProbOracleComp port NetR := do
  let _ ← raw 0 (.send ⟨true, false⟩)
  let _ ← raw 1 (.choose false)
  let _ ← schedule .deliver
  raw 1 .query

example :
    (real {0, 1}).run bothCorrupt = pure (.inr (.inr (.inl (some (.delivered true))))) ∧
    (execMachine functionality.toProtocol simulator 0 {0, 1}).run bothCorrupt =
      pure (.inr (.inr (.inl (some (.delivered true))))) := ⟨rfl, rfl⟩

-- Replacing the raw table cannot overwrite the simulator's first entry.
example : (((simulator 0 {0, 1}).handle (.inr (.inr (.inl (0, .send ⟨false,true⟩))))).run
    { firstEntry := some true, choice := some false }) =
    (do
      let _ ← queryNet (.inl (0, .input true))
      return (.inr (.inr (.inl none)), { firstEntry := some true, choice := some false })) := rfl

-- Releasing then aborting preserves a previously delivered honest receiver output.
example : (functionality.onBackdoor .abort).run
    { inputs := fun _ => some true, delivered := fun i => decide (i = 1) } =
    pure (.ack, { inputs := fun _ => some true, delivered := fun i => decide (i = 1) }) := rfl

-- Abort before either input is visible only at the receiver, even after a release attempt.
example :
    (real ∅).run (do
      let _ ← schedule .abort
      let _ ← schedule .deliver
      let sender ← queryParty 0 .query
      let receiver ← queryParty 1 .query
      return (sender, receiver)) = pure (none, some .aborted) := rfl

end Cslib.Crypto.Protocols.UC.ReceiverAnd

/-!
## Three-party helper-assisted UC 1-out-of-2 OT tests

Concrete boundary witnesses for `Cslib.Crypto.Protocols.UC.HelperOT` over `ZMod 7`:

1. Computable checks on `HelperOTState.effectivePair` and `HelperOTState.effectiveToken`.
2. Executions of `helperOTProtocol` under `dummyAdversary`: honest transfer (`false ↦ m₀`,
   `true ↦ m₁`), polling before delivery (`none`), explicit `.abort` (`some .aborted`), a corrupted
   receiver (`C = {1}`) decrypting its selected message, and a corrupted sender (`C = {0}`) whose
   injected ciphertext the honest receiver decrypts.
-/
namespace CslibFrontierTests.Crypto.UCHelperOT

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HelperOT Cslib.Probability

/-! ### Effective setup material (`ZMod 7`) -/

/-- An honest helper's setup material is its own draw; a corrupted helper's is its injection. -/
theorem effective_setup_zmod7 :
    ({ helperPair := some ⟨3, 4⟩, helperTau := true,
        corruptPairH2S := some ⟨1, 6⟩,
        corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair ∅ =
        some ⟨3, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken ∅ =
        some ⟨true, 4⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectivePair {2} =
        some ⟨1, 6⟩ ∧
      ({ helperPair := some ⟨3, 4⟩, helperTau := true,
          corruptPairH2S := some ⟨1, 6⟩,
          corruptTokH2R := some ⟨false, 1⟩ } : HelperOTState (ZMod 7)).effectiveToken {2} =
        some ⟨false, 1⟩ := by
  simp [OTMessages.select, HelperOTState.effectivePair, HelperOTState.effectiveToken]

/-! ### Executions under `dummyAdversary` (`ZMod 7`) -/

/-- Honest 1-out-of-2 OT environment checking receiver decryption equals `msgs.select b`. -/
noncomputable def honestOTEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
  | _ => return false

/-- Environment polling receiver `1` before `deliverS2R` arrives. -/
noncomputable def preDeliveryEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | none => return true
  | _ => return false

/-- Environment invoking explicit `.abort` prior to `deliverS2R` and polling receiver `1`. -/
noncomputable def abortEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.abort))
  let r : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
  match r with
  | some OTOutput.aborted => return true
  | _ => return false

/-- Corrupted-receiver (`C = {1}`) environment extracting `msgs.select b` via `deliverH2R` and
`corruptR2S`. -/
noncomputable def corruptReceiverEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (0, OTInput.send ⟨m₀, m₁⟩))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let tokR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  match tokR with
  | Sum.inr (HelperOTNetR.helperToken (some tok)) =>
    let _ ← ProbOracleComp.query (Sum.inr (Sum.inr (HelperOTNetQ.corruptR2S (xor b tok.tau))))
    let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverS2R))
    match pairR with
    | Sum.inr (HelperOTNetR.pairMsg (some c)) =>
      return decide (c.select b - tok.mask = if b then m₁ else m₀)
    | _ => return false
  | _ => return false

/-- Corrupted-sender (`C = {0}`) environment encrypting `(m₀, m₁)` into `corruptS2R` using the
leaked setup pair and masked bit `d`. -/
noncomputable def corruptSenderEnv (m₀ m₁ : ZMod 7) (b : Bool) :
    Environment 3 (OTInput (ZMod 7)) (OTOutput (ZMod 7))
      (RoutedNetQ 3 (OTInput (ZMod 7)) (HelperOTNetQ (ZMod 7)))
      (RoutedNetR (OTOutput (ZMod 7)) (HelperOTNetR (ZMod 7))) := fun _ _ => do
  let _ ← ProbOracleComp.query (Sum.inl (1, OTInput.choose b))
  let _ ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2R))
  let pairR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverH2S))
  let bitR ← ProbOracleComp.query (Sum.inr (Sum.inr HelperOTNetQ.deliverR2S))
  match pairR, bitR with
  | Sum.inr (HelperOTNetR.helperPair (some r)), Sum.inr (HelperOTNetR.bitMsg (some d)) =>
    let _ ← ProbOracleComp.query
      (Sum.inr (Sum.inr (HelperOTNetQ.corruptS2R ⟨r.select d + m₀, r.select (!d) + m₁⟩)))
    let outR : Option (OTOutput (ZMod 7)) ← ProbOracleComp.query (Sum.inl (1, OTInput.query))
    match outR with
    | some (OTOutput.delivered msg) => return decide (msg = if b then m₁ else m₀)
    | _ => return false
  | _, _ => return false

private theorem eval_setup_const (f : ZMod 7 → ZMod 7 → Bool → PMF Bool)
    (hf : ∀ r0 r1 tau, f r0 r1 tau = PMF.pure true) :
    (PMF.uniformOfFintype (ZMod 7)).bind (fun r0 =>
      (PMF.uniformOfFintype (ZMod 7)).bind fun r1 =>
        (PMF.uniformOfFintype Bool).bind fun tau => f r0 r1 tau) = PMF.pure true := by
  simp only [hf, PMF.bind_const]

/-- Honest execution (`m₀ = 2, m₁ = 5`) succeeds with probability `1` for both choice bits. -/
theorem honest_zmod7_exec (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 false) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 true) κ z).eval = PMF.pure true := by
  have hrun (b : Bool) :
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (honestOTEnv 2 5 b) κ z).eval = PMF.pure true := by
    rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      honestOTEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none, decide_false,
          Bool.false_or, Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map,
          ProbComp.eval_map, StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases b <;> cases tau <;>
      simp [OTMessages.select, add_comm]
  exact ⟨hrun false, hrun true⟩

/-- Polling before delivery returns `none`, and `.abort` yields `some .aborted`. -/
theorem pre_delivery_and_abort_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (preDeliveryEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) ∅
        (abortEnv 2 5 true) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      preDeliveryEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure, Machine.closeProgram_pure,
          ProbComp.eval_pure, PMF.bind_const, StateT.run]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol, abortEnv]
    simp only [Finset.notMem_empty, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.notMem_empty, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.not_false, Bool.false_or,
          Bool.or_false, Bool.false_eq_true, map_pure, pure_bind, Machine.runFrom_pure,
          Machine.closeProgram_pure, ProbComp.eval_pure, PMF.bind_const, StateT.run]

/-- A corrupted receiver (`C = {1}`) decrypts its selected message from the helper token, and a
corrupted sender (`C = {0}`) gets its injected ciphertext decrypted by the honest receiver. -/
theorem corrupt_parties_zmod7 (κ : ℕ) (z : List Bool) :
    (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {1}
        (corruptReceiverEnv 2 5 true) κ z).eval = PMF.pure true ∧
      (exec (helperOTProtocol (ZMod 7)) (dummyAdversary 3 _ _) {0}
        (corruptSenderEnv 2 5 false) κ z).eval = PMF.pure true := by
  constructor
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptReceiverEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.false_or, Bool.false_eq_true, map_pure, pure_bind,
          Machine.closeProgram_map, ProbComp.eval_map, StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases tau <;> simp [OTMessages.select]
  · rw [exec_dummyAdversary]
    dsimp only [Machine.run, Machine.link, corruptRouter, routeNet, helperOTProtocol,
      corruptSenderEnv]
    simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Machine.closeProgram_bind,
      Machine.closeProgram_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    dsimp only [helperOTPartyStep, helperOTNetStep, HelperOTState.effectivePair,
      HelperOTState.effectiveToken, HelperOTState.receiverOut]
    repeat
      first
      | simp only [Machine.runFrom_bind, Machine.runFrom_query, StateT.run_map]
      | simp only [Finset.mem_singleton, Fin.reduceEq, ↓reduceIte, Option.isNone_none,
          Option.map_some, decide_false, Bool.not_true, Bool.false_or, Bool.or_false,
          Bool.false_eq_true, map_pure, pure_bind, Machine.closeProgram_map, ProbComp.eval_map,
          StateT.run]
    refine eval_setup_const _ fun r0 r1 tau => ?_
    cases tau <;> simp [OTMessages.select]

end CslibFrontierTests.Crypto.UCHelperOT

/-!
## Concrete UC security, composition, and separations for `OTCompleteness.MaliciousGMW`
-/
namespace CslibFrontierTests.Crypto.OTCompletenessConcrete

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open scoped NNReal

private example :
    let AAuth : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
        (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    let ρStatic : HybridProtocol 2 Unit Unit Unit Unit
        (SFEInput (BitString 1)) (SFEOutput (BitString 1)) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle := fun
          | .inl _ => pure none
          | .inr _ => pure () }
    let AStatic : ExecAdversary 2 Unit Unit (Unit ⊕ GMWAuthRealQ 2 1)
        (Unit ⊕ GMWAuthRealR 2 1) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    let ρDyn : DynHybridProtocol Unit 2 Unit Unit Unit Unit
        (SFEInput (BitString 1)) (SFEOutput (BitString 1)) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle := fun
          | .inl _ => pure none
          | .inr _ => pure () }
    let ADyn : ExecAdversary 2 Unit Unit (DynNetQ Unit Unit (GMWAuthRealQ 2 1))
        (Unit ⊕ GMWAuthRealR 2 1) Unit Unit :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure () }
    ucCompSimBound (ucCompSimBound 4 2) 1 = 29 ∧
    ucCompSimBound 9 1 = 19 ∧
    RealizesWithin (maliciousGMWAuthProtocol 2 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit))
      (Polynomial.X * Polynomial.C 5 + Polynomial.C 4) (fun _ _ _ => 0) ∧
    (∀ κ Cset, ((compSim (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
        (hybridSim (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
          (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))))) AAuth) κ Cset).IsBounded 29) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose (maliciousGMWAuthHybrid 2 1 1 andCircuit)
        (fAuthGMW 2 (gmwCap 2 1 1 andCircuit)).toProtocol) AAuth)
      (ucGame (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
        (compSim (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
          (hybridSim (dummyAdversary 2 (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
            (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))))) AAuth))
      ucWithinCalls (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucGame (UC.compose ρStatic (maliciousGMWAuthProtocol 2 1 1 andCircuit)) AStatic)
      (ucGame (UC.compose ρStatic (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (compSim (hybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) AStatic))
      ucWithinCalls (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (ucDummyGame (composeDyn ρDyn (maliciousGMWAuthProtocol 2 1 1 andCircuit)))
      (ucGame (composeDyn ρDyn (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)))
      (StaticDynRouterWithin ρDyn) (fun _ _ => 0) ∧
    (∀ κ Cset, ((compSim (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) ADyn) κ
        Cset).IsBounded 19) ∧
    Game.IndistinguishableWithin
      (ucGame (composeDyn ρDyn (maliciousGMWAuthProtocol 2 1 1 andCircuit)) ADyn)
      (ucGame (composeDyn ρDyn (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol)
        (compSim (dynHybridSim (maliciousGMWAuthSim 2 1 1 andCircuit)) ADyn))
      ucWithinCalls (fun _ _ => 0) := by
  intro AAuth ρStatic AStatic ρDyn ADyn
  have hAuth := maliciousGMWAuth_compose_auth_indistinguishableWithin 2 1 1 andCircuit
    (fAuthGMW 2 (gmwCap 2 1 1 andCircuit)).toProtocol (dummyAdversary 2 _ _)
    (qAuth := fun _ => 1) (qA := fun _ => 1)
    (fun κ C => by simpa using dummyAdversary_polyBounded 2 _ _ κ C)
    (Game.IndistinguishableWithin.refl _ ucWithinCalls)
    AAuth (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩)
  have hDyn := maliciousGMWAuth_composeDyn_indistinguishableWithin 2 1 1 andCircuit ρDyn ADyn
    (qρ := fun _ => 1) (qA := fun _ => 1)
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun q _ => by cases q <;> exact OracleComp.IsCostBounded.pure _ 1⟩)
    (fun _ _ => ⟨OracleComp.IsCostBounded.pure _ 1,
      fun _ _ => OracleComp.IsCostBounded.pure _ 1⟩)
  exact ⟨rfl, rfl,
    maliciousGMWAuth_realizesWithin 2 1 1 andCircuit,
    hAuth.1, hAuth.2,
    maliciousGMWAuth_compose_indistinguishableWithin 2 1 1 andCircuit ρStatic AStatic
      ucWithinCalls,
    maliciousGMWAuth_composeDyn_dummy_indistinguishableWithin 2 1 1 andCircuit ρDyn,
    hDyn.1, hDyn.2⟩

private example :
    let S0 : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (SFEBackdoor 2) (SFEBackdoorReply 2) (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1) :=
      fun _ _ => { State := Unit, init := pure (), handle := fun _ => pure (Sum.inl none) }
    let xTrue : Fin 2 → BitString 1 := fun _ _ => true
    let gFalse : (Fin 2 → BitString 1) → Fin 2 → BitString 1 := fun _ _ _ => false
    let envAbort := gmwAbortEnv 2 1 1 (0 : Fin 2)
    ucWithinCalls 0 2 ⟨{1}, envAbort, []⟩ ∧
    UC.advantage (maliciousGMWAuthProtocol 2 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (dummyAdversary 2 _ _) S0 {1} envAbort 0 [] = 1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (maliciousGMWAuthProtocol 2 1 1 andCircuit))
        (ucGame (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol S0)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ EmulatesDummyWithin (maliciousGMWAuthProtocol 2 1 1 andCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol 0
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    UC.advantage (maliciousGMWAuthProtocol 2 1 1 andCircuit) (fsfe gFalse).toProtocol
      (dummyAdversary 2 _ _) S0 ∅ (maliciousGMWAuthHonestEnv 2 1 1 andCircuit xTrue 0) 0 [] = 1 ∧
    ¬ Game.IndistinguishableWithin
        (ucDummyGame (maliciousGMWAuthProtocol 2 1 1 andCircuit))
        (ucGame (fsfe gFalse).toProtocol S0)
        ucWithinCalls (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Realizes (maliciousGMWAuthProtocol 2 1 1 andCircuit) (fsfe gFalse) := by
  intro S0 xTrue gFalse envAbort
  have h0 : ∀ q sS, ProbOracleComp.IsQueryBounded (((S0 0 {1}).handle q).run sS) 0 :=
    fun _ _ => OracleComp.IsCostBounded.pure _ 0
  have hne : gFalse xTrue 0 ≠ MPC.circuitFunctionality 2 1 1 andCircuit xTrue 0 := by
    intro h
    have h0' := congrFun h 0
    revert h0'
    decide
  exact ⟨gmwAbortEnv_withinCalls {1} 0 [] le_rfl,
    advantage_gmwAbortEnv_zeroCall_eq_one andCircuit S0 (by decide)
      (Finset.singleton_nonempty 1) h0 [],
    not_indistinguishableWithin_maliciousGMWAuth_zeroCall (κ := 0) andCircuit S0
      (by decide) (Finset.singleton_nonempty 1) []
      (gmwAbortEnv_withinCalls (κ := 0) {1} 0 [] le_rfl) h0 (by norm_num),
    not_emulatesDummyWithin_maliciousGMWAuth_overhead_zero (by decide) andCircuit ⟨0, by norm_num⟩,
    advantage_maliciousGMWAuth_wrongSFE_eq_one andCircuit gFalse S0 xTrue 0 hne 0 [],
    not_indistinguishableWithin_maliciousGMWAuth_wrongSFE (κ := 0)
      (r := 2 + (gmwWireSpec 2 1 1 andCircuit).length +
        (gmwPartyOpenWires 2 1 1 andCircuit 0).length + 1)
      andCircuit gFalse S0 xTrue 0 hne []
      (maliciousGMWAuthHonestEnv_isQueryBounded 2 1 1 andCircuit xTrue 0 0 [])
      (by norm_num),
    not_realizes_maliciousGMWAuth_wrongSFE andCircuit gFalse xTrue 0 hne⟩

private example (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1)) :
    let M := gmwCapVal 2 1 1 C
    (Probability.IsPPTOn (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (IdealFunctionality.wordStep (authGMWPartyPort 2)
        (WordCodec.ofDecoder (boundedAuthStateDecoder 2 4))
        fun q => (fAuthGMWBounded 2 4).onInput q.1 q.2)) ∧
    (Probability.IsPPTOn (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
      (IdealFunctionality.wordStep (authGMWBackPort 2)
        (WordCodec.ofDecoder (boundedAuthStateDecoder 2 4))
        (fAuthGMWBounded 2 4).onBackdoor)) ∧
    (let codec := fun _ _ => WordCodec.ofDecoder (Turing.MultiTapeTM.Decoder.bitString 2)
     let iI := WordInterface.net (authGMWPartyPort 2)
     let iE := WordInterface.protocol (sfePartyPort 2 1 1)
       (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)
     Probability.IsOraclePPTOn
       (Probability.encHandlerCall (encPPTParam 2) (Turing.MultiTapeTM.encFinite iE.Channel)
         Cslib.Encoding.encBits)
       (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
       fun x => wordHandle (maliciousGMWAuthHybrid 2 1 1 C) iI iE codec x.1 x.2.1 x.2.2) ∧
    (let codec := fun _ _ => WordCodec.ofDecoder (boundedAuthStateDecoder 2 M)
     let iI := WordInterface.net (gmwAuthIdealNetPort 2 1 1)
     let iE := WordInterface.net (gmwAuthRealNetPort 2 1 1)
     Probability.IsOraclePPTOn
       (Probability.encHandlerCall (encPPTParam 2) (Turing.MultiTapeTM.encFinite iE.Channel)
         Cslib.Encoding.encBits)
       (Cslib.Encoding.encProd Cslib.Encoding.encBits Cslib.Encoding.encBits)
       fun x =>
         wordHandle (maliciousGMWAuthSim 2 1 1 C) iI iE codec x.1 x.2.1 x.2.2) :=
  ⟨fAuthGMWBounded_onInput_isPPT_of_fixedFinite 2 4,
    fAuthGMWBounded_onBackdoor_isPPT_of_fixedFinite 2 4,
    maliciousGMWAuthHybrid_handle_isOraclePPT_of_fixedFinite 2 1 1 C,
    maliciousGMWAuthSim_handle_isOraclePPT_of_fixedFinite 2 1 1 C⟩

-- Temporary `module` usability clients for the exports of `MaliciousGMW.Certificates` and
-- `MaliciousGMW.Realize` that have no library client yet.
private example
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature (2 * 1) (2 * 1))
    {Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (GMWAuthRealQ 2 1) (GMWAuthRealR 2 1)}
    (hZ : Z.IsPPT (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)) :
    Adversary.IsPPT (maliciousGMWAuthSim 2 1 1 C) (gmwAuthIdealNetPort 2 1 1)
      (gmwAuthRealNetPort 2 1 1) ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthSource 2 1 1 _ _) (maliciousGMWAuthTarget 2 1 1 _ _)
      (maliciousGMWAuthProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthSource 2 1 1 _ _) (maliciousGMWAuthTarget 2 1 1 _ _)
      (maliciousGMWAuthBoundedProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) (gmwAuthRealNetPort 2 1 1)
      (maliciousGMWAuthExecCutSource 2 1 1 (gmwAuthRealNetPort 2 1 1))
      (maliciousGMWAuthExecCutTarget 2 1 1 C (gmwAuthRealNetPort 2 1 1))
      (maliciousGMWAuthProtocol 2 1 1 C)
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol ∧
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
      exec (maliciousGMWAuthProtocol 2 1 1 C) (dummyAdversary 2 _ _) ∅ Z κ z) ∧
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool (fun κ z =>
      exec (fsfe (MPC.circuitFunctionality 2 1 1 C)).toProtocol
        (compSim (maliciousGMWAuthSim 2 1 1 C) (dummyAdversary 2 _ _)) ∅ Z κ z) :=
  let ctl := gmwAuthRealNetPort 2 1 1
  let hA : (maliciousGMWAuthExecCutSource 2 1 1 ctl).Eligible ctl (dummyAdversary 2 _ _) :=
    ⟨Adversary.isPPT_dummyAdversary 2 ctl, Machine.isReplyBounded_id (WordInterface.net ctl)⟩
  ⟨maliciousGMWAuthSim_isPPT_of_fixedFinite 2 1 1 C,
    maliciousGMWAuth_emulatesOn 2 1 1 C ctl,
    maliciousGMWAuthBounded_emulatesOn 2 1 1 C ctl,
    maliciousGMWAuth_emulatesOn_execCut 2 1 1 C ctl,
    isPPT_real_exec_maliciousGMWAuth 2 1 1 C ctl hA ∅ ⟨hZ, trivial⟩,
    isPPT_ideal_exec_maliciousGMWAuth 2 1 1 C ctl hA ∅ ⟨hZ, trivial⟩⟩

private example :
    (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).IsPPT
      (sfePartyPort 2 1 1) (sfeBackPort 2) ∧
    (maliciousGMWAuthHybrid 2 1 1 andCircuit).IsPPT (sfePartyPort 2 1 1)
      (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)
      (authGMWPartyPort 2) ∧
    Machine.IsReplyBounded (maliciousGMWAuthHybrid 2 1 1 andCircuit)
      (WordInterface.net (authGMWPartyPort 2))
      (WordInterface.protocol (sfePartyPort 2 1 1)
        (WordPort.ofDecoder Turing.MultiTapeTM.Decoder.unit Turing.MultiTapeTM.Decoder.unit)) :=
  ⟨fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 andCircuit,
    maliciousGMWAuthHybrid_isPPT_of_fixedFinite 2 1 1 andCircuit,
    maliciousGMWAuthHybrid_isReplyBounded 2 1 1 andCircuit⟩

/-- Smoke test for both-honest exact simulation of `authGMW2Protocol`: bounded simulator, zero
UC advantage, and non-vacuous concrete execution distribution matching `fAuthGMW`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .commitInput 0 0 true))
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .queryWire 0))
      pure (r == some .wireReady)
    (authGMW2Sim cap).PolyBounded 3 ∧
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) ∅ Z 0 [] = 0 ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅ Z 0 []).eval = PMF.pure false := by
  intro cap Z
  have hEq :
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅ Z 0 []).eval =
        (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) ∅ Z 0 []).eval :=
    eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0) (Finset.notMem_empty 1) Z []
  refine ⟨authGMW2Sim_polyBounded cap, ?_, ?_⟩
  · rw [UC.advantage, hEq, Game.advantage_self]
  · rw [hEq]
    dsimp only [exec]
    rw [Machine.eval_run_eq_bind_closeEval]
    let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).State := (sS, sF)
    have hinit :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).init.eval =
          PMF.pure (mkSt (AGMWSimState.init 1 ∅) { cap := 1 }) := by
      dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        Finset.not_nonempty_empty, decide_false]
    have hstep (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
        Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 ∅).handle
          (.inl (i, x))).run (mkSt sS sF)) =
          PMF.pure ((sF.onInput i x).1, mkSt sS (sF.onInput i x).2) := by
      refine (closeEval_authGMW2Ideal_party cap 0 ∅ i x sS sF).trans ?_
      rw [ite_eq_right (Finset.notMem_empty i)]
      rfl
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [Z]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp [AuthGMWState.onInput]

/-- Smoke test for `authGMW2HonestEnv` and `eval_exec_authGMW2HonestEnv`: verifies threshold
completeness (`6 ≤ cap κ`), ideal-world agreement via `authGMW2Sim`, and `0` UC advantage on
concrete honest executions at `cap := fun _ => 6`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 6
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅
        (authGMW2HonestEnv true true) 0 []).eval = PMF.pure true ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) ∅
          (authGMW2HonestEnv true false) 0 [false]).eval = PMF.pure true ∧
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) ∅
          (authGMW2HonestEnv false true) 0 []).eval = PMF.pure true ∧
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) ∅ (authGMW2HonestEnv false false) 0 [] = 0 := by
  intro cap
  refine ⟨eval_exec_authGMW2HonestEnv cap 0 (by decide) true true [],
    eval_exec_authGMW2HonestEnv cap 0 (by decide) true false [false], ?_, ?_⟩
  · rw [← eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0) (Finset.notMem_empty 1)
      (authGMW2HonestEnv false true) []]
    exact eval_exec_authGMW2HonestEnv cap 0 (by decide) false true []
  · rw [UC.advantage, eval_exec_authGMW2_bothHonest cap 0 (Finset.notMem_empty 0)
      (Finset.notMem_empty 1) (authGMW2HonestEnv false false) [], Game.advantage_self]

open AuthGMW2OC in
private theorem agmwConcreteMulTrace (b : Bool) :
    let s₀ := HComMulState.init 10 {0}
    let a := s₀.setBankBit 1 1 b
    let c := agmwSimProveAnd 1 0 0 0 (agmwSetBankOpened a 1 [] false)
    let d := (c.stepInput 0 (.commit 0 true)).2
    let e := (d.stepInput 1 (.reqMul 0 ⟨0, 1, 2, 3⟩)).2
    let f := (e.stepInput 0 (.reqMul 0 ⟨0, 1, 2, 3⟩)).2
    let g := (agmwSimStepBackdoor (.computeMul 0 true) f).2
    let k := (agmwSimStepBackdoor (.commitMulOut 0 0) g).2
    let k' := (agmwSimStepBackdoor (.commitMulOut 0 1) k).2
    let m := (agmwSimStepBackdoor (.deliverMul 0 0) k').2
    (agmwBank k' 1).bits 3 = some (!b) ∧
      (m.stepInput 0 (.queryMul 0)).1 = some (.mulShare 0 true) ∧
      (1 : Fin 2) ∉ f.corrupt ∧ (1 : Fin 2) ∉ g.corrupt ∧
      (1 : Fin 2) ∉ k.corrupt ∧ (1 : Fin 2) ∉ k'.corrupt := by
  intro s₀ a c d e f g k k' m
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hc : c = { agmwSetBankOpened a 1 [] false with
      hcomAnd := (agmwSetBankOpened a 1 [] false).hcomAnd.setAnd 1 0 (.pending 0 0) } := by
    simp [c, agmwSimProveAnd, agmwSetBankOpened, a, HComMulState.setBankBit, s₀,
      HComMulState.init, HComAndState.init, HCom2State.init]
  have hd : d = c.setBankBit 0 0 true := by
    simp [d, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
      HCom2State.stepInput, HComState.stepSender, hc, agmwSetBankOpened, a, HComMulState.setBankBit,
      s₀, HComMulState.init, HComAndState.init, HCom2State.init, HComAndState.setAnd, h01]
  have he : e = d.setMul 0
      { d.mulSlots 0 with req := Function.update (d.mulSlots 0).req 1 (some ⟨0, 1, 2, 3⟩) } := by
    simp [e, HComMulState.stepInput, hd, HComMulState.cap, HComMulState.setBankBit, hc,
      agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init, HCom2State.init,
      HComAndState.setAnd, MulSpec.inBounds, h01]
  have hf : f = e.setMul 0
      { e.mulSlots 0 with req := Function.update (e.mulSlots 0).req 0 (some ⟨0, 1, 2, 3⟩) } := by
    simp [f, HComMulState.stepInput, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, MulSpec.inBounds, h01]
  have hg : g = f.setMul 0 { f.mulSlots 0 with shares := some (true, !b) } := by
    simp [g, agmwSimStepBackdoor, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, HComMulState.corruptMulShares, h01, h10]
  have hk : k = (g.setMul 0 { g.mulSlots 0 with
      outCommitted := Function.update (g.mulSlots 0).outCommitted 0 true }).setBankBit 0 2
      true := by
    simp [k, agmwSimStepBackdoor, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01]
  have hk' : k' = (k.setMul 0 { k.mulSlots 0 with
      outCommitted := Function.update (k.mulSlots 0).outCommitted 1 true }).setBankBit 1 3
      (!b) := by
    simp [k', agmwSimStepBackdoor, hk, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01, h10]
  have hm : m = k'.setMul 0
      { k'.mulSlots 0 with delivered := Function.update (k'.mulSlots 0).delivered 0 true } := by
    simp [m, agmwSimStepBackdoor, hk', hk, hg, hf, he, HComMulState.setMul, hd, HComMulState.cap,
      HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init, HComAndState.init,
      HCom2State.init, HComAndState.setAnd, agmwBank, h01, h10]
  refine ⟨by simp [hk', bank_setBit_self], ?_, ?_, ?_, ?_, ?_⟩
  · simp [hm, hk', hk, hg, hf, he, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      hd, HComMulState.setBankBit, hc, agmwSetBankOpened, a, s₀, HComMulState.init,
      HComAndState.init, HCom2State.init, HComAndState.setAnd, h01]
  all_goals simp [hf, hg, hk, hk', he, hd, hc, HComMulState.setMul, HComMulState.setBankBit,
    agmwSetBankOpened, a, s₀, HComMulState.init]

open AuthGMW2OC in
private example :
    let s₀ := HComMulState.init 10 {0}
    let a₁ := s₀.setBankBit 1 1 true
    let a₂ := s₀.setBankBit 1 1 false
    let b₁ := agmwSetBankOpened a₁ 1 [] false
    let b₂ := agmwSetBankOpened a₂ 1 [] false
    let c₁ := agmwSimProveAnd 1 0 0 0 b₁
    let c₂ := agmwSimProveAnd 1 0 0 0 b₂
    let d₁ := (c₁.stepInput 0 (.commit 0 true)).2
    let d₂ := (c₂.stepInput 0 (.commit 0 true)).2
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let e₁ := (d₁.stepInput 1 (.reqMul 0 sp)).2
    let e₂ := (d₂.stepInput 1 (.reqMul 0 sp)).2
    let f₁ := (e₁.stepInput 0 (.reqMul 0 sp)).2
    let f₂ := (e₂.stepInput 0 (.reqMul 0 sp)).2
    let g₁ := (agmwSimStepBackdoor (.computeMul 0 true) f₁).2
    let g₂ := (agmwSimStepBackdoor (.computeMul 0 true) f₂).2
    let k₁ := (agmwSimStepBackdoor (.commitMulOut 0 0) g₁).2
    let k₂ := (agmwSimStepBackdoor (.commitMulOut 0 0) g₂).2
    let k₁' := (agmwSimStepBackdoor (.commitMulOut 0 1) k₁).2
    let k₂' := (agmwSimStepBackdoor (.commitMulOut 0 1) k₂).2
    let m₁ := (agmwSimStepBackdoor (.deliverMul 0 0) k₁').2
    let m₂ := (agmwSimStepBackdoor (.deliverMul 0 0) k₂').2
    (agmwBank a₁ 1).bits 1 ≠ (agmwBank a₂ 1).bits 1 ∧
      (agmwBank k₁' 1).bits 3 ≠ (agmwBank k₂' 1).bits 3 ∧
      (m₁.stepInput 0 (.queryMul 0)).1 = some (.mulShare 0 true) ∧
      (m₁.stepInput 0 (.queryMul 0)).1 = (m₂.stepInput 0 (.queryMul 0)).1 := by
  intro s₀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ sp e₁ e₂ f₁ f₂ g₁ g₂ k₁ k₂ k₁' k₂' m₁ m₂
  have h10 : (1 - 1 : Fin 2) = 0 := rfl
  have hp0 : AGMWMulPubEq s₀ s₀ := ⟨rfl, fun _ => ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have ho0 : HMOutSound s₀ := fun _ _ h => by simp [s₀, HComMulState.init] at h
  have hpc := pubEq_simProveAnd (pubEq_setBankOpened (pubEq_setBankBit hp0 1 1 true false) 1 []
    false) 1 0 0 0
  have hcbc : agmwBank c₁ 0 = agmwBank c₂ 0 := by
    simp [c₁, c₂, agmw_bank_simProveAnd, b₁, b₂, bank_setOpened_ne, a₁, a₂, bank_setBit_ne]
  have hcmc : CorruptMulEq 0 c₁ c₂ := fun _ _ _ h => by
    simp [c₁, agmw_mul_simProveAnd, b₁, agmwSetBankOpened, a₁, HComMulState.setBankBit, s₀,
      HComMulState.init] at h
  have ho1f : HMOutSound f₁ := (((((ho0.setBankBit true rfl).setBankOpened 1 [] false).simProveAnd
    1 0 0 0).stepInput 0 (.commit 0 true)).stepInput 1 (.reqMul 0 sp)).stepInput 0 (.reqMul 0 sp)
  have ho2f : HMOutSound f₂ := (((((ho0.setBankBit false rfl).setBankOpened 1 [] false).simProveAnd
    1 0 0 0).stepInput 0 (.commit 0 true)).stepInput 1 (.reqMul 0 sp)).stepInput 0 (.reqMul 0 sp)
  have hd := pubEq_corrupt_stepInput (h := 1) hpc hcbc hcmc (.commit 0 true)
  rw [h10] at hd
  have hcbe : agmwBank e₁ 0 = agmwBank e₂ 0 := by simpa [e₁, e₂, bank_reqMul] using hd.2.2.1
  have hf := pubEq_corrupt_stepInput (h := 1) (pubEq_reqMul hd.2.1 1 0 sp) hcbe
    (corruptMul_reqMul hd.2.2.2.1 1 0 sp) (.reqMul 0 sp)
  rw [h10] at hf
  obtain ⟨hk1', hm1q, hhf, hhg, hhk, hhk'⟩ := agmwConcreteMulTrace true
  have ho1g := ho1f.simStepBackdoor (.computeMul 0 true)
  have ho2g := ho2f.simStepBackdoor (.computeMul 0 true)
  have hg := pubEq_simStepBackdoor hhf hf.2.1 ho1f ho2f hf.2.2.1 hf.2.2.2.1 (.computeMul 0 true)
  have ho1k := ho1g.simStepBackdoor (.commitMulOut 0 0)
  have ho2k := ho2g.simStepBackdoor (.commitMulOut 0 0)
  have hk := pubEq_simStepBackdoor hhg hg.2.1 ho1g ho2g hg.2.2.1 hg.2.2.2 (.commitMulOut 0 0)
  have hk' := pubEq_simStepBackdoor hhk hk.2.1 ho1k ho2k hk.2.2.1 hk.2.2.2 (.commitMulOut 0 1)
  have hm := pubEq_simStepBackdoor hhk' hk'.2.1 (ho1k.simStepBackdoor (.commitMulOut 0 1))
    (ho2k.simStepBackdoor (.commitMulOut 0 1)) hk'.2.2.1 hk'.2.2.2 (.deliverMul 0 0)
  have hq := pubEq_corrupt_stepInput (h := 1) hm.2.1 hm.2.2.1 hm.2.2.2 (.queryMul 0)
  rw [h10] at hq
  refine ⟨by simp [a₁, a₂, bank_setBit_self], ?_, hm1q, hq.1⟩
  rw [hk1', (agmwConcreteMulTrace false).1]
  simp

/-- Smoke test for single-corrupt exact simulation of `authGMW2Protocol` covering both `C = {0}`
and `C = {1}`: verifies zero UC advantage at `cap = 1` and boundary `cap = 0`, corrupt-party input
suppression, and real-world `.abort` propagation to the honest party's `queryWire`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let Z (h : Fin 2) : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR :=
      fun _ _ => do
        let r₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
          (.inl (1 - h, .commitInput 0 0 true))
        let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr (.inl .abort)))
        let r₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl (h, .queryWire 0))
        pure (r₁.isNone && r₂ == some .aborted)
    ∀ h : Fin 2,
      UC.advantage (authGMW2Protocol cap) (fAuthGMW 2 cap).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim cap) {1 - h} (Z h) 0 [] = 0 ∧
      UC.advantage (authGMW2Protocol (fun _ => 0)) (fAuthGMW 2 (fun _ => 0)).toProtocol
        (dummyAdversary 2 _ _) (authGMW2Sim (fun _ => 0)) {1 - h} (Z h) 0 [] = 0 ∧
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) {1 - h} (Z h) 0 []).eval =
        PMF.pure true := by
  intro cap Z h
  have hh : h ∉ ({1 - h} : Finset (Fin 2)) := by fin_cases h <;> decide
  have hc : 1 - h ∈ ({1 - h} : Finset (Fin 2)) := Finset.mem_singleton_self _
  have hnb :
      ¬ ((0 : Fin 2) ∈ ({1 - h} : Finset (Fin 2)) ∧ (1 : Fin 2) ∈ ({1 - h} : Finset (Fin 2))) := by
    fin_cases h <;> decide
  have hEq := eval_exec_authGMW2_oneCorrupt cap 0 h hh hc (Z h) []
  refine ⟨by rw [UC.advantage, hEq, Game.advantage_self],
    by rw [UC.advantage, eval_exec_authGMW2_oneCorrupt _ 0 h hh hc (Z h) [], Game.advantage_self],
    ?_⟩
  rw [hEq, exec, Machine.eval_run_eq_bind_closeEval]
  let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
      (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).State := (sS, sF)
  have hinit :
      (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).init.eval =
        PMF.pure (mkSt (AGMWSimState.init 1 {1 - h}) { cap := 1, canAbort := true }) := by
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, Finset.singleton_nonempty, decide_true]
  have hparty (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
      Machine.closeEval
        (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).handle
          (.inl (i, x))).run (mkSt sS sF)) =
        PMF.pure (if i ∈ ({1 - h} : Finset (Fin 2)) then (none, mkSt sS sF)
          else ((sF.onInput i x).1, mkSt sS (sF.onInput i x).2)) := by
    refine (closeEval_authGMW2Ideal_party cap 0 {1 - h} i x sS sF).trans ?_
    split_ifs <;> rfl
  have habort (sS : AGMWSimState) (sF : AuthGMWState 2) (hca : sF.canAbort = true) :
      Machine.closeEval
        (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 {1 - h}).handle
          (.inr (.inr (.inl .abort)))).run (mkSt sS sF)) =
        PMF.pure (.inr (.inl .ack),
          mkSt { sS with party := agmwSetAbort {1 - h} sS.party }
            { sF with aborted := true }) := by
    have hne : ({1 - h} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty _
    refine (closeEval_authGMW2Ideal_net cap 0 {1 - h} .abort sS sF).trans ?_
    simp only [agmwSimNet, ite_eq_left hne, ite_eq_right hnb, agmwSimRun_bind, agmwSimRun_back,
      agmwSimRun_pure, PMF.pure_bind, PMF.pure_map, AuthGMWState.onBackdoor_abort_of_canAbort hca]
    rfl
  rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
  dsimp only [Z]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hparty, ite_eq_left hc,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, habort _ _ rfl,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hparty,
    ite_eq_right hh, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [AuthGMWState.onInput]

/-! ### Concrete non-vacuity and boundary checks for `HComMulRealize` and `HComMulCompleteness` -/

-- External `module` usability client and boundary witness for `HComMulRealize` and
-- `HComMulCompleteness`:
-- 1. `advantage_hComMul_dummy_le` yields exact `0` advantage at boundary `cap = 0` across all
--    four static corruption sets `∅`, `{0}`, `{1}`, `{0, 1}`, and a strictly sub-`1` concrete
--    bound `(5 / 16 < 1)` at `cap = 1`, `κ = 3`.
-- 2. `realizesWithin_hComMul`, `realizes_hComMul`, `realizes_hComMul_of_fot`,
--    `hComMulProtocolOfFot_polyBounded`, and honest-run completeness `eval_exec_hComMulHonestEnv`
--    instantiate at `cap κ = κ + 4`.
-- 3. `MulSpec.inBounds` accepts distinct in-range slots `⟨0, 1, 2, 3⟩` at `cap = 4` while
--    rejecting aliased output slots (`idU = idA`, `idV = idB`) and out-of-range slots (`4`),
--    which `HComMulState.stepInput` ignores as no-ops; pre-`reqMul` `stepBackdoor (.abortMul 0 0)`
--    is rejected as a no-op, whereas post-`reqMul` `abortMul 0 0` marks party `0` aborted and
--    blocks `computeMul 0 false` when sole honest party `0` has aborted (`C = {1}`).
private example
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) :
    (∀ C : Finset (Fin 2),
      advantage (hComMulProtocol fun _ => 0) (fHComMul fun _ => 0).toProtocol
        (dummyAdversary 2 _ _) (hComMulSim fun _ => 0) C Z 0 [] = 0) ∧
    (advantage (hComMulProtocol fun _ => 1) (fHComMul fun _ => 1).toProtocol
        (dummyAdversary 2 _ _) (hComMulSim fun _ => 1) {0} Z 3 [] < 1) ∧
    RealizesWithin (hComMulProtocol fun κ => κ + 4) (fHComMul fun κ => κ + 4)
      (compSimPoly 4)
      (fun _ _ κ => ((κ + 4 : ℕ) : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
    Realizes (hComMulProtocol fun κ => κ + 4) (fHComMul fun κ => κ + 4) ∧
    Realizes (hComMulProtocolOfFot fun κ => κ + 4) (fHComMul fun κ => κ + 4) ∧
    (∃ p, (hComMulProtocolOfFot fun κ => κ + 4).PolyBounded p) ∧
    (∀ a b : Bool,
      (exec (hComMulProtocol fun κ => κ + 4) (dummyAdversary 2 _ _) ∅
        (hComMulHonestEnv (fun κ => κ + 4) a b) 0 []).eval = PMF.pure true) ∧
    (MulSpec.inBounds 4 ⟨0, 1, 2, 3⟩ = true ∧
      MulSpec.inBounds 4 ⟨0, 1, 0, 3⟩ = false ∧
      MulSpec.inBounds 4 ⟨0, 1, 2, 1⟩ = false ∧
      MulSpec.inBounds 4 ⟨0, 1, 2, 4⟩ = false) ∧
    (((HComMulState.init 4 ∅).stepInput 0 (.reqMul 0 ⟨0, 1, 0, 3⟩)).2 = HComMulState.init 4 ∅) ∧
    (HComMulState.stepBackdoor (.abortMul 0 0) (HComMulState.init 4 ∅) =
      pure (.ack, HComMulState.init 4 ∅)) ∧
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let sReq := (((((HComMulState.init 4 {1}).stepInput 0 (.commit 0 true)).2.stepInput
      1 (.commit 1 true)).2.stepInput 0 (.reqMul 0 sp)).2.stepInput 1 (.reqMul 0 sp)).2
    let sAb := sReq.setMul 0
      { sReq.mulSlots 0 with aborted := Function.update (sReq.mulSlots 0).aborted 0 true }
    (sReq.stepBackdoor (.abortMul 0 0) = pure (.ack, sAb) ∧
      (sAb.stepInput 0 (.queryMul 0)).1 = some .aborted ∧
      sAb.stepBackdoor (.computeMul 0 false) = pure (.ack, sAb)) := by
  have hpb : PolynomiallyBounded (fun κ => κ + 4) := by fun_prop
  refine ⟨fun C => le_antisymm ?_ zero_le, ?_, realizesWithin_hComMul _, realizes_hComMul hpb,
    realizes_hComMul_of_fot hpb, ⟨_, hComMulProtocolOfFot_polyBounded (pCap := Polynomial.X + 4)
      fun κ => by simp⟩,
    fun a b => eval_exec_hComMulHonestEnv (fun κ => κ + 4) 0 (by decide) a b [],
    by decide, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  · simpa using advantage_hComMul_dummy_le (fun _ => 0) C Z 0 []
  · exact lt_of_le_of_lt (advantage_hComMul_dummy_le (fun _ => 1) {0} Z 3 []) (by norm_num)

/-! ### Concrete non-vacuity and boundary checks for `AuthGMWFromHComMul.Realize` -/

/-- External-`module` usability and boundary witness for `AuthGMWFromHComMul.Realize`: exercises
full-`C` exact zero-error simulation across all four static corruption sets (including the `cap = 0`
boundary), `RealizesWithin` / `Realizes` for `authGMW2Protocol`, and the composed `fHComMul`-hybrid
2PC realization `maliciousGMW2FromHComMulProtocol` on `andCircuit`. -/
private example (cap : ℕ → ℕ)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR)
    (ZSFE : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (RoutedNetQ 2 (SFEInput (BitString 1))
        (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
      (RoutedNetR (SFEOutput (BitString 1))
        (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR))) :
    (∀ C : Finset (Fin 2),
      (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z 0 []).eval =
        (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z 0 []).eval) ∧
    (exec (authGMW2Protocol (fun _ => 0)) (dummyAdversary 2 _ _) Finset.univ Z 0 []).eval =
      (exec (fAuthGMW 2 (fun _ => 0)).toProtocol (authGMW2Sim (fun _ => 0))
        Finset.univ Z 0 []).eval ∧
    RealizesWithin (authGMW2Protocol cap) (fAuthGMW 2 cap)
      (compSimPoly 3) (fun _ _ _ => 0) ∧
    Realizes (authGMW2Protocol cap) (fAuthGMW 2 cap) ∧
    (maliciousGMW2FromHComMulProtocol 1 1 andCircuit).PolyBounded
      (Polynomial.C (12 * gmwHybridBudget 2 1 1 andCircuit + 23)) ∧
    (∀ Cset : Finset (Fin 2),
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
          (dummyAdversary 2 _ _) Cset ZSFE 0 []).eval =
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
          (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
            (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) Cset ZSFE 0 []).eval) ∧
    RealizesWithin (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit))
      (compSimPoly 24) (fun _ _ _ => 0) ∧
    Realizes (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)) :=
  ⟨fun C => eval_exec_authGMW2_dummy_eq cap C Z 0 [],
    eval_exec_authGMW2_dummy_eq (fun _ => 0) Finset.univ Z 0 [],
    realizesWithin_authGMW2_of_syncBarrier cap,
    realizes_authGMW2_of_syncBarrier cap,
    maliciousGMW2FromHComMulProtocol_polyBounded 1 1 andCircuit,
    fun Cset => eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit Cset ZSFE 0 [],
    realizesWithin_maliciousGMW2FromHComMul_of_syncBarrier 1 1 andCircuit,
    realizes_maliciousGMW2FromHComMul_of_syncBarrier 1 1 andCircuit⟩

/-- Concrete non-vacuous execution witnesses for `AuthGMWFromHComMul.Realize`:
both-corrupt (`C = Finset.univ`) input suppression on `authGMW2Protocol` and honest-party
pre-delivery polling on `maliciousGMW2FromHComMulProtocol 1 1 andCircuit` at `C = ∅`. -/
private example :
    let cap : ℕ → ℕ := fun _ => 1
    let ZBoth : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR := fun _ _ => do
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .commitInput 0 0 true))
      pure r.isNone
    let ZSFE : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 2 (SFEInput (BitString 1))
          (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
        (RoutedNetR (SFEOutput (BitString 1))
          (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)) := fun _ _ => do
      let r₁ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .input fun _ => true))
      let r₂ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
      pure (r₁.isNone && r₂.isNone)
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) Finset.univ ZBoth 0 []).eval =
        PMF.pure true ∧
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
        (dummyAdversary 2 _ _) ∅ ZSFE 0 []).eval = PMF.pure true := by
  intro cap ZBoth ZSFE
  refine ⟨?_, ?_⟩
  · rw [eval_exec_authGMW2_dummy_eq cap Finset.univ ZBoth 0 [], exec,
      Machine.eval_run_eq_bind_closeEval]
    let mkSt (sS : AGMWSimState) (sF : AuthGMWState 2) :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).State := (sS, sF)
    have hinit :
        (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).init.eval =
          PMF.pure (mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1, canAbort := true }) := by
      simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
        authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, cap, mkSt, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, Finset.univ_nonempty, decide_true]
    have hstep :
        Machine.closeEval
          (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) 0 Finset.univ).handle
            (.inl ((0 : Fin 2), .commitInput 0 0 true))).run
              (mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1, canAbort := true })) =
          PMF.pure (none,
            mkSt (AGMWSimState.init 1 Finset.univ) { cap := 1, canAbort := true }) := by
      refine (closeEval_authGMW2Ideal_party cap 0 Finset.univ 0
        (.commitInput 0 0 true) _ _).trans ?_
      simp only [Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZBoth]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  · rw [eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit ∅ ZSFE 0 [], exec,
      Machine.eval_run_eq_bind_closeEval]
    let S := compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
      (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit))) 0 ∅
    let M := execMachine (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
      (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
        (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) 0 ∅
    let mkSt (sA : S.State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
    have hstep (x : SFEInput (BitString 1)) (sA : S.State) (sF : SFEState 2 (BitString 1)) :
        Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkSt sA sF)) =
          PMF.pure ((SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).1,
            mkSt sA (SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).2) := by
      simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
        Machine.liftRight, corruptRouter, fsfe, IdealFunctionality.toProtocol, StateT.run,
        ProbOracleComp.sample_pure]
      rfl
    have hinit : M.init.eval = S.init.eval.map fun sA => mkSt sA {} := by
      simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
        corruptRouter, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind, PMF.map]
      rfl
    change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZSFE 0 []) s)).map Prod.fst) =
      PMF.pure true
    rw [hinit, PMF.bind_map]
    refine (congrArg (PMF.bind S.init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
    dsimp only [Function.comp_def, ZSFE]
    rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hstep, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    simp [SFEState.input, SFEState.partyOutput]

/-- Non-vacuity witness: `authGMW2ProtocolOfFot` satisfies an explicit polynomial call-budget
bound and realizes `fAuthGMW 2 (fun κ => κ + 4)` in the bit-OT hybrid model. -/
private theorem authGMW2OfFot_linearCap_bounds :
    (∃ p : Polynomial ℕ, (authGMW2ProtocolOfFot (fun κ => κ + 4)).PolyBounded p) ∧
      Realizes (authGMW2ProtocolOfFot (fun κ => κ + 4)) (fAuthGMW 2 (fun κ => κ + 4)) := by
  have hcap : ∀ κ, (fun κ => κ + 4) κ ≤ (Polynomial.X + Polynomial.C 4).eval κ := fun κ => by
    simp
  exact
    ⟨⟨_, authGMW2ProtocolOfFot_polyBounded hcap⟩,
      realizes_authGMW2_of_fot_syncBarrier
        ⟨2, Filter.eventually_atTop.2 ⟨4, fun n hn => by dsimp only; rw [sq]; nlinarith⟩⟩⟩

/-- Non-vacuity witness: `maliciousGMW2ProtocolOfFot` has a strictly positive polynomial budget at
`κ = 0` and satisfies `realizes_maliciousGMW2_of_fot_syncBarrier` on both `andCircuit` and the
asymmetric two-gate `asymAndNotCircuit`. -/
private theorem maliciousGMW2OfFot_instantiations :
    (∃ p : Polynomial ℕ,
      (maliciousGMW2ProtocolOfFot 1 1 andCircuit).PolyBounded p ∧ 0 < p.eval 0) ∧
      Realizes (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)) ∧
      Realizes (maliciousGMW2ProtocolOfFot 1 1 UCGMW2PCProtocol.asymAndNotCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit)) := by
  refine ⟨⟨_, maliciousGMW2ProtocolOfFot_polyBounded 1 1 andCircuit, ?_⟩,
    realizes_maliciousGMW2_of_fot_syncBarrier 1 1 andCircuit,
    realizes_maliciousGMW2_of_fot_syncBarrier 1 1 UCGMW2PCProtocol.asymAndNotCircuit⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
  omega

/-- Concrete execution sanity check: when both parties are corrupted (`C = Finset.univ`), routing a
party `.commitInput` query into `authGMW2ProtocolOfFot` suppresses the query (`none`) without
invoking the underlying bit-OT stack. -/
private theorem authGMW2OfFot_corrupt_commitInput_none
    (s : ((authGMW2ProtocolOfFot (fun κ => κ + 4)) 0 Finset.univ).State) :
    Machine.closeEval
      (((corruptRouter Finset.univ
        (authGMW2ProtocolOfFot (fun κ => κ + 4) 0 Finset.univ)).handle
          (.inl ((0 : Fin 2), .commitInput 0 0 false))).run s) =
      PMF.pure (none, s) := by
  rcases s with ⟨sρ, sσ⟩
  dsimp only [authGMW2ProtocolOfFot]
  have h := closeEval_corruptRouter_compose_party_pure
    (authGMW2Hybrid (fun κ => κ + 4))
    (hComMulProtocolOfFot (authGMW2MulCap (fun κ => κ + 4)))
    0 Finset.univ 0 (.commitInput 0 0 false) sρ sρ sσ none
    fun hi => False.elim (hi (Finset.mem_univ 0))
  simp only [Finset.mem_univ, ↓reduceIte] at h
  exact h

/-- Concrete non-vacuous execution check on `maliciousGMW2ProtocolOfFot 1 1 andCircuit` when both
parties are corrupted (`C = Finset.univ`): `.input` and `.query` are suppressed to `none` and the
execution evaluates to `PMF.pure true`. Also verifies the `C = ∅` `Realizes` interface on `Z`. -/
private theorem maliciousGMW2OfFot_andCircuit_exec_and_realizes :
    let v : BitString 1 := fun _ => false
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) _ _ :=
      fun _ _ => do
        let r₁ ← queryParty 0 (SFEInput.input v)
        let r₂ ← queryParty 0 (SFEInput.query : SFEInput (BitString 1))
        pure (r₁.isNone && r₂.isNone)
    (exec (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
        (dummyAdversary 2 _ _) Finset.univ Z 0 []).eval = PMF.pure true ∧
      ∃ S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (SFEBackdoor 2) (SFEBackdoorReply 2) _ _,
        (∃ p : Polynomial ℕ, S.PolyBounded p) ∧
          ∃ ν : ℕ → ℝ≥0, Crypto.Negligible ν ∧ ∀ κ,
            advantage (maliciousGMW2ProtocolOfFot 1 1 andCircuit)
              (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
              (dummyAdversary 2 _ _) S ∅ (fun κ z => Z κ z) κ [] ≤ ν κ := by
  intro v Z
  refine ⟨?_, ?_⟩
  · rw [exec, Machine.eval_run_eq_bind_closeEval]
    let M := execMachine (maliciousGMW2ProtocolOfFot 1 1 andCircuit) (dummyAdversary 2 _ _)
      0 Finset.univ
    refine (congrArg (PMF.bind M.init.eval) (funext fun s => ?_)).trans
      (PMF.bind_const _ _)
    dsimp only [Function.comp_def, Z]
    rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      execMachine_handle_inl_of_mem _ _ 0 Finset.univ (Finset.mem_univ 0), StateT.run_pure,
      Machine.closeEval_pure, PMF.pure_bind, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,
      execMachine_handle_inl_of_mem _ _ 0 Finset.univ (Finset.mem_univ 0), StateT.run_pure,
      Machine.closeEval_pure, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  · have hZ : Environment.PolyBounded (fun κ z => Z κ z) (Polynomial.C 2) := by
      intro _ _
      rw [Polynomial.eval_C]
      exact (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
        (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
    obtain ⟨S, pS, hS, hbound⟩ := realizes_maliciousGMW2_of_fot_syncBarrier 1 1 andCircuit
      _ _ (dummyAdversary 2 _ _) 1 (dummyAdversary_polyBounded 2 _ _)
    obtain ⟨ν, hneg, hle⟩ := hbound (Polynomial.C 2)
    exact ⟨S, ⟨pS, hS⟩, ν, hneg, fun κ => hle ∅ _ hZ κ []⟩

/-- Positive and negative `wireCmd`-agreement and `C`-dependence witnesses on
`authGMW2Protocol (fun _ => 1)`: when party `0` commits `.input 0` (`true`) and party `1` either
matches with `.input 0` (`false`, run `E1`) or mismatches with `.gate (.const true)` (run `E2`),
both runs produce the exact same `fHComMul` state after bank-`0` commit delivery and bank-`1`
commit/opening delivery; at `C = ∅`, `finalizeWire 0 (.input 0)` marks wire `0` ready in `E1` and
keeps wire `0` unfinalized in `E2`, whereas on the same mismatched state `E2` at `C = {1}`,
`finalizeWire 0 (.input 0)` marks honest party `0` ready (`some .wireReady`). -/
private example :
    let hm0 := HComMulState.init 7 ∅
    let st0 : Fin 2 → AGMWPartyState := fun _ => {}
    let p0 := (st0 0 |>.onInput 1 0 (.commitInput 0 0 true)).2
    let p1Match := (st0 1 |>.onInput 1 1 (.commitInput 0 0 false)).2
    let p1Mis := (st0 1 |>.onInput 1 1 (.gate 0 (.const true))).2
    let stepStart (p1 : AGMWPartyState) :=
      let s1 := agmwRealNetStep 1 ∅ (.startWire 0 0 (.input 0))
        (Function.update (Function.update st0 0 p0) 1 p1) hm0
      let s2 := agmwRealNetStep 1 ∅
        (.startWire 1 0 (if p1.wireCmd 0 = some (.input 0) then .input 0 else .gate (.const true)))
        s1.1 s1.2
      let hmDel : HComMulState :=
        { s2.2 with hcomAnd :=
            (((s2.2.hcomAnd.stepBackdoor (.hcom ⟨0, .deliverCommit 1⟩)).2.stepBackdoor
              (.hcom ⟨1, .deliverCommit 1⟩)).2.stepBackdoor
              (.hcom ⟨1, .deliverOpen [1]⟩)).2 }
      (s2.1, hmDel)
    let e1 := stepStart p1Match
    let e2 := stepStart p1Mis
    let f1 := agmwRealNetStep 1 ∅ (.finalizeWire 0 (.input 0)) e1.1 e1.2
    let f2 := agmwRealNetStep 1 ∅ (.finalizeWire 0 (.input 0)) e2.1 e2.2
    let f2Corrupt := agmwRealNetStep 1 {1} (.finalizeWire 0 (.input 0)) e2.1 e2.2
    e1.1 0 = e2.1 0 ∧ e1.2 = e2.2 ∧
      ((f1.1 0).onInput 1 0 (.queryWire 0)).1 = some .wireReady ∧
      ((f1.1 1).onInput 1 1 (.queryWire 0)).1 = some .wireReady ∧
      ((f2.1 0).onInput 1 0 (.queryWire 0)).1 = none ∧
      ((f2.1 1).onInput 1 1 (.queryWire 0)).1 = none ∧
      ((f2Corrupt.1 0).onInput 1 0 (.queryWire 0)).1 = some .wireReady :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative faultless `C = ∅` `.abort` witness (on both `authGMW2Protocol` and
`maliciousGMW2FromHComMulProtocol 1 1 andCircuit`) paired with a positive `C = {1}` post-abort
persistence witness: at `C = ∅`, `AGMWNetQ.abort` is a no-op (`agmwSetAbort_empty`), leaving
`queryWire 1 = none` and `SFEInput.query = none`; at `C = {1}`, `.abort` flips honest party `0` to
`aborted = true` so unready wire `1` reports `some .aborted` while already-ready wire `0`
persistently reports `some .wireReady`. -/
private example :
    let stReady : Fin 2 → AGMWPartyState :=
      fun _ => { ready := fun w => decide (w = 0) }
    let afterEmpty := (agmwRealNetStep 2 ∅ .abort stReady (HComMulState.init 13 ∅)).1
    let afterCorrupt := (agmwRealNetStep 2 {1} .abort stReady (HComMulState.init 13 {1})).1
    let ZSFEAbort : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 2 (SFEInput (BitString 1))
          (Unit ⊕ RoutedNetQ 2 (AuthGMWInput 2) AGMWCompNetQ))
        (RoutedNetR (SFEOutput (BitString 1))
          (Unit ⊕ RoutedNetR AuthGMWOutput AGMWCompNetR)) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.inr (.inr (.inl .abort)))))
      let r0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
      let r1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .query))
      pure (r0.isNone && r1.isNone)
    agmwSetAbort ∅ stReady = stReady ∧
      ((afterEmpty 0).onInput 2 0 (.queryWire 1)).1 = none ∧
      ((afterCorrupt 0).onInput 2 0 (.queryWire 0)).1 = some .wireReady ∧
      ((afterCorrupt 0).onInput 2 0 (.queryWire 1)).1 = some .aborted ∧
      (exec (maliciousGMW2FromHComMulProtocol 1 1 andCircuit)
        (dummyAdversary 2 _ _) ∅ ZSFEAbort 0 []).eval = PMF.pure true := by
  intro stReady afterEmpty afterCorrupt ZSFEAbort
  refine ⟨agmwSetAbort_empty stReady, by decide, by decide, by decide, ?_⟩
  rw [eval_exec_maliciousGMW2FromHComMul_dummy_eq 1 1 andCircuit ∅ ZSFEAbort 0 [], exec,
    Machine.eval_run_eq_bind_closeEval]
  let S := compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
    (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit))) 0 ∅
  let M := execMachine (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol
    (compSim (maliciousGMWAuthSim 2 1 1 andCircuit)
      (hybridSim (authGMW2Sim (gmwCap 2 1 1 andCircuit)))) 0 ∅
  let mkSt (sA : S.State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
  have hp (i : Fin 2) (sA : S.State) (sF : SFEState 2 (BitString 1)) :
      Machine.closeEval ((M.handle (.inl (i, .query))).run (mkSt sA sF)) =
        PMF.pure ((SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) i .query sF).1,
          mkSt sA (SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) i .query sF).2) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, fsfe, IdealFunctionality.toProtocol, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  have hab (sA : S.State) :
      Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.inl .abort)))))).run (mkSt sA {})) =
        PMF.pure (.inr (.inr (.inr (.inl .ack))), mkSt sA {}) := by
    rcases sA with ⟨sH, sM⟩
    simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight, compSim,
      hybridSim, hybridSimMachine, authGMW2Sim, StateT.run]
    exact Machine.closeEval_pure _
  have hinit : M.init.eval = S.init.eval.map fun sA => mkSt sA {} := by
    simp only [M, S, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, PMF.map]
    rfl
  change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZSFEAbort 0 []) s)).map
    Prod.fst) = PMF.pure true
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind S.init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def, ZSFEAbort]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hab, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp,
    PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [SFEState.input, SFEState.partyOutput]

end CslibFrontierTests.Crypto.OTCompletenessConcrete

/-!
## Growing-circuit-family non-vacuity tests for `fsfeCircuitFamily`

Constructs explicit growing De Morgan Boolean circuit families (`n = 2`, `wIn κ = κ + 1`,
`Θ(κ)` gates), discharges every polynomial-time uniformity and `PolynomiallyBounded` premise,
instantiates `fsfeCircuitFamily_isPPT`, `fsfeCircuitFamily_replyCap`, `isPPT_exec_of_reachable`,
and both sides of `fsfeCircuitFamily_isReplyBounded_iff`, and checks concrete honest execution,
wrong-length rejection, write-once locking, pre-submission silence, selective abort, and codec
bounds from an external `module` client.
-/
namespace CslibFrontierTests.Crypto.FSFECircuitFamilyTests

open Cslib Cslib.Circuits Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

private def bitwiseAndProg (w : ℕ) : (k : ℕ) → k ≤ w → Program Boolean.signature (2 * w) k
  | 0, _ => .empty
  | k + 1, hk =>
    (bitwiseAndProg w k (Nat.le_of_succ_le hk)).gate
      ⟨.and, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

private def appendOrProg (w : ℕ) (base : Program Boolean.signature (2 * w) w) :
    (k : ℕ) → k ≤ w → Program Boolean.signature (2 * w) (w + k)
  | 0, _ => base
  | k + 1, hk =>
    (appendOrProg w base k (Nat.le_of_succ_le hk)).gate
      ⟨.or, fun s => if s = 0 then .input ⟨k, by omega⟩ else .input ⟨w + k, by omega⟩⟩

/-- Growing 2-party De Morgan circuit family (`wIn κ = wOut κ = κ + 1`, `size = 2 * (κ + 1)`):
party `0` receives bitwise AND and party `1` receives bitwise OR. -/
private def bitwiseAndOrFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * (κ + 1)) (2 * (κ + 1)) where
  size := (κ + 1) + (κ + 1)
  program := appendOrProg (κ + 1) (bitwiseAndProg (κ + 1) (κ + 1) le_rfl) (κ + 1) le_rfl
  outputs u := .gate ⟨u.val, by omega⟩

/-- Growing 2-party 1-bit-output De Morgan circuit family (`wIn κ = κ + 1`, `wOut κ = 1`,
`size = κ + 1`), outputting the last bitwise AND gate `κ` to both parties. -/
private def bitwiseAndLastFamily (κ : ℕ) :
    Circuit Boolean.signature (2 * (κ + 1)) (2 * 1) where
  size := κ + 1
  program := bitwiseAndProg (κ + 1) (κ + 1) le_rfl
  outputs _ := .gate ⟨κ, Nat.lt_succ_self κ⟩

private theorem code_bitwiseAndProg (w : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ w),
      (bitwiseAndProg w k hk).code =
        (List.range k).map fun j => (Boolean.Op.and, [j, w + j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [bitwiseAndProg, Program.code_gate, code_bitwiseAndProg w k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

private theorem code_appendOrProg (w : ℕ) (base : Program Boolean.signature (2 * w) w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      (appendOrProg w base k hk).code =
        base.code ++ (List.range k).map fun j => (Boolean.Op.or, [j, w + j])
  | 0, _ => by simp [appendOrProg]
  | k + 1, hk => by
    rw [appendOrProg, Program.code_gate, code_appendOrProg w base k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private theorem computable_pairGates (op : Boolean.Op) :
    ComputableInPolyTime
      (fun κ : ℕ => (List.range (κ + 1)).map fun j => (op, [j, κ + 1 + j]))
      encUnary (encList Boolean.encGate) := by
  refine ComputableInPolyTime.listTabulate
    (ComputableInPolyTime.unary_add' .id' (.const 1)) ?_
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1)
      (encProd encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (.fst _ _) (.const 1)
  have hj : ComputableInPolyTime Prod.snd (encProd encUnary encUnary) encUnary := .snd _ _
  have h0 := ComputableInPolyTime.unary_to_binary.comp hj
  have h1 := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hw hj)
  exact (ComputableInPolyTime.const op).prod
    (ComputableInPolyTime.cons' h0 (ComputableInPolyTime.cons' h1 (.const [])))

private theorem computable_bitwiseAndOrFamily_code :
    ComputableInPolyTime (fun κ => (bitwiseAndOrFamily κ).code) encUnary Boolean.encCode := by
  have hgates := ComputableInPolyTime.listAppend'
    (computable_pairGates .and) (computable_pairGates .or)
  have h2w : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const 2) (ComputableInPolyTime.unary_add' .id' (.const 1))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (2 * (κ + 1))).map fun u => 2 * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate h2w
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (h2w.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode ?_
  refine Prod.ext ?_ ?_
  · simp only [bitwiseAndOrFamily, Circuit.code, code_appendOrProg, code_bitwiseAndProg]
  · refine List.ext_getElem
      (by simp only [bitwiseAndOrFamily, Circuit.code, List.length_ofFn, List.length_map,
        List.length_range]) fun u _ _ => ?_
    simp only [bitwiseAndOrFamily, Circuit.code, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, Wire.toNat_gate]

private theorem computable_bitwiseAndLastFamily_code :
    ComputableInPolyTime (fun κ => (bitwiseAndLastFamily κ).code) encUnary Boolean.encCode := by
  have hlast : ComputableInPolyTime (fun κ : ℕ => 2 * (κ + 1) + κ) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2)
          (ComputableInPolyTime.unary_add' .id' (.const 1))) .id')
  have houts := ComputableInPolyTime.cons' hlast (ComputableInPolyTime.cons' hlast (.const []))
  refine ((computable_pairGates .and).prod houts).of_enc_eq fun κ => congrArg Boolean.encCode ?_
  refine Prod.ext ?_ ?_
  · simp only [bitwiseAndLastFamily, Circuit.code, code_bitwiseAndProg]
  · rfl

private theorem computable_succ_bin :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 1))

/-- Growing-output family (`wIn κ = wOut κ = κ + 1`, `size = 2 * (κ + 1)`): uniform strict PPT,
reachable `Computational.ReplyCap`, closed strict-PPT execution via `isPPT_exec_of_reachable`,
and sharpness failure of global all-state `Machine.IsReplyBounded`. -/
private example (Cset : Finset (Fin 2))
    {Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
      (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2))}
    (hZ : Z.IsPPT (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2)) :
    let w : ℕ → ℕ := fun κ => κ + 1
    let F := fsfeCircuitFamily 2 w w bitwiseAndOrFamily
    (∀ κ, (bitwiseAndOrFamily κ).size = 2 * (κ + 1)) ∧
    F.IsPPT (sfeFamilyPartyPort 2) (sfeBackPort 2) ∧
    Computational.ReplyCap (fun κ set => corruptRouter set (F.toProtocol κ set))
      WordInterface.empty (sfeFamilyPartyPort 2) (sfeFamilyIdealNetPort 2) Cset Z ∧
    Cslib.Probability.IsPPT encBool
      (fun κ z => exec F.toProtocol (dummyAdversary 2 _ _) Cset Z κ z) ∧
    ¬ Machine.IsReplyBounded F.toProtocol WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort 2) (sfeBackPort 2)) := by
  intro w F
  have hF := fsfeCircuitFamily_isPPT 2 bitwiseAndOrFamily computable_succ_bin
    computable_bitwiseAndOrFamily_code
  have hwPoly : PolynomiallyBounded w := PolynomiallyBounded.id.add (.const 1)
  have hcap := fsfeCircuitFamily_replyCap 2 bitwiseAndOrFamily hwPoly Cset Z
  have hcapA := Computational.ReplyCap.of_global Z Cset
    (Machine.IsReplyBounded.liftRight (iL := WordInterface.net (sfeFamilyPartyPort 2))
      (Machine.isReplyBounded_id (WordInterface.net (sfeFamilyIdealNetPort 2))))
  have hcapF := fsfeCircuitFamily_replyCap 2 bitwiseAndOrFamily hwPoly Cset
    (absorbAdversary Cset (dummyAdversary 2 _ _) Z)
  refine ⟨fun κ => (two_mul (κ + 1)).symm, hF, hcap,
    isPPT_exec_of_reachable (WordPort.computable_partyIndex sfeFamilyInputPort)
      hF.toProtocol (Adversary.isPPT_dummyAdversary 2 (sfeFamilyIdealNetPort 2)) hZ Cset
      hcapA hcapF,
    fun hrb => ?_⟩
  obtain ⟨B, hB⟩ := (fsfeCircuitFamily_isReplyBounded_iff 2 w w bitwiseAndOrFamily).mp hrb
  have := hB B
  dsimp only [w] at this
  omega

/-- Growing-input, constant-output family (`wIn κ = κ + 1`, `wOut κ = 1`, `size = κ + 1`): both
`IdealFunctionality.IsPPT` and global `Machine.IsReplyBounded` hold, plus `n = 0` and zero-width
`n = 1, 3` boundary witnesses. -/
private example :
    let F1 := fsfeCircuitFamily 2 (fun κ => κ + 1) (fun _ => 1) bitwiseAndLastFamily
    let zeroC (n : ℕ) : (κ : ℕ) → Circuit Boolean.signature (n * 0) (n * 0) :=
      fun _ => Circuit.wiring Boolean.signature _root_.id
    (∀ κ, (bitwiseAndLastFamily κ).size = κ + 1) ∧
    F1.IsPPT (sfeFamilyPartyPort 2) (sfeBackPort 2) ∧
    Machine.IsReplyBounded F1.toProtocol WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort 2) (sfeBackPort 2)) ∧
    (fsfeCircuitFamily 0 (fun _ => 0) (fun _ => 0) (zeroC 0)).toProtocol.PolyBounded 0 ∧
    (fsfeCircuitFamily 1 (fun _ => 0) (fun _ => 0) (zeroC 1)).IsPPT
      (sfeFamilyPartyPort 1) (sfeBackPort 1) ∧
    (fsfeCircuitFamily 3 (fun _ => 0) (fun _ => 0) (zeroC 3)).IsPPT
      (sfeFamilyPartyPort 3) (sfeBackPort 3) :=
  ⟨fun _ => rfl,
    fsfeCircuitFamily_isPPT 2 bitwiseAndLastFamily computable_succ_bin
      computable_bitwiseAndLastFamily_code,
    (fsfeCircuitFamily_isReplyBounded_iff 2 _ _ bitwiseAndLastFamily).mpr ⟨1, fun _ => le_rfl⟩,
    fsfeCircuitFamily_polyBounded 0 _ _ _,
    fsfeCircuitFamily_isPPT 1 _ (.const 0) (.const _),
    fsfeCircuitFamily_isPPT 3 _ (.const 0) (.const _)⟩

/-- Concrete `κ = 2` (`wIn = wOut = 3`) trace: wrong-length rejection (too short and too long)
without locking the slot, write-once lock, pre-submission silence, early-delivery no-op, distinct
per-party bitwise AND/OR outputs, selective abort persistence, and codec round-trip/length bound. -/
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let step := SFEFamilyState.input w w bitwiseAndOrFamily
    let s0 : SFEFamilyState 2 := { secParam := 2 }
    let sShort := step 0 (.input [true]) s0
    let sLong := step 0 (.input [true, false, true, false]) s0
    let s1 := (step 0 (.input [true, false, true]) sShort.2).2
    let s1Dup := (step 0 (.input [false, false, false]) s1).2
    let prePoll := step 0 .query s1Dup
    let earlyDel := SFEFamilyState.backdoor (.deliver 0) s1Dup
    let s2 := (step 1 (.input [true, true, false]) earlyDel.2).2
    let sDel0 := (SFEFamilyState.backdoor (.deliver 0) s2).2
    let sDelBoth := (SFEFamilyState.backdoor (.deliver 1) sDel0).2
    let sAb := (SFEFamilyState.backdoor (.deliver 1) (SFEFamilyState.backdoor .abort sDel0).2).2
    sShort = (none, s0) ∧
    sLong = (none, s0) ∧
    prePoll = (none, s1Dup) ∧
    earlyDel = (.ack, s1Dup) ∧
    (step 0 .query sDelBoth).1 = some (.output [true, false, false]) ∧
    (step 1 .query sDelBoth).1 = some (.output [true, true, true]) ∧
    (step 0 .query sAb).1 = some (.output [true, false, false]) ∧
    (step 1 .query sAb).1 = some .aborted ∧
    (sfeFamilyStateDecoder 2).decode (encSFEFamilyState 2 sDelBoth) = sDelBoth ∧
    (encSFEFamilyState 2 sDelBoth).length ≤ 2 * 2 + 4 * 2 * 3 + 8 * 2 + 4 ∧
    (sfeFamilyPartyPort 2).reply (some (.output [true, false])) = [true, true, true, false] := by
  refine ⟨SFEFamilyState.input_of_length_ne _ _ _ 0 (by decide),
    SFEFamilyState.input_of_length_ne _ _ _ 0 (by decide),
    SFEFamilyState.input_query_of_not_allSubmitted _ _ _ 0 (j := 1) rfl rfl,
    SFEFamilyState.backdoor_deliver_of_not_allSubmitted 0 (j := 1) rfl,
    rfl, rfl, rfl,
    congrArg Prod.fst (SFEFamilyState.input_query_of_aborted _ _ _ 1 rfl rfl),
    (sfeFamilyStateDecoder 2).decode_enc _,
    length_encSFEFamilyState_le_of_valid (wIn := fun κ => κ + 1) (κ := 2)
      ⟨rfl, fun i v hv => by
        fin_cases i
        · change some [true, false, true] = some v at hv
          cases hv
          rfl
        · change some [true, true, false] = some v at hv
          cases hv
          rfl⟩,
    by decide⟩

/-- Fixed-`κ` `eval_exec` bridge witnesses: honest evaluation and abort for every `κ` via
`sfeOfTypedEnv`, plus a raw `List Bool` execution at `κ = 2` that submits a wrong-length input
before valid 3-bit inputs and observes party `0`'s exact bitwise AND `[true, false, false]`. -/
private example (κ : ℕ) (x : Fin 2 → BitString (κ + 1)) (target : Fin 2) (z : List Bool) :
    let w : ℕ → ℕ := fun k => k + 1
    let F := fsfeCircuitFamily 2 w w bitwiseAndOrFamily
    let fκ := Cslib.Crypto.Protocols.MPC.circuitFunctionality 2 (κ + 1) (κ + 1)
      (bitwiseAndOrFamily κ)
    let rawZ : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RoutedNetQ 2 (SFEInput (List Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (List Bool)) (SFEBackdoorReply 2)) := fun _ _ => do
      let _ ← queryParty (0 : Fin 2) (.input [false])
      let _ ← queryParty (0 : Fin 2) (.input [true, false, true])
      let _ ← queryParty (1 : Fin 2) (.input [true, true, false])
      let _ ← queryAdv (.inr (.deliver 0))
      let out ← queryParty (0 : Fin 2) .query
      return decide (out = some (.output [true, false, false]))
    (exec F.toProtocol (dummyAdversary 2 _ _) ∅
        (sfeOfTypedEnv (honestSFEEnv fκ x target)) κ z).eval = PMF.pure true ∧
    (exec F.toProtocol (dummyAdversary 2 _ _) ∅
        (sfeOfTypedEnv (abortSFEEnv (Out := BitString (κ + 1)) x target)) κ z).eval =
      PMF.pure true ∧
    (exec F.toProtocol (dummyAdversary 2 _ _) ∅ rawZ 2 z).eval = PMF.pure true := by
  intro w F fκ rawZ
  refine ⟨(eval_exec_fsfeCircuitFamily_ofTyped 2 w w bitwiseAndOrFamily ∅ κ _ z).trans
      (eval_exec_honestSFEEnv fκ x target κ z),
    (eval_exec_fsfeCircuitFamily_ofTyped 2 w w bitwiseAndOrFamily ∅ κ _ z).trans
      (eval_exec_abortSFEEnv fκ x target κ z), ?_⟩
  rw [exec_dummyAdversary, Machine.run]
  let s0 : SFEFamilyState 2 := { secParam := 2 }
  let s1 := (SFEFamilyState.input w w bitwiseAndOrFamily 0 (.input [true, false, true]) s0).2
  let s2 := (SFEFamilyState.input w w bitwiseAndOrFamily 1 (.input [true, true, false]) s1).2
  let s3 := (SFEFamilyState.backdoor (.deliver 0) s2).2
  have hbad : SFEFamilyState.input w w bitwiseAndOrFamily 0 (.input [false]) s0 = (none, s0) :=
    SFEFamilyState.input_of_length_ne _ _ _ 0 (by decide)
  let xLit : Fin 2 → List Bool :=
    fun i => if i = 0 then [true, false, true] else [true, true, false]
  have hs3 : s3.sfe.inputs = fun i => some (xLit i) := funext fun i => by fin_cases i <;> rfl
  have hd3 : s3.sfe.delivered 0 = true := rfl
  have hκ3 : s3.secParam = 2 := rfl
  have hout : (SFEFamilyState.input w w bitwiseAndOrFamily 0 .query s3).1 =
      some (.output [true, false, false]) := by
    simp only [SFEFamilyState.input, SFEFamilyState.inputWith, SFEState.partyOutput,
      SFEState.eval?, hd3, hs3, ↓reduceIte, Option.isSome_some, implies_true, ↓reduceDIte,
      Option.get_some, Option.map_some]
    rw [congrArg (fun k => circuitFamilyEval 2 (w k) (w k) (bitwiseAndOrFamily k) xLit 0) hκ3]
    exact congrArg (fun v => some (SFEOutput.output v))
      (show circuitFamilyEval 2 3 3 (bitwiseAndOrFamily 2) xLit 0 = [true, false, false] by decide)
  let M := corruptRouter ∅ (F.toProtocol 2 ∅)
  let mkSt (s : SFEFamilyState 2) : M.State := s
  have hinit : M.init = pure (mkSt s0) := rfl
  have hp (i : Fin 2) (inp : SFEInput (List Bool)) (s : SFEFamilyState 2) :
      (M.handle (.inl (i, inp))).run (mkSt s) =
        pure ((SFEFamilyState.input w w bitwiseAndOrFamily i inp s).1,
          mkSt (SFEFamilyState.input w w bitwiseAndOrFamily i inp s).2) := by
    dsimp only [M]
    rw [corruptRouter_handle_inl_of_notMem ∅ _ (Finset.notMem_empty _)]
    exact ProbOracleComp.sample_pure _
  have hb (q : SFEBackdoor 2) (s : SFEFamilyState 2) :
      (M.handle (.inr (.inr q))).run (mkSt s) =
        pure (Sum.inr (SFEFamilyState.backdoor q s).1,
          mkSt (SFEFamilyState.backdoor q s).2) := by
    dsimp only [M]
    rw [corruptRouter_handle_inr_inr]
    change (fun r => (Sum.inr r.1, mkSt r.2)) <$>
      ProbOracleComp.sample (pure (SFEFamilyState.backdoor q s)) = _
    rw [ProbOracleComp.sample_pure, map_pure]
  have hlink : M.link (rawZ 2 z) = pure true := by
    simp only [Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind, rawZ, queryParty,
      queryAdv, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, hp, hb,
      hbad, map_pure]
    exact congrArg pure (decide_eq_true hout)
  change (Machine.closeProgram (M.link (rawZ 2 z))).eval = PMF.pure true
  rw [hlink, Machine.closeProgram_pure, ProbComp.eval_pure]

/-- External `module`-mode instantiation of `CodeLayout` polynomial-time certificates on the
growing `bitwiseAndOrFamily` and `bitwiseAndLastFamily` families, plus word-port reply-length
bounds and round-trips. -/
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let cap := gmwCircuitFamilyCap 2 w w bitwiseAndOrFamily
    ComputableInPolyTime w encUnary encUnary ∧
    ComputableInPolyTime w encUnary encNat ∧
    ComputableInPolyTime cap encUnary encUnary ∧
    ComputableInPolyTime cap encUnary encNat ∧
    ComputableInPolyTime (gmwCircuitFamilyCap 2 w (fun _ => 1) bitwiseAndLastFamily)
      encUnary encNat ∧
    ComputableInPolyTime (fun κ => gmwWireSpec 2 (w κ) (w κ) (bitwiseAndOrFamily κ))
      encUnary (encGMWWireSpec 2) ∧
    ComputableInPolyTime
      (fun p : ℕ × Fin 2 => gmwPartyOpenWires 2 (w p.1) (w p.1) (bitwiseAndOrFamily p.1) p.2)
      (encProd encUnary (encFinEnum (Fin 2))) (encList encNat) ∧
    ComputableInPolyTime
      (fun p : ℕ × ℕ => gmwSpecOp 2 (w p.1) (w p.1) (bitwiseAndOrFamily p.1) p.2)
      (encProd encUnary encNat) (encSilentOption (encAuthGMWWireOp 2)) ∧
    (gmwCircuitFamilyRealNetPort 2).queryDecoder.decode
      ((gmwCircuitFamilyRealNetPort 2).query (.inr (.inl ()))) = .inr (.inl ()) ∧
    (gmwCircuitFamilyRealNetPort 2).replyDecoder.decode
      ((gmwCircuitFamilyRealNetPort 2).reply (.inl (some (.output [true, false])))) =
        .inl (some (.output [true, false])) ∧
    ((gmwAuthComposeNetPort 2).reply (.inl ())).length ≤ 19 ∧
    ((gmwCircuitFamilyRealNetPort 2).reply (.inl (some (.output [true, false])))).length ≤ 20 := by
  have hw : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hC := computable_bitwiseAndOrFamily_code
  have hcapU := computableInPolyTime_gmwCircuitFamilyCap_unary 2 hw hC
  refine ⟨computable_wOut_of_code 2 hC,
    computableInPolyTime_gmwCircuitFamily_wOut 2 hC,
    hcapU,
    computableInPolyTime_gmwCircuitFamilyCap 2 hw hC,
    computableInPolyTime_gmwCircuitFamilyCap 2 hw computable_bitwiseAndLastFamily_code,
    computableInPolyTime_gmwCircuitFamily_wireSpec 2 hw hC,
    computableInPolyTime_gmwCircuitFamily_partyOpenWires 2 hw hC,
    computableInPolyTime_gmwCircuitFamily_specOp 2 hw hC,
    (gmwCircuitFamilyRealNetPort 2).queryDecoder.decode_enc _,
    (gmwCircuitFamilyRealNetPort 2).replyDecoder.decode_enc _,
    length_gmwAuthComposeNetPort_reply_le 2 (.inl ()),
    length_gmwCircuitFamilyRealNetPort_reply_le 2 (.inl (some (.output [true, false]))) (B := 2)
      fun v hv => by
        cases hv
        decide⟩

/-- Concrete `decide` checks for `gmwCodeWireSpec`, `gmwCodePartyOpenWires`, `gmwCodeSpecOp`, and
`gmwCodeCap` across `bitwiseAndOrFamily 0` (`.and` and 3-wire `.or` expansion), all five
`Boolean.Op` tags (`.const false`, `.const true`, `.not`, `.and`, `.or`), `wIn = 0` / `n = 0`
boundaries, and the self-referential raw-code translation `([(.not, [0])], [])` at `wIn = 0`,
paired with exact agreement on `bitwiseAndOrFamily 0`. -/
private example :
    let c0 := (bitwiseAndOrFamily 0).code
    let allOps : Cslib.Complexity.CircuitCode :=
      ([(.const false, []), (.const true, []), (.not, [0]), (.and, [0, 1]), (.or, [2, 3])], [4])
    gmwCodeOutBase 2 1 c0 = 12 ∧
    gmwCodeCap 2 1 c0 = 14 ∧
    gmwCodePartyOpenWires 2 1 c0 0 = [5, 12] ∧
    gmwCodePartyOpenWires 2 1 c0 1 = [5, 13] ∧
    gmwCodeSpecOp 2 1 c0 0 = some (.input 0) ∧
    gmwCodeSpecOp 2 1 c0 1 = some (.input 1) ∧
    gmwCodeSpecOp 2 1 c0 6 = none ∧
    gmwCodeSpecOp 2 1 c0 8 = some (.gate (.and 0 1)) ∧
    gmwCodeSpecOp 2 1 c0 9 = some (.gate (.xor 0 1)) ∧
    gmwCodeSpecOp 2 1 c0 10 = some (.gate (.and 0 1)) ∧
    gmwCodeSpecOp 2 1 c0 11 = some (.gate (.xor 9 10)) ∧
    gmwCodeSpecOp 2 1 c0 12 = some (.gate (.xor 8 5)) ∧
    gmwCodeSpecOp 2 1 c0 13 = some (.gate (.xor 11 5)) ∧
    gmwCodeWireSpec 2 1 c0 = gmwWireSpec 2 1 1 (bitwiseAndOrFamily 0) ∧
    gmwCodeSpecOp 1 1 allOps 6 = some (.gate (.const false)) ∧
    gmwCodeSpecOp 1 1 allOps 9 = some (.gate (.const true)) ∧
    gmwCodeSpecOp 1 1 allOps 12 = some (.gate (.not 0)) ∧
    gmwCodeSpecOp 1 1 allOps 15 = some (.gate (.and 0 6)) ∧
    gmwCodeSpecOp 1 1 allOps 18 = some (.gate (.xor 16 17)) ∧
    gmwCodeWireSpec 2 0 ([], []) = [(0, .gate (.const false)), (1, .gate (.xor 0 0))] ∧
    gmwCodeWireSpec 0 3 ([], []) = [(0, .gate (.const false)), (1, .gate (.xor 0 0))] ∧
    gmwCodeWireSpec 1 0 ([(.not, [0])], []) =
      [(0, .gate (.const false)), (1, .gate (.xor 0 0)), (4, .gate (.not 4))] :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide,
    gmwCodeWireSpec_eq_gmwWireSpec 2 1 1 (bitwiseAndOrFamily 0),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- External `module`-mode instantiation of `DenseAuthState` polynomial-time certificates
(`computableInPolyTime_empty` and `computableInPolyTime_normalizeCap`) on the growing
`bitwiseAndOrFamily` capacity schedule (at `n = 2`) and at `n = 0`. -/
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let cap : ℕ → ℕ := fun κ => gmwCapVal 2 (w κ) (w κ) (bitwiseAndOrFamily κ)
    ComputableInPolyTime
      (fun κ => (DenseAuthState.empty (cap κ) true : DenseAuthState 2))
      encUnary (encDenseAuthState 2) ∧
    ComputableInPolyTime
      (fun p : ℕ × DenseAuthState 2 => p.2.normalizeCap (cap p.1))
      (encProd encUnary (encDenseAuthState 2)) (encDenseAuthState 2) ∧
    ComputableInPolyTime
      (fun κ => (DenseAuthState.empty (w κ) false : DenseAuthState 0))
      encUnary (encDenseAuthState 0) ∧
    ComputableInPolyTime
      (fun p : ℕ × DenseAuthState 0 => p.2.normalizeCap (w p.1))
      (encProd encUnary (encDenseAuthState 0)) (encDenseAuthState 0) := by
  have hw : ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hcap : ComputableInPolyTime
      (fun κ => gmwCapVal 2 (κ + 1) (κ + 1) (bitwiseAndOrFamily κ)) encUnary encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (.const 12) hw) (.const 2)).of_enc_eq fun κ => by
        congr 1
        rw [gmwCapVal_eq, gmwOutBase_eq]
        change 2 * (2 * (κ + 1)) + 2 + 3 * ((κ + 1) + (κ + 1)) + 2 * (κ + 1) = 12 * (κ + 1) + 2
        omega
  exact ⟨DenseAuthState.computableInPolyTime_empty 2 hcap (.const true),
    DenseAuthState.computableInPolyTime_normalizeCap 2 (hcap.comp (.fst _ _)) (.snd _ _),
    DenseAuthState.computableInPolyTime_empty 0 hw (.const false),
    DenseAuthState.computableInPolyTime_normalizeCap 0 (hw.comp (.fst _ _)) (.snd _ _)⟩

/-- Concrete `DenseAuthState` normalization (negative invalid witness: oversized `wires`, empty
`inputVal`, out-of-bounds `.gate (.not 99)` dropped while `.gate (.not 1)` is kept, plus
idempotence on valid states), decoder round-trips at `n = 0` and `n = 2`, exact `M = 0` bound
sharpness (`9` bits), a multi-step commit/gate/deliver/open/selective-abort trace (repeated
`.openTo` and `.deliverOpen` leave the state unchanged, `canAbort = false` is a no-op),
malformed-spec synchronization (first duplicate entry wins, out-of-bounds operand and wire ID
dropped), concrete honest synchronization overwriting stale honest entries while preserving a
corrupted party's entry, and exact `gmwSimSyncHonest` commutation on `bitwiseAndOrFamily 0`. -/
private example :
    let bad : DenseAuthState 2 :=
      { wires := [some true, none, none, some false]
        inputVal := []
        wireCmd := [fun j => if j = 0 then some (.gate (.not 99)) else some (.gate (.not 1))] }
    let norm := bad.normalizeCap 3
    let s0 : DenseAuthState 2 := DenseAuthState.empty 3 true
    let s1 := (s0.stepInput 3 0 (.commitInput 0 0 true)).2
    let s2 := (s1.stepInput 3 1 (.commitInput 0 0 false)).2
    let s3 := (s2.stepInput 3 0 (.commitInput 1 1 false)).2
    let s4 := (s3.stepInput 3 1 (.commitInput 1 1 false)).2
    let s5 := (s4.stepInput 3 0 (.gate 2 (.xor 0 1))).2
    let s6 := (s5.stepInput 3 1 (.gate 2 (.xor 0 1))).2
    let s7 := (s6.stepBackdoor 3 (.deliverWire 0 (.input 0))).2
    let s8 := (s7.stepBackdoor 3 (.deliverWire 1 (.input 1))).2
    let s9 := (s8.stepBackdoor 3 (.deliverWire 2 (.gate (.xor 0 1)))).2
    let s10 := (s9.stepInput 3 0 (.openTo 2 0)).2
    let s11 := (s10.stepInput 3 1 (.openTo 2 0)).2
    let s12 := (s11.stepBackdoor 3 (.deliverOpen 2 0)).2
    let s13 := (s12.stepBackdoor 3 .abort).2
    let pre := ((((DenseAuthState.empty 14 true : DenseAuthState 2).stepInput 14 0
      (.commitInput 0 0 true)).2.stepInput 14 0 (.gate 9 (.const true))).2.stepInput 14 1
      (.gate 9 (.const false))).2
    let spec14 : List (ℕ × AuthGMWWireOp 2) :=
      [(0, .input 0), (1, .input 1), (9, .gate (.xor 0 1))]
    let opens14 : Fin 2 → List ℕ := fun r => if r = 0 then [5, 12] else [5, 13]
    let synced := pre.syncHonest 14 1 spec14 opens14 {1} (fun _ => true)
    let malformed := s13.syncHonest 3 1
      [(0, .gate (.const true)), (0, .gate (.const false)), (1, .gate (.not 99)),
        (7, .gate (.const true))] (fun _ => [2, 2, 9]) {1} (fun _ => true)
    let M0 := gmwCapVal 2 1 1 (bitwiseAndOrFamily 0)
    ¬ bad.Valid 3 ∧
    bad.evalWireOp 99 (.gate (.not 0)) =
      (bad.toBoundedAuthState 3).toAuthState.evalWireOp 99 (.gate (.not 0)) ∧
    bad.evalWireOp 0 (.input 0) =
      (bad.toBoundedAuthState 3).toAuthState.evalWireOp 0 (.input 0) ∧
    norm.Valid 3 ∧
    norm.wires = [some true, none, none] ∧
    norm.inputVal.length = 3 ∧
    norm.wireCmd.getD 0 (fun _ => none) 0 = none ∧
    norm.wireCmd.getD 0 (fun _ => none) 1 = some (.gate (.not 1)) ∧
    norm.normalizeCap 3 = norm ∧
    (encDenseAuthState 2 norm).length ≤ denseAuthStateBound 2 3 ∧
    (encDenseAuthState 2 (DenseAuthState.empty 0 false)).length = denseAuthStateBound 2 0 ∧
    (denseAuthStateDecoder 2).decode (encDenseAuthState 2 norm) = norm ∧
    (denseAuthStateDecoder 0).decode (encDenseAuthState 0 (DenseAuthState.empty 2 false)) =
      DenseAuthState.empty 2 false ∧
    (s13.stepInput 3 0 (.queryOpen 2)).1 = some (.opened true) ∧
    (s13.stepInput 3 1 (.queryOpen 2)).1 = some .aborted ∧
    (s11.stepInput 3 1 (.openTo 2 0)).2 = s11 ∧
    (s12.stepBackdoor 3 (.deliverOpen 2 0)).2 = s12 ∧
    malformed.wireCmd.map (· 0) = [some (.gate (.const true)), none, none] ∧
    malformed.wireCmd.map (· 1) = s13.wireCmd.map (· 1) ∧
    malformed.openVote.map (· 1 0) = [false, false, true] ∧
    ((DenseAuthState.empty 3 false : DenseAuthState 2).stepBackdoor 3 .abort).2.aborted = false ∧
    synced.inputVal.getD 0 (fun _ => none) 0 = some false ∧
    synced.inputVal.getD 1 (fun _ => none) 0 = none ∧
    synced.wireCmd.getD 9 (fun _ => none) 0 = some (.gate (.xor 0 1)) ∧
    synced.wireCmd.getD 9 (fun _ => none) 1 = some (.gate (.const false)) ∧
    synced.openVote.getD 12 (fun _ _ => false) 0 0 = true ∧
    synced.openVote.getD 12 (fun _ _ => false) 0 1 = false ∧
    synced.syncHonest 14 1 spec14 opens14 {1} (fun _ => true) = synced ∧
    M0 = 14 ∧
    ((pre.syncHonest M0 1 (gmwWireSpec 2 1 1 (bitwiseAndOrFamily 0))
        (gmwPartyOpenWires 2 1 1 (bitwiseAndOrFamily 0)) {1} (fun _ => true)).toBoundedAuthState
        M0).toAuthState =
      gmwSimSyncHonest (bitwiseAndOrFamily 0) {1} (fun _ => true)
        (pre.toBoundedAuthState M0).toAuthState := by
  refine ⟨fun hv => absurd hv.wires_length (by decide),
    DenseAuthState.evalWireOp_toAuthState _ (by simp [AuthGMWWireOp.deps]),
    DenseAuthState.evalWireOp_toAuthState _ (by decide),
    DenseAuthState.valid_normalizeCap 3 _,
    ?_, ?_, ?_, ?_,
    DenseAuthState.normalizeCap_eq_self_of_valid (DenseAuthState.valid_normalizeCap 3 _),
    DenseAuthState.length_enc_normalizeCap_le 3 _,
    by decide,
    (denseAuthStateDecoder 2).decode_enc _,
    (denseAuthStateDecoder 0).decode_enc _,
    by decide, by decide, rfl, rfl,
    ?_, ?_, ?_,
    by decide,
    ?_, ?_, ?_, ?_, ?_, ?_,
    DenseAuthState.syncHonest_idem 14 1 _ _ {1} (fun _ => true) _,
    (by
      rw [gmwCapVal_eq, gmwOutBase_eq]
      decide),
    DenseAuthState.toAuthState_syncHonest (bitwiseAndOrFamily 0) {1} (fun _ => true) _⟩
  all_goals
    first
    | rw [DenseAuthState.normalizeCap_eq]
    | rw [DenseAuthState.syncHonest_eq]
    decide

/-! ### External `module`-mode tests for `CircuitFamily.Hybrid` and `CircuitFamily.HybridPPT` -/

section CircuitFamilyHybridTests

open Cslib.Probability

private def notProg (m : ℕ) : (k : ℕ) → k ≤ m → Program Boolean.signature m k
  | 0, _ => .empty
  | k + 1, hk =>
    (notProg m k (Nat.le_of_succ_le hk)).gate ⟨.not, fun _ => .input ⟨k, by omega⟩⟩

private theorem code_notProg (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (notProg m k hk).code = (List.range k).map fun j => (Boolean.Op.not, [j])
  | 0, _ => rfl
  | k + 1, hk => by
    rw [notProg, Program.code_gate, code_notProg m k (Nat.le_of_succ_le hk),
      List.range_succ, List.map_append, List.map_singleton]
    rfl

/-- Growing `n`-party bitwise-NOT family (`wIn κ = wOut κ = κ + 1`, `size = n * (κ + 1)`), covering
`.not` and `n = 0, 1, 3` alongside the existing 2-party `bitwiseAndOrFamily`. -/
private def growingNotFamily (n κ : ℕ) :
    Circuit Boolean.signature (n * (κ + 1)) (n * (κ + 1)) where
  size := n * (κ + 1)
  program := notProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  outputs u := .gate u

private theorem computable_succ_unary :
    ComputableInPolyTime (fun κ : ℕ => κ + 1) encUnary encUnary :=
  ComputableInPolyTime.unary_add' .id' (.const 1)

private theorem computable_growingNotFamily_code (n : ℕ) :
    ComputableInPolyTime (fun κ => (growingNotFamily n κ).code) encUnary Boolean.encCode := by
  have hm : ComputableInPolyTime (fun κ : ℕ => n * (κ + 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const n) computable_succ_unary
  have hgates : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun j => (Boolean.Op.not, [j]))
      encUnary (encList Boolean.encGate) :=
    ComputableInPolyTime.listTabulate hm
      ((ComputableInPolyTime.const Boolean.Op.not).prod
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) (.const [])))
  have houts : ComputableInPolyTime
      (fun κ : ℕ => (List.range (n * (κ + 1))).map fun u => n * (κ + 1) + u)
      encUnary (encList encNat) :=
    ComputableInPolyTime.listTabulate hm
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (hm.comp (.fst _ _)) (.snd _ _)))
  refine (hgates.prod houts).of_enc_eq fun κ => congrArg Boolean.encCode (Prod.ext ?_ ?_)
  · exact code_notProg (n * (κ + 1)) (n * (κ + 1)) le_rfl
  · refine List.ext_getElem (by simp [growingNotFamily, Circuit.code]) fun u _ _ => ?_
    simp [growingNotFamily, Circuit.code, Wire.toNat_gate]

/-- Concrete `decide` checks for `gmwDecodeOpenReplies` precedence, `sfeInputToBitString?`, and
`gmwCodePartyCmds` (owner vs. dummy non-owner input bits, `.and`, 3-wire `.or`, `.not`, `.openTo`,
and zero-width barrier-only output), plus `length_gmwCodePartyCmds_le` and
`gmwCodePartyCmds_wiresLt`. -/
private example :
    let c0 := gmwCodePartyCmds 2 1 (bitwiseAndOrFamily 0).code 0 [true]
    let c1 := gmwCodePartyCmds 2 1 (bitwiseAndOrFamily 0).code 1 [true]
    let c1k1 := gmwCodePartyCmds 2 2 (bitwiseAndOrFamily 1).code 1 [false, true]
    let cNot := gmwCodePartyCmds 3 1 (growingNotFamily 3 0).code 2 [true]
    let zeroC : Circuit Boolean.signature (2 * 0) (2 * 0) :=
      Circuit.wiring Boolean.signature _root_.id
    gmwDecodeOpenReplies [] = none ∧
    gmwDecodeOpenReplies [some (.opened false)] = some (.output []) ∧
    gmwDecodeOpenReplies [some (.opened true), some (.opened false), some (.opened true)] =
      some (.output [false, true]) ∧
    gmwDecodeOpenReplies [some (.opened false), some .aborted, some (.opened true)] =
      some .aborted ∧
    gmwDecodeOpenReplies [some (.opened false), none] = none ∧
    gmwDecodeOpenReplies [some (.opened false), some .wireReady] = none ∧
    gmwDecodeOpenReplies [some .wireReady, some .aborted] = some .aborted ∧
    sfeInputToBitString? 2 (.input [true]) = none ∧
    sfeInputToBitString? 2 (.input [true, false, true]) = none ∧
    sfeInputToBitString? 2 .query = some .query ∧
    (sfeInputToBitString? 2 (.input [true, false])).isSome = true ∧
    (sfeInputToBitString? 0 (.input [])).isSome = true ∧
    AuthGMWInput.commitInput 0 0 true ∈ c0 ∧
    AuthGMWInput.commitInput 1 1 false ∈ c0 ∧
    AuthGMWInput.commitInput 0 0 false ∈ c1 ∧
    AuthGMWInput.commitInput 1 1 true ∈ c1 ∧
    AuthGMWInput.gate (gmwGateOut 2 1 0) (.and 0 1) ∈ c0 ∧
    AuthGMWInput.gate (gmwGateAux1 2 1 1) (.xor 0 1) ∈ c0 ∧
    AuthGMWInput.gate (gmwGateAux2 2 1 1) (.and 0 1) ∈ c0 ∧
    AuthGMWInput.gate (gmwGateOut 2 1 1)
      (.xor (gmwGateAux1 2 1 1) (gmwGateAux2 2 1 1)) ∈ c0 ∧
    AuthGMWInput.openTo (gmwZeroBarrier 2 1) 0 ∈ c0 ∧
    AuthGMWInput.openTo (gmwZeroBarrier 2 1) 1 ∈ c0 ∧
    AuthGMWInput.commitInput 0 0 false ∈ c1k1 ∧
    AuthGMWInput.commitInput 2 1 false ∈ c1k1 ∧
    AuthGMWInput.commitInput 3 1 true ∈ c1k1 ∧
    AuthGMWInput.gate (gmwGateOut 3 1 2) (.not 2) ∈ cNot ∧
    gmwCodePartyCmds 2 0 zeroC.code 0 [] =
      [.gate 0 (.const false), .gate 1 (.xor 0 0), .openTo 1 0, .openTo 1 1] ∧
    c0.length ≤ gmwCodeCap 2 1 (bitwiseAndOrFamily 0).code + 2 * (2 / 2 + 1) ∧
    ∀ cmd ∈ c0, cmd.wiresLt (gmwCapVal 2 1 1 (bitwiseAndOrFamily 0)) :=
  ⟨by decide, by simp [gmwDecodeOpenReplies], by simp [gmwDecodeOpenReplies],
   by simp [gmwDecodeOpenReplies], by decide, by decide, by simp [gmwDecodeOpenReplies],
   by decide, by decide, by simp [sfeInputToBitString?], by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   length_gmwCodePartyCmds_le 2 1 (bitwiseAndOrFamily 0).code 0 [true],
   fun _ h => gmwCodePartyCmds_wiresLt (bitwiseAndOrFamily 0) 0 [true] h⟩

/-- Fold semantics, decoder agreement, wrong-length non-locking rejection, write-once duplicate
rejection, honest query step, routed corrupted-party isolation, coin-freeness, and explicit
`Protocol.PolyBounded` (`gmwCapVal = 12 * κ + 14`) on `bitwiseAndOrFamily`. -/
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let C1 := bitwiseAndOrFamily 1
    let st₀ : Fin 2 → Bool := fun _ => false
    let a₀ : AuthGMWState 2 := { cap := gmwCapVal 2 2 2 C1 }
    let a₁ := (gmwCodePartyCmds 2 2 C1.code 1 [false, true]).foldl
      (fun st cmd => (st.onInput 1 cmd).2) a₀
    let p : Polynomial ℕ := 12 * Polynomial.X + 14
    a₁.inputVal 2 1 = some false ∧ a₁.inputVal 3 1 = some true ∧ a₁.wireCmd 0 0 = none ∧
    (maliciousGMWCircuitFamilyHybridHandle 2 w w bitwiseAndOrFamily 1
      (.inl (0, .input [true]))).run st₀ = pure (none, st₀) ∧
    ((gmwCircuitFamilyAuthMachine 2 w w bitwiseAndOrFamily 1 {1}).handle
      (.inl (0, .input [true, false]))).run (st₀, a₀) =
      pure (none, (Function.update st₀ 0 true,
        (gmwCodePartyCmds 2 2 C1.code 0 [true, false]).foldl
          (fun s cmd => (s.onInput 0 cmd).2) a₀)) ∧
    (maliciousGMWCircuitFamilyHybridHandle 2 w w bitwiseAndOrFamily 1
      (.inl (0, .input [false, true]))).run (Function.update st₀ 0 true) =
      pure (none, Function.update st₀ 0 true) ∧
    ((gmwCircuitFamilyAuthMachine 2 w w bitwiseAndOrFamily 1 {1}).handle
      (.inl (0, .query))).run (st₀, { a₀ with aborted := true }) =
      pure (some .aborted, (st₀, { a₀ with aborted := true })) ∧
    (∃ st', st' 1 = false ∧
      ((gmwCircuitFamilyAuthMachine 2 w w bitwiseAndOrFamily 1 {0}).handle
        (.inr (.inl (0, .input [true])))).run (st₀, a₀) = pure (.inl none, (st', a₀))) ∧
    OracleComp.QueriesSatisfy (Sum.elim (fun _ => False) (fun _ => True))
      ((maliciousGMWCircuitFamilyHybridHandle 2 w w bitwiseAndOrFamily 1
        (.inl (0, .query))).run st₀) ∧
    (compose (maliciousGMWCircuitFamilyHybrid 2 w w bitwiseAndOrFamily)
      (fAuthGMW 2 (gmwCircuitFamilyCap 2 w w bitwiseAndOrFamily)).toProtocol).PolyBounded
      (2 * p + Polynomial.C 2 + 1) := by
  intro w C1 st₀ a₀ a₁ p
  have hf := foldl_gmwCodePartyCmds C1 1 [false, true] (s := a₀) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨st', hst', hstep⟩ := gmwCircuitFamilyAuthMachine_handle_inr_inl
    w w bitwiseAndOrFamily 1 {0} 0 (.input [true]) st₀ a₀
  refine ⟨?_, ?_, ?_,
    maliciousGMWCircuitFamilyHybridHandle_input_of_length_ne 2 w w bitwiseAndOrFamily
      1 0 (by decide) st₀,
    by
      rw [gmwCircuitFamilyAuthMachine_handle_inl_notMem_input w w bitwiseAndOrFamily 1 {1}
        (by decide) (val := [true, false]) rfl st₀ a₀, ite_eq_right (by simp [st₀])],
    maliciousGMWCircuitFamilyHybridHandle_input_of_submitted 2 w w bitwiseAndOrFamily
      1 0 [false, true] (by simp),
    by
      rw [gmwCircuitFamilyAuthMachine_handle_inl_notMem_query w w bitwiseAndOrFamily 1 {1}
        (by decide), gmwDecodeOpenReplies_eq_gmwDecodedOpenOut C1 0 { a₀ with aborted := true }
        rfl (fun _ h => by cases h), gmwDecodedOpenOut_of_not_all fun h => by
          cases h (gmwZeroBarrier 2 2) (mem_gmwPartyOpenWires_iff.mpr (.inl rfl))]
      rfl,
    ⟨st', hst' 1 (by decide), hstep⟩,
    queriesSatisfy_maliciousGMWCircuitFamilyHybridHandle 2 w w bitwiseAndOrFamily 1 _ st₀,
    maliciousGMWCircuitFamilyHybrid_fAuthGMW_polyBounded 2 w w bitwiseAndOrFamily fun κ => by
      simp only [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, bitwiseAndOrFamily, p, w,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      omega⟩
  · simp only [a₁, hf]
    decide
  · simp only [a₁, hf]
    decide
  · simp only [a₁, hf]
    decide

private def auxHeadEnv (n : ℕ) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) :=
  fun _ z => pure (z.getD 0 false)

private theorem auxHeadEnv_isPPT (n : ℕ) [NeZero n] :
    (auxHeadEnv n).IsPPT (sfeFamilyPartyPort n) (gmwCircuitFamilyRealNetPort n) := by
  have hbit := ComputableInPolyTime.bitsGetDWithInput
    (encEnvParam_aux_polyTime .id') (.const 0) false
  exact (hbit.isOraclePPTOn (Operation := Unit ⊕ Unit)).of_eq fun _ => by
    simp only [auxHeadEnv, ProbOracleComp.lowerWith_pure]
    rfl

/-- Strict-PPT certificates, exact `n`-bit state encoding, zero growth, polynomial bounds, global
`Machine.IsReplyBounded`, `Computational.ReplyCap` on `∅, {0}, {1}, Finset.univ` (and `{0, 2}` at
`n = 3`), request-cost bound, closed `isPPT_exec` (with concrete `auxHeadEnv` at `{1}`),
zero-width boundary, and `n = 0` boundary (`IsEmpty` total `WordPort`). -/
private example :
    let w : ℕ → ℕ := fun κ => κ + 1
    let z0 : ℕ → ℕ := fun _ => 0
    let zeroC : (κ : ℕ) → Circuit Boolean.signature (2 * 0) (2 * 0) :=
      fun _ => Circuit.wiring Boolean.signature _root_.id
    let cert := maliciousGMWCircuitFamilyHybridCert 2 bitwiseAndOrFamily computable_succ_unary
      computable_bitwiseAndOrFamily_code
    let π2 := maliciousGMWCircuitFamilyProtocol 2 w w bitwiseAndOrFamily
    let π3 := maliciousGMWCircuitFamilyProtocol 3 w w (growingNotFamily 3)
    let M3 := gmwCircuitFamilyCap 3 w w (growingNotFamily 3) 2
    (∀ κ Cset st, ((cert.codec κ Cset).enc st).length = 2) ∧
    (∀ p bs, cert.growth p bs = 0) ∧
    PolynomiallyBounded (gmwCircuitFamilyCap 2 w w bitwiseAndOrFamily) ∧
    (∃ p : Polynomial ℕ, (maliciousGMWCircuitFamilyHybrid 2 w w bitwiseAndOrFamily).PolyBounded p) ∧
    π2.IsPPT (sfeFamilyPartyPort 2) (gmwAuthComposeNetPort 2) ∧
    Machine.IsReplyBounded π2 WordInterface.empty
      (WordInterface.protocol (sfeFamilyPartyPort 2) (gmwAuthComposeNetPort 2)) ∧
    (∀ Cset ∈ ([∅, {0}, {1}, Finset.univ] : List (Finset (Fin 2))),
      Computational.ReplyCap (fun κ s => corruptRouter s (π2 κ s))
        WordInterface.empty (sfeFamilyPartyPort 2) (gmwCircuitFamilyRealNetPort 2)
        Cset (auxHeadEnv 2)) ∧
    IsPPT encBool (fun κ z => exec π2 (dummyAdversary 2 _ _) {1} (auxHeadEnv 2) κ z) ∧
    (maliciousGMWCircuitFamilyProtocol 1 w w (growingNotFamily 1)).IsPPT
      (sfeFamilyPartyPort 1) (gmwAuthComposeNetPort 1) ∧
    π3.IsPPT (sfeFamilyPartyPort 3) (gmwAuthComposeNetPort 3) ∧
    Computational.ReplyCap (fun κ s => corruptRouter s (π3 κ s))
      WordInterface.empty (sfeFamilyPartyPort 3) (gmwCircuitFamilyRealNetPort 3)
      {0, 2} (auxHeadEnv 3) ∧
    (maliciousGMWCircuitFamilyProtocol 2 z0 z0 zeroC).IsPPT
      (sfeFamilyPartyPort 2) (gmwAuthComposeNetPort 2) ∧
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun pq => ((authGMWPartyPort 3).query pq).length + 1)
      ((maliciousGMWCircuitFamilyHybridHandle 3 w w (growingNotFamily 3) 2
        (.inl (1, .input [true, false, true]))).run fun _ => false)
      ((2 * M3 + 3) * (5 * M3 + 4 * 3 + 10)) ∧
    PolynomiallyBounded (gmwCircuitFamilyCap 0 w w (growingNotFamily 0)) ∧
    (∃ p : Polynomial ℕ,
      (maliciousGMWCircuitFamilyHybrid 0 w w (growingNotFamily 0)).PolyBounded p) ∧
    IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) := by
  intro w z0 zeroC cert π2 π3 M3
  have hC2 := computable_bitwiseAndOrFamily_code
  have hw2 := polynomiallyBounded_gmwCircuitFamily_wOut 2 hC2
  have hπ2 := maliciousGMWCircuitFamilyProtocol_isPPT 2 bitwiseAndOrFamily computable_succ_unary hC2
  have hπ2R := maliciousGMWCircuitFamilyProtocol_isReplyBounded 2 bitwiseAndOrFamily hw2
  have hC3 := computable_growingNotFamily_code 3
  exact ⟨length_maliciousGMWCircuitFamilyHybridCert_enc 2 _ computable_succ_unary hC2,
    growth_maliciousGMWCircuitFamilyHybridCert 2 _ computable_succ_unary hC2,
    polynomiallyBounded_gmwCircuitFamilyCap 2 computable_succ_unary hC2,
    exists_polyBounded_maliciousGMWCircuitFamilyHybrid 2 _ computable_succ_unary hC2,
    hπ2, hπ2R,
    fun Cset _ => maliciousGMWCircuitFamilyProtocol_replyCap 2 _ hw2 Cset (auxHeadEnv 2),
    isPPT_exec (WordPort.computable_partyIndex sfeFamilyInputPort) hπ2 hπ2R
      (Adversary.isPPT_dummyAdversary 2 (gmwCircuitFamilyRealNetPort 2))
      (Machine.isReplyBounded_id (WordInterface.net (gmwCircuitFamilyRealNetPort 2)))
      (auxHeadEnv_isPPT 2) {1},
    maliciousGMWCircuitFamilyProtocol_isPPT 1 _ computable_succ_unary
      (computable_growingNotFamily_code 1),
    maliciousGMWCircuitFamilyProtocol_isPPT 3 _ computable_succ_unary hC3,
    maliciousGMWCircuitFamilyProtocol_replyCap 3 _
      (polynomiallyBounded_gmwCircuitFamily_wOut 3 hC3) {0, 2} (auxHeadEnv 3),
    maliciousGMWCircuitFamilyProtocol_isPPT 2 zeroC (.const 0) (.const (zeroC 0).code),
    maliciousGMWCircuitFamilyHybrid_isCostBounded 3 w w (growingNotFamily 3) 2 _ _,
    polynomiallyBounded_gmwCircuitFamilyCap 0 computable_succ_unary
      (computable_growingNotFamily_code 0),
    exists_polyBounded_maliciousGMWCircuitFamilyHybrid 0 _ computable_succ_unary
      (computable_growingNotFamily_code 0),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩⟩

private def sfeOutputToBitString (w : ℕ) : SFEOutput (List Bool) → SFEOutput (BitString w)
  | .output v => .output (BitString.ofList w v)
  | .aborted => .aborted

private def probedHonestEnv (n : ℕ) (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) := fun κ z => do
  let _ ← queryParty target (.input [])
  let _ ← queryAdv (Sum.inl (target, .input []))
  let backR : GMWCircuitFamilyRealR n → GMWAuthRealR n (wOut κ) :=
    Sum.map (Option.map (sfeOutputToBitString (wOut κ))) _root_.id
  ProbOracleComp.simulate (fun q =>
    match q with
    | .inl (i, xi) =>
      Option.map (sfeOutputToBitString (wOut κ)) <$> queryParty i (sfeInputOfBitString xi)
    | .inr (.inl (i, xi)) => backR <$> queryAdv (Sum.inl (i, sfeInputOfBitString xi))
    | .inr (.inr cq) => backR <$> queryAdv (Sum.inr cq))
    (maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z)

private theorem eval_exec_probedHonestEnv {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (x : (κ : ℕ) → Fin n → BitString (wIn κ)) (target : Fin n) (κ : ℕ)
    (hpos : wIn κ ≠ 0) (z : List Bool) :
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) (dummyAdversary n _ _) ∅
      (probedHonestEnv n wIn wOut C x target) κ z).eval = PMF.pure true := by
  rw [eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed, exec_eq_exec_dummy,
    absorbAdversary_gmwToTypedAdv, absorbAdversary_dummy]
  have hin : ∀ xi : SFEInput (BitString (wIn κ)),
      sfeInputToBitString? (wIn κ) (sfeInputOfBitString xi) = some xi := fun xi => by
    cases xi <;> simp [sfeInputOfBitString, sfeInputToBitString?, BitString.ofList_ofFn]
  have hopt : ∀ o : Option (SFEOutput (BitString (wOut κ))),
      (o.map sfeOutputOfBitString).map (sfeOutputToBitString (wOut κ)) = o := fun o => by
    rcases o with _ | (_ | _) <;>
      simp [sfeOutputOfBitString, sfeOutputToBitString, BitString.ofList_ofFn]
  have hsum : ∀ r : GMWAuthRealR n (wOut κ),
      Sum.map (Option.map (sfeOutputToBitString (wOut κ))) _root_.id
        (Sum.map (Option.map sfeOutputOfBitString) _root_.id r) = r := fun r => by
    cases r <;> simp [hopt]
  have henv : gmwToTypedRealEnv (wIn κ) (wOut κ) (probedHonestEnv n wIn wOut C x target) κ z =
      maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z := by
    have hnil : sfeInputToBitString? (wIn κ) (.input []) = none := by
      simp [sfeInputToBitString?, hpos.symm]
    dsimp only [gmwToTypedRealEnv, probedHonestEnv]
    simp only [ProbOracleComp.simulate_bind, queryParty, queryAdv, ProbOracleComp.simulate_query,
      hnil, pure_bind, ProbOracleComp.simulate_simulate]
    refine Eq.trans (congrArg (ProbOracleComp.simulate · _) (funext fun q => ?_))
      (ProbOracleComp.simulate_query_self _)
    rcases q with ⟨i, xi⟩ | (⟨i, xi⟩ | cq)
    · simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hin, Functor.map_map, hopt]
    · simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, hin, Functor.map_map, hsum]
    · simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map, hsum]
  rw [exec_dummyAdversary, henv, ← exec_dummyAdversary]
  exact eval_exec_maliciousGMWAuthHonestEnv n (wIn κ) (wOut κ) (C κ) (x κ) target κ z

private def isInlNone {n : ℕ} : GMWCircuitFamilyRealR n → Bool
  | .inl none => true
  | _ => false

private def isInrInlUnit {n : ℕ} : GMWCircuitFamilyRealR n → Bool
  | .inr (.inl ()) => true
  | _ => false

private def abortCheckEnv {n : ℕ} (corrupt target : Fin n) (bad : List Bool)
    (expected : Option (SFEOutput (List Bool))) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWCircuitFamilyRealQ n) (GMWCircuitFamilyRealR n) := fun _ _ => do
  let rBad ← queryAdv (Sum.inl (corrupt, .input bad))
  let _ ← queryAdv (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
  let rOut ← queryParty target .query
  return (isInlNone rBad && decide (rOut = expected))

private theorem eval_exec_abortCheckEnv {n : ℕ} (wIn wOut : ℕ → ℕ)
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (Cset : Finset (Fin n)) (corrupt target : Fin n) (bad : List Bool) (κ : ℕ)
    (hbad : bad.length ≠ wIn κ) (z : List Bool) :
    let expected : Option (SFEOutput (List Bool)) :=
      if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none
    (exec (maliciousGMWCircuitFamilyProtocol n wIn wOut C) (dummyAdversary n _ _) Cset
      (abortCheckEnv corrupt target bad expected) κ z).eval = PMF.pure true := by
  intro expected
  rw [eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed, exec_eq_exec_dummy,
    absorbAdversary_gmwToTypedAdv, absorbAdversary_dummy, exec_dummyAdversary]
  let a₀ : AuthGMWState n :=
    { cap := gmwCapVal n (wIn κ) (wOut κ) (C κ), canAbort := decide Cset.Nonempty }
  let a₁ : AuthGMWState n := (a₀.onBackdoor .abort).2
  have ha₁ : a₁ = { a₀ with aborted := decide Cset.Nonempty } := by
    dsimp only [a₁, a₀, AuthGMWState.onBackdoor]
    cases decide Cset.Nonempty <;> simp
  have hab := gmwRealMachine_handle_inr_inr_inr_inr (C κ) κ Cset .abort (fun _ => false) a₀
  have hq : ((gmwRealMachine n (wIn κ) (wOut κ) (C κ) κ Cset).handle (.inl (target, .query))).run
        (gmwRealState (C κ) κ Cset (fun _ => false) a₁) =
      pure (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none,
        gmwRealState (C κ) κ Cset (fun _ => false) a₁) := by
    by_cases ht : target ∈ Cset
    · rw [ite_eq_left ht]
      exact gmwRealMachine_handle_inl_mem (C κ) κ Cset ht .query (fun _ => false) a₁
    · rw [ite_eq_right ht, gmwRealMachine_handle_inl_notMem_query (C κ) κ Cset ht _ a₁
        (by simp [ha₁, a₀]) (fun _ _ h => by simp [ha₁, a₀] at h),
        gmwDecodedOpenOut_of_not_all fun h => by
          have := h (gmwZeroBarrier n (wIn κ)) (mem_gmwPartyOpenWires_iff.mpr (.inl rfl))
          simp [ha₁, a₀] at this]
      simp [ha₁]
  dsimp only [a₁] at hq
  dsimp only [Machine.run, Machine.link, gmwToTypedRealEnv, abortCheckEnv, queryAdv, queryParty]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, sfeInputToBitString?, hbad, ↓reduceIte, pure_bind,
    show (corruptRouter Cset (maliciousGMWAuthProtocol n (wIn κ) (wOut κ) (C κ) κ Cset)).init =
      pure (gmwRealState (C κ) κ Cset (fun _ => false) a₀) from
      gmwRealMachine_init (C κ) κ Cset,
    ProbOracleComp.sample_pure, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
    Machine.runFrom_pure, hab, map_pure, Prod.map_apply, id_eq, hq]
  have hdec : (isInlNone (Sum.inl none : GMWCircuitFamilyRealR n) &&
      decide (Option.map (@sfeOutputOfBitString (wOut κ))
        (if target ∈ Cset then none else if Cset.Nonempty then some .aborted else none) =
      expected)) = true := by
    dsimp only [expected, isInlNone]
    by_cases ht : target ∈ Cset <;> by_cases hne : Cset.Nonempty <;>
      simp [ht, hne, sfeOutputOfBitString]
  change (Machine.closeProgram (pure _)).eval = PMF.pure true
  rw [hdec]
  simp

private def probeThenAbortAdv :
    ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (GMWAuthComposeNetQ 2) (GMWAuthComposeNetR 2) Unit Bool := fun _ _ =>
  { State := Bool
    init := pure false
    handle := fun () _ => do
      let r ← queryNet (Sum.inl (0, .input []))
      let _ ← queryNet (Sum.inr (Sum.inr (Sum.inr AuthGMWBackQ.abort)))
      return (isInlNone r, true) }

/-- End-to-end `PMF.pure true` execution checks at every `κ`: honest-run completeness after
wrong-length probes (`bitwiseAndOrFamily` and `growingNotFamily 3`), abort separation across
`{0}`, `{1}`, `∅`, and `Finset.univ`, a non-dummy stateful adversary (`probeThenAbortAdv`) through
`gmwToTypedAdv` and `sfePartyToTypedEnv`, and the `n = 0` Hop 1 + Hop 2 boundary. -/
private example (κ : ℕ) (z : List Bool) :
    let Zadv : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Unit Bool :=
      fun _ _ => do
        let ok ← queryAdv ()
        let out ← queryParty 1 .query
        return (ok && decide (out = some .aborted))
    let Z0 : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (GMWCircuitFamilyRealQ 0) (GMWCircuitFamilyRealR 0) := fun _ _ => do
      let r ← queryAdv (Sum.inr (Sum.inl ()))
      return isInrInlUnit r
    (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) bitwiseAndOrFamily)
      (dummyAdversary 2 _ _) ∅
      (probedHonestEnv 2 (· + 1) (· + 1) bitwiseAndOrFamily
        (fun _ i j => decide (i.val = j.val)) 1) κ z).eval = PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 3 (· + 1) (· + 1) (growingNotFamily 3))
      (dummyAdversary 3 _ _) ∅
      (probedHonestEnv 3 (· + 1) (· + 1) (growingNotFamily 3)
        (fun _ i _ => decide (i.val ≠ 0)) 2) κ z).eval = PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) bitwiseAndOrFamily)
      (dummyAdversary 2 _ _) {0} (abortCheckEnv 0 1 [] (some .aborted)) κ z).eval =
      PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 3 (· + 1) (· + 1) (growingNotFamily 3))
      (dummyAdversary 3 _ _) {1} (abortCheckEnv 1 2 [] (some .aborted)) κ z).eval =
      PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) bitwiseAndOrFamily)
      (dummyAdversary 2 _ _) ∅ (abortCheckEnv 0 1 [] none) κ z).eval = PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) bitwiseAndOrFamily)
      (dummyAdversary 2 _ _) Finset.univ (abortCheckEnv 0 1 [] none) κ z).eval = PMF.pure true ∧
    (exec (maliciousGMWAuthProtocol 2 (κ + 1) (κ + 1) (bitwiseAndOrFamily κ))
      (gmwToTypedAdv 2 (κ + 1) (κ + 1) probeThenAbortAdv) {0}
      (sfePartyToTypedEnv (κ + 1) (κ + 1) Zadv) κ z).eval = PMF.pure true ∧
    (exec (maliciousGMWCircuitFamilyProtocol 0 (· + 1) (· + 1) (growingNotFamily 0))
      (dummyAdversary 0 _ _) ∅ Z0 κ z).eval = PMF.pure true := by
  intro Zadv Z0
  have hbad : ([] : List Bool).length ≠ κ + 1 := by simp
  have hab0 : (exec (maliciousGMWCircuitFamilyProtocol 2 (· + 1) (· + 1) bitwiseAndOrFamily)
      (dummyAdversary 2 _ _) {0} (abortCheckEnv 0 1 [] (some .aborted)) κ z).eval =
      PMF.pure true := by
    simpa using eval_exec_abortCheckEnv (· + 1) (· + 1) bitwiseAndOrFamily {0} 0 1 [] κ hbad z
  refine ⟨eval_exec_probedHonestEnv _ _ _ _ 1 κ (Nat.succ_ne_zero κ) z,
    eval_exec_probedHonestEnv _ _ _ _ 2 κ (Nat.succ_ne_zero κ) z,
    hab0,
    (by
      simpa using eval_exec_abortCheckEnv (· + 1) (· + 1) (growingNotFamily 3)
        {1} 1 2 [] κ hbad z),
    (by simpa using eval_exec_abortCheckEnv (· + 1) (· + 1) bitwiseAndOrFamily ∅ 0 1 [] κ hbad z),
    (by
      simpa using eval_exec_abortCheckEnv (· + 1) (· + 1) bitwiseAndOrFamily
        Finset.univ 0 1 [] κ hbad z),
    ?_, ?_⟩
  · rw [← eval_exec_maliciousGMWCircuitFamilyProtocol_eq_typed 2 (· + 1) (· + 1) bitwiseAndOrFamily,
      exec_eq_exec_dummy]
    have habs : absorbAdversary {0} probeThenAbortAdv Zadv =
        abortCheckEnv 0 1 [] (some .aborted) := by
      funext _ _
      simp only [absorbAdversary, probeThenAbortAdv, Zadv, abortCheckEnv, liftAdversary,
        Machine.link, Machine.liftRight, queryAdv, queryParty, queryNet, StateT.run, StateT.lift,
        ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
        Machine.runFrom_pure, Machine.liftRightProgram_eq_simulate, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, bind_assoc, map_bind, map_pure]
    rw [habs]
    exact hab0
  · rw [eval_exec_maliciousGMWCircuitFamilyProtocol_eq_fAuthGMW,
      eval_exec_maliciousGMWCircuitFamily_fAuthGMW_eq_typed, exec_eq_exec_dummy,
      absorbAdversary_gmwToTypedAdv, absorbAdversary_dummy, exec_dummyAdversary]
    let a₀ : AuthGMWState 0 :=
      { cap := gmwCapVal 0 (κ + 1) (κ + 1) (growingNotFamily 0 κ),
        canAbort := decide (∅ : Finset (Fin 0)).Nonempty }
    dsimp only [Machine.run, Machine.link, gmwToTypedRealEnv, Z0, queryAdv]
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure,
      show (corruptRouter ∅ (maliciousGMWAuthProtocol 0 (κ + 1) (κ + 1)
          (growingNotFamily 0 κ) κ ∅)).init =
        pure (gmwRealState (growingNotFamily 0 κ) κ ∅ (fun _ => false) a₀) from
        gmwRealMachine_init (growingNotFamily 0 κ) κ ∅,
      ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_map,
      Machine.runFrom_query, Machine.runFrom_pure,
      gmwRealMachine_handle_inr_inr_inl (growingNotFamily 0 κ) κ ∅ (fun _ => false) a₀,
      map_pure, Prod.map_apply, id_eq]
    change (Machine.closeProgram (pure (isInrInlUnit _))).eval = PMF.pure true
    simp [isInrInlUnit]

end CircuitFamilyHybridTests

end CslibFrontierTests.Crypto.FSFECircuitFamilyTests

/-!
## External `module`-mode tests for `fMulOTWord` and `fHComAndWord` linear certificates
-/
namespace CslibFrontierTests.Crypto.HComMulWordOTTests

open Cslib Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- External `module`-mode strict-PPT and linear-certificate instantiation tests for
`fHComAndWord_exists_linear_cert`, `fHComAndWord_isPPT`, `fMulOTWord_exists_linear_cert`, and
`fMulOTWord_isPPT`. -/
private example :
    (fHComAndWord (fun _ => 0)).IsPPT hcomAndPartyPort hcomAndBackPort ∧
      (fMulOTWord (fun _ => 0)).IsPPT mulOTPartyPort mulOTBackPort ∧
      (fMulOTWord mulOTLen).IsPPT mulOTPartyPort mulOTBackPort ∧
      (∃ cert : PPTCertificate
          (fun κ C => corruptRouter C ((fHComAndWord (fun κ => κ + 2)).toProtocol κ C))
          WordInterface.empty
          (WordInterface.protocol hcomAndPartyPort
            (WordPort.sum hcomAndPartyPort hcomAndBackPort)),
        ∀ (p : PPTParam 2) q s y,
          y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            (((corruptRouter p.corrupted
              ((fHComAndWord (fun κ => κ + 2)).toProtocol p.secParam p.corrupted)).handle q).run
              s)) →
          ((WordInterface.protocol hcomAndPartyPort
              (WordPort.sum hcomAndPartyPort hcomAndBackPort)).reply q y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              32 * ((WordInterface.protocol hcomAndPartyPort
                (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192 ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              32 * ((WordInterface.protocol hcomAndPartyPort
                (WordPort.sum hcomAndPartyPort hcomAndBackPort)).request q).length + 192) ∧
      (∃ cert : PPTCertificate
          (fun κ C => corruptRouter C ((fMulOTWord mulOTLen).toProtocol κ C))
          WordInterface.empty
          (WordInterface.protocol mulOTPartyPort (WordPort.sum mulOTPartyPort mulOTBackPort)),
        ∀ (p : PPTParam 2) q s y,
          y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
            (((corruptRouter p.corrupted
              ((fMulOTWord mulOTLen).toProtocol p.secParam p.corrupted)).handle q).run s)) →
          ((WordInterface.protocol mulOTPartyPort
              (WordPort.sum mulOTPartyPort mulOTBackPort)).reply q y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              16 * ((WordInterface.protocol mulOTPartyPort
                (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64 ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              16 * ((WordInterface.protocol mulOTPartyPort
                (WordPort.sum mulOTPartyPort mulOTBackPort)).request q).length + 64) := by
  have hlin : ComputableInPolyTime (fun κ => κ + 2) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 2))
  have hmul : ComputableInPolyTime mulOTLen encUnary encUnary :=
    (ComputableInPolyTime.unary_mul' (.const 2)
      (ComputableInPolyTime.unary_add' .id' (.const 1))).unary_add' (.const 1)
  exact ⟨fHComAndWord_isPPT (.const 0), fMulOTWord_isPPT (.const 0), fMulOTWord_isPPT hmul,
    fHComAndWord_exists_linear_cert hlin, fMulOTWord_exists_linear_cert hmul⟩

/-- Concrete behavioral external `module`-mode witness for `eval_exec_fMulOTWord_eq`: both
`(fMulOTWord (fun _ => 2)).toProtocol` and `(fotFixedLen (fun _ => 2)).multiSession MulOTSID`
deliver `[false, true]` when party `0` sends `([true, false], [false, true])`, party `1` chooses
`true`, and the backdoor delivers the session. -/
private example :
    let sid : MulOTSID := ⟨⟨0, 0, 1, 1⟩, 0, 0⟩
    let ZOT : Environment 2 (SubSessionInput MulOTSID (OTInput (List Bool))) (OTOutput (List Bool))
        (RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
          (SubSessionBackdoor MulOTSID OTBackdoor))
        (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), ⟨sid, .send ⟨[true, false], [false, true]⟩⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((1 : Fin 2), ⟨sid, .choose true⟩))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr (.inr ⟨sid, .deliver⟩))
      let r ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), ⟨sid, .query⟩))
      pure (r == some (.delivered [false, true]))
    (exec (fMulOTWord (fun _ => 2)).toProtocol (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval =
        PMF.pure true ∧
      (exec ((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol
        (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval = PMF.pure true := by
  intro sid ZOT
  have hs :
      (exec ((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol
          (dummyAdversary 2 _ _) ∅ ZOT 0 []).eval = PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let M := corruptRouter ∅ (((fotFixedLen (fun _ => 2)).multiSession MulOTSID).toProtocol 0 ∅)
    let ot1 : FixedLenOTState :=
      { msgLen := 2, ot := { senderMsgs := some { m₀ := [true, false], m₁ := [false, true] } } }
    let ot2 : FixedLenOTState := { ot1 with ot := { ot1.ot with receiverChoice := some true } }
    let ot3 : FixedLenOTState := { ot2 with ot := { ot2.ot with delivered := true } }
    let sess0 : MulOTSID → Option FixedLenOTState := fun _ => none
    let sess1 := Function.update sess0 sid (some ot1)
    let sess2 := Function.update sess1 sid (some ot2)
    let sess3 := Function.update sess2 sid (some ot3)
    let mkOT : (MulOTSID → Option FixedLenOTState) → M.State := fun sess =>
      show MultiSessionState 2 MulOTSID FixedLenOTState from
        { secParam := 0, corrupted := ∅, sessions := sess }
    change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZOT 0 []) s)).map
      Prod.fst) = PMF.pure true
    have hinit : M.init.eval = PMF.pure (mkOT sess0) := by
      simp only [M, mkOT, sess0, corruptRouter, IdealFunctionality.toProtocol,
        IdealFunctionality.multiSession, fotFixedLen, ProbComp.eval_pure]
    have hq0 : Machine.closeEval ((M.handle (.inl ((0 : Fin 2),
        ⟨sid, .send ⟨[true, false], [false, true]⟩⟩))).run (mkOT sess0)) =
          PMF.pure (none, mkOT sess1) := by
      simp only [M, mkOT, sess0, sess1, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Option.isNone_none]
      rfl
    have hq1 : Machine.closeEval ((M.handle (.inl ((1 : Fin 2), ⟨sid, .choose true⟩))).run
        (mkOT sess1)) = PMF.pure (none, mkOT sess2) := by
      simp only [M, mkOT, sess1, sess2, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Function.update_self, one_ne_zero]
      rfl
    have hq2 : Machine.closeEval ((M.handle (.inr (.inr ⟨sid, .deliver⟩))).run (mkOT sess2)) =
        PMF.pure (.inr .ack, mkOT sess3) := by
      simp only [M, mkOT, sess2, sess3, corruptRouter, routeNet_inr, IdealFunctionality.toProtocol,
        IdealFunctionality.multiSession, fotFixedLen, fotFixedLenBackdoor, lazySessionStep,
        StateT.run, pure_bind]
      rfl
    have hq3 : Machine.closeEval ((M.handle (.inl ((1 : Fin 2), ⟨sid, .query⟩))).run
        (mkOT sess3)) = PMF.pure (some (.delivered [false, true]), mkOT sess3) := by
      simp only [M, mkOT, sess3, ot3, ot2, ot1, corruptRouter, Finset.notMem_empty, ↓reduceIte,
        IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fotFixedLen,
        fotFixedLenInput, lazySessionStep, StateT.run, pure_bind, ProbOracleComp.sample_pure,
        Machine.closeEval_pure, Function.update_self, Function.update_idem, one_ne_zero,
        OTState.receiverOutput, OTMessages.select, Bool.false_eq_true]
    rw [hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZOT]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq2, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq3, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [beq_self_eq_true]
  exact ⟨(eval_exec_fMulOTWord_eq (fun _ => 2) (dummyAdversary 2 _ _) ∅ ZOT 0 []).trans hs, hs⟩

end CslibFrontierTests.Crypto.HComMulWordOTTests

/-! ### Concrete boundary and module-usability witnesses for `HComMulSimWord` -/

section HComMulSimWordTests

open Cslib
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Crypto.Protocols.UC.HComMulSimWord.Internal

-- External `module`-mode codec round-trips for `mulOTBackPort`, `chalTripleDecoder`, and
-- `hcomMulSimWordStateDecoder` plus `lookupMulReq` bounds and head-shadowing filtering.
private example :
    let sp : MulSpec := ⟨1, 2, 3, 4⟩
    let sid : MulOTSID := ⟨sp, 5, 2⟩
    let bOT : SubSessionBackdoor MulOTSID OTBackdoor := ⟨sid, .deliver⟩
    let st : HComMulSimWordState :=
      { p0 :=
          { req := [(5, sp)], rBit := [(5, false)], otStarted := [(5, 2)],
            chal1Done := [(5, 2)], chal2 := [((5, 2), [true, false])],
            sessOk := [((5, 2), true)], beaverD := [(5, true)], beaverU := [(5, false)],
            outShare := [(5, false)], aborted := [6] },
        p1 :=
          { req := [(5, sp)], choice := [((5, 2), true)], recvV := [((5, 2), [true, false])],
            ready0 := [(5, 2)], chal1 := [((5, 2), [false, true])],
            check1Ok := [((5, 2), true)], check2Ok := [((5, 2), true)],
            beaverE := [(5, false)], beaverV := [(5, false)], outShare := [(5, false)],
            aborted := [6] },
        ot :=
          { msgs := [(sid, ⟨[true, false], [false, true]⟩)],
            choice := [(sid, true)], deliv := [sid], abort := [] },
        chal1Data := [((5, 2), ⟨[true], [false], [true]⟩)],
        chal2Data := [((5, 2), ⟨[false], [true], [false]⟩)],
        hcom := HComAndWordState.init 10 }
    let reqs : List (ℕ × MulSpec) :=
      [(0, ⟨1, 2, 3, 4⟩), (1, ⟨0, 1, 0, 2⟩), (2, ⟨5, 1, 2, 3⟩),
        (3, ⟨5, 1, 2, 3⟩), (3, ⟨1, 2, 3, 4⟩)]
    chalTripleDecoder.decode (encChalTriple ⟨[true], [false], [true]⟩) =
        ⟨[true], [false], [true]⟩ ∧
      mulOTBackPort.queryDecoder.decode (mulOTBackPort.query bOT) = bOT ∧
      hcomMulSimWordStateDecoder.decode (encHComMulSimWordState st) = st ∧
      lookupMulReq 5 reqs 0 = some ⟨1, 2, 3, 4⟩ ∧
      lookupMulReq 5 reqs 1 = none ∧
      lookupMulReq 5 reqs 2 = none ∧
      lookupMulReq 5 reqs 3 = none :=
  ⟨chalTripleDecoder.decode_enc _, mulOTBackPort.queryDecoder.decode_enc _,
    hcomMulSimWordStateDecoder.decode_enc _, rfl, rfl, rfl, rfl⟩

-- `andSlotIsIdle` and `andSlotIsVerified` distinguish `.idle`, `.pending`, `.verified`, and
-- `.aborted` slots even when bank `0` has `aborted = true`.
private example :
    let h0 := HComAndWordState.init 4
    let h1 : HComAndWordState :=
      { hcom :=
          { bank0 := { h0.hcom.bank0 with aborted := true },
            bank1 := h0.hcom.bank1 },
        andSlots0 := [(1, .pending 0 0), (2, .verified 0 0), (3, .aborted)],
        andSlots1 := [] }
    andSlotIsIdle h1 0 0 = true ∧
      andSlotIsIdle h1 0 1 = false ∧
      andSlotIsIdle h1 0 2 = false ∧
      andSlotIsIdle h1 0 3 = false ∧
      andSlotIsVerified h1 0 0 = false ∧
      andSlotIsVerified h1 0 1 = false ∧
      andSlotIsVerified h1 0 2 = true ∧
      andSlotIsVerified h1 0 3 = false := by
  intro h0 h1
  simp [andSlotIsIdle_eq, andSlotIsVerified_eq, HComAndWordState.toHComAndState_andSlots, h1,
    List.lookup]

-- `growth_simHandleWord` at `cap = fun _ => 3`, `κ = 0`, `C = ∅`: the `hR` premise holds for some
-- `R` at every `replyBound`, and an honest `startOT0` activation that really extends the state
-- (one started session and one OT message record) stays within the explicit
-- reply-bound-independent budget `64 * |q| + 49152`.
private example (b : ℕ) :
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let s : HComMulSimWordState :=
      { HComMulSimWordState.init 3 0 with p0 := { req := [(0, sp)], rBit := [(0, false)] } }
    let q : RoutedNetQ 2 HComMulInput HComMulCompNetQ := .inr (.outer (.startOT0 0 0))
    let s' := simStartOT0Pure 3 0 ∅ 0 0 s
    netGrowth 3 0 = 49152 ∧
      s'.p0.otStarted = [(0, 0)] ∧ s'.ot.msgs.length = 1 ∧
      (∃ R, ∀ u : List Bool, u.length ≤ b →
        (hcomMulIdealNetPort.reply (hcomMulIdealNetPort.replyDecoder.decode u)).length ≤ R) ∧
      slen s' ≤ slen s + 64 * (hcomMulRealNetPort.query q).length + 49152 := by
  intro sp s q s'
  obtain ⟨cR, dR, hR⟩ := hcomMulIdealNetPort.exists_decodeReply_length_bound
  have hG : netGrowth 3 0 = 49152 := by decide
  refine ⟨hG, by decide, by decide, ⟨_, hR b⟩, hG ▸ (growth_simHandleWord (fun _ => 3)
    ⟨0, b, ∅⟩ q s (hR b) (y := (.inr (.inl .ack), s')) ?_).2⟩
  simp [q, s', simHandleWord, simNetWord]

-- `isCostBounded_simHandleWord` at `cap = fun _ => 3`, `κ = 0`: the explicit budget covers an
-- honest `initR` activation, whose `queryMul` request has positive cost (budget `0` fails), while
-- the same activation issues no request when party `0` is corrupted.
private example (s : HComMulSimWordState) (hr : s.p0.rBit = []) (ha : s.p0.aborted = []) :
    let q : RoutedNetQ 2 HComMulInput HComMulCompNetQ := .inr (.outer (.initR 0))
    let cost := (WordInterface.net hcomMulIdealNetPort).requestCost
    64 * (slotBits 3 0 + 1) = 384 ∧
      (simHandleWord (fun _ => 3) 0 ∅ q s).IsCostBounded cost
        ((hcomMulRealNetPort.query q).length + 384) ∧
      ¬ (simHandleWord (fun _ => 3) 0 ∅ q s).IsCostBounded cost 0 ∧
      (simHandleWord (fun _ => 3) 0 {0} q s).IsCostBounded cost 0 := by
  intro q cost
  have hB : 64 * (slotBits 3 0 + 1) = 384 := by decide
  refine ⟨hB, hB ▸ isCostBounded_simHandleWord (fun _ => 3) 0 ∅ q s, fun h => ?_, ?_⟩
  · replace h := (OracleComp.isCostBounded_map_iff _ _ _).mp h
    rw [show simNetWord 3 0 ∅ (.initR 0) s = _ from ite_eq_left (by simp [hr, ha])] at h
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h).1 (Nat.not_succ_le_zero _)
  · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
    simpa [simNetWord, simInitRWord] using OracleComp.IsCostBounded.pure (cost := cost) _ 0

-- Concrete `MulOTWordState` send/choose/deliver/abort transitions reject off-width sender messages
-- (`mulOTLen 0 = 3`), accept exact-width messages, update `statusOf` flags, and prevent
-- post-delivery `abort`.
private example :
    let sp : MulSpec := ⟨0, 0, 1, 1⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let badMsgs : OTMessages (List Bool) := ⟨[true, false], [true]⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false, true], [true, false, false]⟩
    let ot0 : MulOTWordState := {}
    let otRej := (ot0.stepIn (mulOTLen 0) true 0 ⟨sid, .send badMsgs⟩).2
    let ot1 := (otRej.stepIn (mulOTLen 0) true 0 ⟨sid, .send msgs⟩).2
    let ot2 := (ot1.stepIn (mulOTLen 0) true 1 ⟨sid, .choose true⟩).2
    let ot3 := (ot2.stepBack ⟨sid, .deliver⟩).2
    let ot4 := (ot3.stepBack ⟨sid, .abort⟩).2
    (otRej.statusOf sid).senderReady = false ∧
      (ot1.statusOf sid).senderReady = true ∧
      (ot1.statusOf sid).receiverReady = false ∧
      (ot2.statusOf sid).receiverReady = true ∧
      (ot3.statusOf sid).delivered = true ∧
      (ot3.statusOf sid).aborted = false ∧
      ot3.recvOut (mulOTLen 0) sid = some (.delivered [true, false, false]) ∧
      (ot4.statusOf sid).aborted = false := by
  intro sp sid badMsgs msgs ot0 otRej ot1 ot2 ot3 ot4
  have hsel : (fitOTMessages 3 msgs).select true = [true, false, false] := by
    rw [fitOTMessages_select, BitString.ofFn_ofList_eq_take]
    rfl
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, by decide⟩
  simp [ot0, otRej, ot1, ot2, ot3, badMsgs, msgs, MulOTWordState.recvOut, MulOTWordState.stepIn,
    MulOTWordState.stepBack, mulOTLen, mulCheckReps, hsel, BitString.listRow]

-- `extractShare0` and `extractShare1` compute the expected Beaver shares from non-empty
-- multi-repetition (`κ = 1`, `mulCheckReps 1 = 2`) bank-`0` and bank-`1` bits.
private example :
    let h0 := (((HComAndWordState.init 10).setBankBit 0 (slotR 2 1 0) true).setBankBit 0
      (slotMaskU 2 1 0 0 0) true).setBankBit 0 (slotMaskU 2 1 0 1 0) false
    let h1 := ((((HComAndWordState.init 10).setBankBit 1 (slotChoiceC 2 1 0 0) true).setBankBit
      1 (slotChoiceC 2 1 0 1) false).setBankBit 1 (slotRecvV 2 1 0 0 0) true).setBankBit 1
      (slotRecvV 2 1 0 1 0) false
    extractShare0 2 1 0 false true h0 = false ∧
      extractShare0 2 1 0 true true h0 = true ∧
      extractShare1 2 1 0 false h1 = true ∧
      extractShare1 2 1 0 true h1 = false := by
  decide

-- Closed `IdealWF` run witness with `C = {0}` (`0 ∈ C`): `reqMul` on `mId = 0` with aliased
-- `idU = idA = 0` is rejected, `reqMul` on `mId = 1` with valid `⟨0, 1, 2, 0⟩` is recorded, the
-- concrete post-run outcome lies in `runWith ... support`, and `IdealWF 3 sF'` holds via
-- `idealWF_runWith`.
private example :
    let s0 : (fHComMul (fun _ => 3)).State := HComMulState.init 3 {0}
    let spBad : MulSpec := ⟨0, 1, 0, 2⟩
    let spGood : MulSpec := ⟨0, 1, 2, 0⟩
    let prog : ProbOracleComp HComMulIdealNetSpec (HComMulBackR × HComMulBackR) := do
      let _ ← qIdealParty 0 (.reqMul 0 spBad)
      let _ ← qIdealParty 0 (.reqMul 1 spGood)
      let r0 ← qIdealBack (.queryMul 0)
      let r1 ← qIdealBack (.queryMul 1)
      pure (r0, r1)
    let sF' : (fHComMul (fun _ => 3)).State := (HComMulState.stepInput 0 (.reqMul 1 spGood) s0).2
    let r0 : HComMulBackR :=
      .mulStatus (HComMulState.mulSlots sF' 0).req false (fun _ => false) (fun _ => false)
    let r1 : HComMulBackR :=
      .mulStatus (HComMulState.mulSlots sF' 1).req false (fun _ => false) (fun _ => false)
    ((r0, r1), sF') ∈
        (ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0).support ∧
      IdealWF 3 sF' ∧
      extractMulReq r0 0 = none ∧
      (HComMulState.mulSlots sF' 0).req 0 = none ∧
      extractMulReq r1 0 = some spGood ∧
      (HComMulState.mulSlots sF' 1).req 0 = some spGood := by
  intro s0 spBad spGood prog sF' r0 r1
  have h0mem : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hBad : HComMulState.stepInput 0 (.reqMul 0 spBad) s0 = (none, s0) := by
    change HComMulState.stepInput 0 (.reqMul 0 spBad) (HComMulState.init 3 {0}) =
      (none, HComMulState.init 3 {0})
    simp [spBad, HComMulState.stepInput, HComMulState.cap, HComMulState.init, HComAndState.init,
      HCom2State.init, MulSpec.inBounds]
  have hStepParty (x : HComMulInput) (s : (fHComMul (fun _ => 3)).State)
      {o : Option HComMulOutput} {s' : (fHComMul (fun _ => 3)).State}
      (h : HComMulState.stepInput 0 x s = (o, s')) :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) (qIdealParty 0 x) s =
        PMF.pure (o, s') := by
    dsimp only [qIdealParty, queryNet]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inl]
    dsimp only [fHComMul] at s s' h ⊢
    simp [h0mem, StateT.run, PMF.pure_bind, ProbOracleComp.runWith_pure, h]
  have hStepBack (m : ℕ) (hm : m < 3) (s : (fHComMul (fun _ => 3)).State)
      (hcap : HComMulState.cap s = 3) :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0})
          (qIdealBack (.queryMul m)) s =
        PMF.pure (.mulStatus (HComMulState.mulSlots s m).req
          (HComMulState.mulSlots s m).shares.isSome (HComMulState.mulSlots s m).delivered
          (HComMulState.mulSlots s m).aborted, s) := by
    have hm' : m < HComMulState.cap s := hcap ▸ hm
    dsimp only [qIdealBack, queryNet]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr]
    dsimp only [fHComMul] at s ⊢
    simp [HComMulState.stepBackdoor, hm', StateT.run, PMF.pure_bind, ProbOracleComp.runWith_pure]
  have hRun :
      ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0 =
        PMF.pure ((r0, r1), sF') := by
    have hGood : HComMulState.stepInput 0 (.reqMul 1 spGood) s0 = (none, sF') := by
      refine Prod.ext ?_ rfl
      dsimp only [HComMulState.stepInput]
      split_ifs <;> rfl
    have hcapF : HComMulState.cap sF' = 3 :=
      (idealWF_stepInput (idealWF_init 3 {0}) 0 (.reqMul 1 spGood)).1
    dsimp only [prog]
    rw [ProbOracleComp.runWith_bind, hStepParty (.reqMul 0 spBad) s0 hBad, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepParty (.reqMul 1 spGood) s0 hGood, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepBack 0 (by decide) sF' hcapF, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_bind, hStepBack 1 (by decide) sF' hcapF, PMF.pure_bind]
    dsimp only
    rw [ProbOracleComp.runWith_pure]
    simp [r0, r1, sF', s0, spGood, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  have hmem : ((r0, r1), sF') ∈
      (ProbOracleComp.runWith (idealNetOracle (fHComMul (fun _ => 3)) {0}) prog s0).support := by
    rw [hRun, PMF.mem_support_pure_iff]
  have hwf : IdealWF 3 sF' := idealWF_runWith (fun _ => 3) {0} prog (idealWF_init 3 {0}) hmem
  refine ⟨hmem, hwf, rfl, ?_, rfl, ?_⟩ <;>
    simp [sF', s0, spGood, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]

-- Simulator entry-point `abortParty` guard through `(hComMulSimWord cap κ C).handle`: leaves
-- both simulator and ideal state unchanged when `(sF.mulSlots mId).req p = none`, and marks
-- both aborted when `(sF.mulSlots mId).req p = some sp` with `!delivered p`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sim := hComMulSimWord cap 0 C
    let s0 : sim.State := HComMulSimWordState.init 3 0
    let sF0 : HComMulState := HComMulState.init 3 C
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let sF1 : HComMulState := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
    let s1' : HComMulSimWordState := { s0 with p1 := { s0.p1 with aborted := [0] } }
    let sF1' := sF1.abortMulSlot 0 1
    ProbOracleComp.runWith (idealNetOracle (fHComMul cap) C)
        ((sim.handle (.inr (.outer (.abortParty 0 1)))).run s0) sF0 =
      PMF.pure ((.inr (.inl .ack), s0), sF0) ∧
    ProbOracleComp.runWith (idealNetOracle (fHComMul cap) C)
        ((sim.handle (.inr (.outer (.abortParty 0 1)))).run s0) sF1 =
      PMF.pure ((.inr (.inl .ack), s1'), sF1') ∧
    (s1'.toSimState 3 0).hyb.p1.aborted 0 = true ∧
    (sF1'.mulSlots 0).aborted 1 = true := by
  intro cap C sim s0 sF0 sp sF1 s1' sF1'
  have h1nmem : (1 : Fin 2) ∉ C := by decide
  have hreq0 : (sF0.mulSlots 0).req 1 = none := by
    simp [sF0, HComMulState.init]
  have hreq1 : (sF1.mulSlots 0).req 1 = some sp := by
    simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  have hndel1 : (sF1.mulSlots 0).delivered 1 = false := by
    simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
  refine ⟨handle_abortParty_absent cap 0 C 0 1 s0 hreq0, ?_⟩
  simpa [s1', sF1', cap, sim, s0, HComMulSimWordState.init] using
    handle_abortParty_recorded cap 0 C 0 1 s0 h1nmem (by decide) (by decide) rfl hreq1 hndel1

-- External `module`-mode instantiations of `eval_exec_hComMulSimWord_eq` (including `cap = 0`
-- boundary and `cap κ = κ + 4` across all four static corruption sets).
private example (cap : ℕ → ℕ)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    (∀ C : Finset (Fin 2),
      (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z κ z).eval) ∧
    (exec (fHComMul fun _ => 0).toProtocol (hComMulSimWord fun _ => 0)
      Finset.univ Z 0 []).eval =
      (exec (fHComMul fun _ => 0).toProtocol (hComMulSim fun _ => 0)
        Finset.univ Z 0 []).eval ∧
    (exec (fHComMul fun n => n + 4).toProtocol (hComMulSimWord fun n => n + 4)
      ∅ Z 2 [true]).eval =
      (exec (fHComMul fun n => n + 4).toProtocol (hComMulSim fun n => n + 4)
        ∅ Z 2 [true]).eval :=
  ⟨fun C => eval_exec_hComMulSimWord_eq cap C Z κ z,
    eval_exec_hComMulSimWord_eq (fun _ => 0) Finset.univ Z 0 [],
    eval_exec_hComMulSimWord_eq (fun n => n + 4) ∅ Z 2 [true]⟩

-- Closed multi-step execution witness for OT simulation (`cap = fun _ => 3`, `C = {0}`, `κ = 0`):
-- exercises honest `reqMul`, outer `startOT1`, and subroutine-`1` OT `send`/`deliver`/`query`
-- through both `hComMulSimWord` and `hComMulSim` via `eval_exec_hComMulSimWord_eq`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let msgs : OTMessages (List Bool) := ⟨[true, false, true], [false, true, false]⟩
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let r1 ← queryParty (1 : Fin 2) (.reqMul 0 sp)
      let rStart ← queryAdv (.inr (HetMultiNetQ.outer (.startOT1 0 0)))
      let rSend ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inl (0, ⟨sid, .send msgs⟩))))
      let rDel ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inr ⟨sid, .deliver⟩)))
      let rQry ← queryAdv (.inr (HetMultiNetQ.sub 1 (.inr ⟨sid, .query⟩)))
      pure (r1.isNone &&
        (match rStart with | .inr (.inl .ack) => true | _ => false) &&
        (match rSend with | .inr (.inr ⟨1, .inl none⟩) => true | _ => false) &&
        (match rDel with | .inr (.inr ⟨1, .inr .ack⟩) => true | _ => false) &&
        (match rQry with
          | .inr (.inr ⟨1, .inr (.status ⟨true, true, true, false⟩)⟩) => true
          | _ => false))
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval = PMF.pure true ∧
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z 0 []).eval = PMF.pure true := by
  intro cap C sp sid msgs Z
  let M := execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) 0 C
  let mkSt (sS : HComMulSimWordState) (sF : HComMulState) : M.State := (sS, sF)
  let s0 := HComMulSimWordState.init 3 0
  let sF0 := HComMulState.init 3 C
  let sF1 := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
  let p1' := { s0.p1 with req := [(0, sp)], choice := [((0, 0), false)] }
  let s1 := { s0 with p1 := p1', ot := (s0.ot.stepIn (mulOTLen 0) true 1 ⟨sid, .choose false⟩).2 }
  let s2 := { s1 with ot := (s1.ot.stepIn (mulOTLen 0) true 0 ⟨sid, .send msgs⟩).2 }
  let s3 := { s2 with ot := (s2.ot.stepBack ⟨sid, .deliver⟩).2 }
  have hp1 : Machine.closeEval ((M.handle (.inl (1, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF1) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.reqMul 0 sp) (s0, sF0)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    rfl
  have hStart : Machine.closeEval ((M.handle (.inr (.inr (.outer (.startOT1 0 0))))).run
      (mkSt s0 sF1)) = PMF.pure (.inr (.inl .ack), mkSt s1 sF1) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (.outer (.startOT1 0 0))) s0 sF1).trans ?_
    simp [hComMulSimWord, simHandleWord, simNetWord, simStartOT1Word, HComMulSimWordState.init,
      StateT.run, qIdealBack, queryNet, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, idealNetOracle_inr, PMF.pure_bind,
      PMF.pure_map, fHComMul, HComMulState.stepBackdoor, HComMulState.stepInput, HComMulState.cap,
      HComMulState.setMul, HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds,
      extractMulReq, mulCheckReps, mkSt, s0, s1, p1', sF1, sF0, sp, sid, cap, C]
    rfl
  have hSub1 (q : RoutedNetQ 2 (HComMulSubIn 1) (HComMulIdealNQ 1)) sA r sB
      (h : simSub1Word 3 0 C q sA = pure (r, sB)) :
      Machine.closeEval ((M.handle (.inr (.inr (.sub 1 q)))).run (mkSt sA sF1)) =
        PMF.pure (.inr (.inr ⟨1, r⟩), mkSt sB sF1) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (.sub 1 q)) sA sF1).trans ?_
    dsimp only [fHComMul] at M ⊢
    simp [hComMulSimWord, simHandleWord, h, StateT.run, ProbOracleComp.runWith_pure,
      PMF.pure_map, mkSt, cap]
    rfl
  suffices hExec : (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval =
      PMF.pure true from ⟨hExec, (eval_exec_hComMulSimWord_eq cap C Z 0 []).symm.trans hExec⟩
  rw [exec, Machine.eval_run_eq_bind_closeEval, (by simp [M, mkSt, execMachine, Machine.comp,
    liftAdversary, Machine.liftRight, corruptRouter, hComMulSimWord, fHComMul,
    IdealFunctionality.toProtocol, s0, sF0, cap] : M.init.eval = PMF.pure (mkSt s0 sF0)),
    PMF.pure_bind, Machine.closeEval_runFrom]
  dsimp only [Z, queryParty, queryAdv]
  open ProbOracleComp MulOTWordState in
  rw [runWith_bind, runWith_query, hp1, PMF.pure_bind, runWith_bind, runWith_query, hStart,
    PMF.pure_bind, runWith_bind, runWith_query,
    hSub1 (.inl (0, ⟨sid, .send msgs⟩)) s1 (.inl none) s2 (by simp [simSub1Word,
      HComMulSimWordState.init, stepIn, s2, s1, s0, C, msgs, mulOTLen, mulCheckReps]),
    PMF.pure_bind, runWith_bind, runWith_query,
    hSub1 (.inr ⟨sid, .deliver⟩) s2 (.inr .ack) s3 (by simp [simSub1Word, simSub1BackWord,
      sub1LazyGuard, HComMulSimWordState.init, stepBack, stepIn, s3, s2, s1, s0, C, msgs,
      mulOTLen, mulCheckReps]),
    PMF.pure_bind, runWith_bind, runWith_query,
    hSub1 (.inr ⟨sid, .query⟩) s3 (.inr (.status ⟨true, true, true, false⟩)) s3 (by simp
      [simSub1Word, simSub1BackWord, HComMulSimWordState.init, stepBack, statusOf, stepIn,
        s3, s2, s1, s0, msgs, mulOTLen, mulCheckReps]),
    PMF.pure_bind, runWith_pure, PMF.pure_map]
  rfl

-- Closed multi-step execution witness for corrupt-input suppression and `abortParty` propagation
-- (`cap = fun _ => 3`, `C = {0}`, `κ = 0`): corrupt `reqMul` is suppressed, honest `reqMul`
-- records `sp`, outer `abortParty 0 1` aborts honest party `1`, and `queryMul 0` returns
-- `some .aborted` identically under `hComMulSimWord` and `hComMulSim`.
private example :
    let cap : ℕ → ℕ := fun _ => 3
    let C : Finset (Fin 2) := {0}
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let r0 ← queryParty (0 : Fin 2) (.reqMul 0 sp)
      let r1 ← queryParty (1 : Fin 2) (.reqMul 0 sp)
      let rAb ← queryAdv (.inr (HetMultiNetQ.outer (.abortParty 0 1)))
      let rFin ← queryParty (1 : Fin 2) (.queryMul 0)
      pure (r0.isNone && r1.isNone &&
        (match rAb with | .inr (.inl .ack) => true | _ => false) &&
        (rFin == some .aborted))
    (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval = PMF.pure true ∧
      (exec (fHComMul cap).toProtocol (hComMulSim cap) C Z 0 []).eval = PMF.pure true := by
  intro cap C sp Z
  let M := execMachine (fHComMul cap).toProtocol (hComMulSimWord cap) 0 C
  let mkSt (sS : HComMulSimWordState) (sF : HComMulState) : M.State := (sS, sF)
  let s0 : HComMulSimWordState := HComMulSimWordState.init 3 0
  let sF0 : HComMulState := HComMulState.init 3 C
  let sF1 : HComMulState := (HComMulState.stepInput 1 (.reqMul 0 sp) sF0).2
  let s1 : HComMulSimWordState := { s0 with p1 := { s0.p1 with aborted := [0] } }
  let sF2 : HComMulState := sF1.abortMulSlot 0 1
  have hinit : M.init.eval = PMF.pure (mkSt s0 sF0) := by
    simp [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSimWord, fHComMul, IdealFunctionality.toProtocol, s0, sF0, cap]
  have hp0 : Machine.closeEval ((M.handle (.inl (0, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF0) :=
    closeEval_execMachine_ideal_inl_of_mem (fHComMul cap) (hComMulSimWord cap) 0
      (by decide : (0 : Fin 2) ∈ C) (.reqMul 0 sp) (mkSt s0 sF0)
  have hp1 : Machine.closeEval ((M.handle (.inl (1, .reqMul 0 sp))).run (mkSt s0 sF0)) =
      PMF.pure (none, mkSt s0 sF1) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.reqMul 0 sp) (s0, sF0)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap,
      HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    rfl
  have hAb : Machine.closeEval
      ((M.handle (.inr (.inr (HetMultiNetQ.outer (.abortParty 0 1))))).run (mkSt s0 sF1)) =
      PMF.pure (.inr (.inl .ack), mkSt s1 sF2) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSimWord cap) 0 C
      (.inr (HetMultiNetQ.outer (.abortParty 0 1))) s0 sF1).trans ?_
    have hreq : (sF1.mulSlots 0).req 1 = some sp := by
      simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
        HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    have hndel : (sF1.mulSlots 0).delivered 1 = false := by
      simp [sF1, sF0, sp, HComMulState.stepInput, HComMulState.cap, HComMulState.setMul,
        HComMulState.init, HComAndState.init, HCom2State.init, MulSpec.inBounds]
    have hrec := (handle_abortParty_recorded cap 0 C 0 1 s0 (by decide) (by decide) (by decide)
      rfl hreq hndel).1
    exact (congrArg (PMF.map fun x => (x.1.1, mkSt x.1.2 x.2)) hrec).trans (PMF.pure_map _ _)
  have hFin : Machine.closeEval ((M.handle (.inl (1, .queryMul 0))).run (mkSt s1 sF2)) =
      PMF.pure (some .aborted, mkSt s1 sF2) := by
    refine (closeEval_execMachine_ideal_inl_of_notMem (fHComMul cap) (hComMulSimWord cap)
      0 (by decide : (1 : Fin 2) ∉ C) (.queryMul 0) (s1, sF2)).trans ?_
    simp [fHComMul, StateT.run, mkSt, sF2, sF1, sF0, HComMulState.abortMulSlot,
      HComMulState.stepInput, HComMulState.cap, HComMulState.setMul, HComMulState.init,
      HComAndState.init, HCom2State.init, MulSpec.inBounds, sp]
    rfl
  have hExec : (exec (fHComMul cap).toProtocol (hComMulSimWord cap) C Z 0 []).eval =
      PMF.pure true := by
    rw [exec, Machine.eval_run_eq_bind_closeEval, hinit, PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [Z, queryParty, queryAdv]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hp1, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hAb, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hFin, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  exact ⟨hExec, (eval_exec_hComMulSimWord_eq cap C Z 0 []).symm.trans hExec⟩

section PurePolyTimeTests

open Turing.MultiTapeTM

attribute [local instance] finite_openPoll finite_otBackdoor
attribute [local fun_prop]
  cpt_hcomAnd_stepInput cpt_hcomAnd_stepBackdoor
  cpt_toAnd? cpt_classifyOpen cpt_classifyOT
  cpt_extractMulReq cpt_extractHComBack cpt_checkLoopToPoll cpt_finish1Poll cpt_deriveV
  cpt_deriveA? cpt_extractShare1 cpt_extractShare0 cpt_allLookupTrue cpt_allContainsPair
  cpt_andSlotIsIdle cpt_andSlotIsVerified cpt_commitZerosRangeWord cpt_pollRangeWord
  cpt_setOpenedPairWord cpt_verifyB2SimWord cpt_check1Outcome cpt_check2Outcome
  cpt_populateP1ChoicesWord cpt_sub1LazyGuard cpt_simStartOT0Pure

-- Concrete discrimination of `extractHComBack`, `checkLoopToPoll`, and `MulOTWordState.stepIn`
-- under `eagerNorm = true` vs `eagerNorm = false`: over-wide messages are rejected by both modes,
-- while exact-width messages (`mulOTLen 0 = 3`) are accepted and delivered identically.
private example :
    let sp : MulSpec := ⟨0, 1, 2, 0⟩
    let sid : MulOTSID := ⟨sp, 0, 0⟩
    let overWide : OTMessages (List Bool) := ⟨[true, false], [false, true, false, true, true]⟩
    let exactMsgs : OTMessages (List Bool) := ⟨[true, false, true], [false, true, false]⟩
    let otRejEager := (({} : MulOTWordState).stepIn (mulOTLen 0) true 0 ⟨sid, .send overWide⟩).2
    let otRejLazy := (({} : MulOTWordState).stepIn (mulOTLen 0) false 0 ⟨sid, .send overWide⟩).2
    let otEager := (otRejEager.stepIn (mulOTLen 0) true 0 ⟨sid, .send exactMsgs⟩).2
    let otLazy := (otRejLazy.stepIn (mulOTLen 0) false 0 ⟨sid, .send exactMsgs⟩).2
    let otEagerReady := ((otEager.stepIn (mulOTLen 0) true 1
      ⟨sid, .choose true⟩).2.stepBack ⟨sid, .deliver⟩).2
    let otLazyReady := ((otLazy.stepIn (mulOTLen 0) false 1
      ⟨sid, .choose true⟩).2.stepBack ⟨sid, .deliver⟩).2
    extractHComBack (.hcomAnd (some .aborted)) = some .aborted ∧
      extractHComBack (.hcomAnd none) = none ∧
      extractHComBack .ack = none ∧
      checkLoopToPoll .waiting = .waiting ∧
      checkLoopToPoll (.passed [false, true]) = .opened true ∧
      checkLoopToPoll .failed = .aborted ∧
      otRejEager.msgs.lookup sid = none ∧
      otRejLazy.msgs.lookup sid = none ∧
      ((otEager.msgs.lookup sid).map (fun m => m.m₁.length)) = some 3 ∧
      ((otLazy.msgs.lookup sid).map (fun m => m.m₁.length)) = some 3 ∧
      otEagerReady.recvOut (mulOTLen 0) sid = some (.delivered [false, true, false]) ∧
      otLazyReady.recvOut (mulOTLen 0) sid = some (.delivered [false, true, false]) := by
  intro sp sid overWide exactMsgs otRejEager otRejLazy otEager otLazy otEagerReady otLazyReady
  have hrow : BitString.listRow 3 0 [false, true, false] = [false, true, false] := by
    rw [BitString.listRow]
    decide
  have hsel : (fitOTMessages 3 exactMsgs).select true = [false, true, false] := by
    rw [fitOTMessages_select, BitString.ofFn_ofList_eq_take]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [otEagerReady, otEager, otRejEager, overWide, exactMsgs, MulOTWordState.stepIn,
      MulOTWordState.stepBack, MulOTWordState.recvOut, mulOTLen, mulCheckReps, hsel, hrow]
  · simp [otLazyReady, otLazy, otRejLazy, overWide, exactMsgs, MulOTWordState.stepIn,
      MulOTWordState.stepBack, MulOTWordState.recvOut, mulOTLen, mulCheckReps, OTMessages.select,
      hrow]

-- External `module`-mode composition across `PurePolyTime`'s `@[local fun_prop]` certificates:
-- pipelines `simStartOT0Pure`, lazy `MulOTWordState.stepIn`/`recvOut`/`stepBack`, `classifyOT`,
-- `verifyB2SimWord`, `checkLoopToPoll`, `sub1LazyGuard`, `extractShare0`/`1`, `finish1Poll`,
-- `hcomAnd.stepInput`, and `extractHComBack` under `realize_ppt`.
private example (C : Finset (Fin 2)) (sp : MulSpec) :
    ComputableInPolyTime
      (fun p : HComMulSimWordState × (ℕ × ℕ) =>
        let c := p.2.1
        let κ := p.2.2
        let s' := simStartOT0Pure c κ C 0 0 p.1
        let sid : MulOTSID := ⟨sp, 0, 0⟩
        let ot1 := (s'.ot.stepIn (mulOTLen κ) false 1 ⟨sid, .choose false⟩).2
        let outOT := ot1.recvOut (mulOTLen κ) sid
        let pollOT := classifyOT (mulOTLen κ) outOT
        let pollV := checkLoopToPoll (verifyB2SimWord c κ 0 0 ⟨[], [], []⟩ 1 s'.hcom)
        let guard := sub1LazyGuard c κ C sid s'
        let shareXor := extractShare0 c κ 0 false guard s'.hcom ^^
          extractShare1 c κ 0 guard s'.hcom
        (finish1Poll pollOT pollV shareXor,
          extractHComBack (.hcomAnd (s'.hcom.stepInput 0 (.queryCommit 0)).1)))
      (encProd encHComMulSimWordState (encProd encNat encUnary))
      (encProd encOpenPoll (encSilentOption encHComAndOutput)) := by
  have hKu : ComputableInPolyTime
      (fun p : HComMulSimWordState × (ℕ × ℕ) => mulCheckReps p.2.2)
      (encProd encHComMulSimWordState (encProd encNat encUnary)) encUnary := by realize_ppt
  have hLu : ComputableInPolyTime
      (fun p : HComMulSimWordState × (ℕ × ℕ) => mulOTLen p.2.2)
      (encProd encHComMulSimWordState (encProd encNat encUnary)) encUnary := by realize_ppt
  have hOutOT :
      ComputableInPolyTime
        (fun p : HComMulSimWordState × (ℕ × ℕ) =>
          MulOTWordState.recvOut (mulOTLen p.2.2)
            (MulOTWordState.stepIn (mulOTLen p.2.2) false 1
              ⟨⟨sp, 0, 0⟩, .choose false⟩
              (simStartOT0Pure p.2.1 p.2.2 C 0 0 p.1).ot).2
            ⟨sp, 0, 0⟩)
        (encProd encHComMulSimWordState (encProd encNat encUnary))
        (encOption encOTBitsOutput) :=
    (show ComputableInPolyTime
        (fun p : HComMulSimWordState × (ℕ × ℕ) =>
          (MulOTWordState.stepIn (mulOTLen p.2.2) false 1 ⟨⟨sp, 0, 0⟩, .query⟩
            (MulOTWordState.stepIn (mulOTLen p.2.2) false 1
              ⟨⟨sp, 0, 0⟩, .choose false⟩
              (simStartOT0Pure p.2.1 p.2.2 C 0 0 p.1).ot).2).1)
        (encProd encHComMulSimWordState (encProd encNat encUnary))
        (encOption encOTBitsOutput) by
      realize_ppt).of_enc_eq fun _ => rfl
  realize_ppt

-- External `module`-mode composition for remaining exported `PurePolyTime` helpers:
-- `computable_lookupMulReq`, `HComMulOutput.toAnd?`, `extractMulReq`, `check1Outcome`,
-- `check2Outcome`, `deriveV`, `deriveA?`, `populateP1ChoicesWord`, `setOpenedPairWord`,
-- `pollRangeWord`, and `MulOTWordState.stepBack` (with non-constant `HComMulBackR` and
-- `HComMulOutput` inputs).
private example (C : Finset (Fin 2)) (sp : MulSpec) :
    ComputableInPolyTime
      (fun p : (HComMulSimWordState × (ℕ × ℕ)) × (HComMulBackR × HComMulOutput) =>
        let c := p.1.2.1
        let κ := p.1.2.2
        let sid : MulOTSID := ⟨sp, 0, 0⟩
        let spec0 := (lookupMulReq c p.1.1.p0.req 0).getD sp
        let p1 := populateP1ChoicesWord c κ 0 spec0 [] p.1.1.ot (mulCheckReps κ)
          (p.1.1.p1, p.1.1.hcom)
        let hcom1 := setOpenedPairWord c κ 0 0 0 [] [] [] (mulCheckReps κ) p1.2
        let c2 := check2Outcome c κ C 0 0 false [] [] hcom1
        let poll1 := check1Outcome c κ C 0 0 false [] [] c2.2
        let polled := pollRangeWord 0 0 (mulOTLen κ) c2.2
        let otBack := (p.1.1.ot.stepBack ⟨sid, .query⟩).1
        let req := extractMulReq p.2.1 0
        let hAnd := HComMulOutput.toAnd? p.2.2
        let da := deriveA? κ 0 C p.1.1.ot sid [] []
        let dv := deriveV (mulCheckReps κ) polled false ⟨[], [], []⟩
        (poll1, c2.1, otBack, req, hAnd, da, dv))
      (encProd (encProd encHComMulSimWordState (encProd encNat encUnary))
        (encProd encHComMulBackR encHComMulOutput))
      (encProd encOpenPoll (encProd encOpenPoll (encProd mulOTBackPort.reply
        (encProd (encSilentOption encMulSpec) (encProd (encSilentOption encHComAndOutput)
          (encProd (encSilentOption encBits) encBits)))))) := by
  have hKu : ComputableInPolyTime
      (fun p : (HComMulSimWordState × (ℕ × ℕ)) × (HComMulBackR × HComMulOutput) =>
        mulCheckReps p.1.2.2)
      (encProd (encProd encHComMulSimWordState (encProd encNat encUnary))
        (encProd encHComMulBackR encHComMulOutput)) encUnary := by realize_ppt
  have hLu : ComputableInPolyTime
      (fun p : (HComMulSimWordState × (ℕ × ℕ)) × (HComMulBackR × HComMulOutput) =>
        mulOTLen p.1.2.2)
      (encProd (encProd encHComMulSimWordState (encProd encNat encUnary))
        (encProd encHComMulBackR encHComMulOutput)) encUnary := by realize_ppt
  realize_ppt

end PurePolyTimeTests

section StrictPPTTests

open Turing.MultiTapeTM

-- External `module`-mode witnesses for `hComMulSimWord_isPPT`, `isPPT_compSim_hComMulSimWord`,
-- and `isPPTFamily_execMachine_hComMulSimWord` at zero, identity, and superpolynomial binary
-- capacity `cap κ = 2 ^ κ` (with `dummyAdversary` witnessing `SteadyAdversaryAdmissible`).
private example :
    (hComMulSimWord fun _ => 0).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (hComMulSimWord id).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (hComMulSimWord fun κ => 2 ^ κ).IsPPT hcomMulIdealNetPort hcomMulRealNetPort ∧
      (compSim (hComMulSimWord fun _ => 0) (dummyAdversary 2 _ _)).IsPPT
        hcomMulIdealNetPort hcomMulRealNetPort ∧
      (compSim (hComMulSimWord fun κ => 2 ^ κ) (dummyAdversary 2 _ _)).IsPPT
        hcomMulIdealNetPort hcomMulRealNetPort ∧
      Machine.IsPPTFamily
        (execMachine (fHComMulWord fun _ => 0).toProtocol (hComMulSimWord fun _ => 0))
        WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) ∧
      Machine.IsPPTFamily
        (execMachine (fHComMulWord fun κ => 2 ^ κ).toProtocol (hComMulSimWord fun κ => 2 ^ κ))
        WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) :=
  let hpow := ComputableInPolyTime.binary_two_pow
  let hdummy := steadyAdversaryAdmissible_dummy 2 hcomMulRealNetPort
  ⟨hComMulSimWord_isPPT (.const 0),
    hComMulSimWord_isPPT .unary_to_binary,
    hComMulSimWord_isPPT hpow,
    isPPT_compSim_hComMulSimWord (.const 0) hdummy,
    isPPT_compSim_hComMulSimWord hpow hdummy,
    isPPTFamily_execMachine_hComMulSimWord (.const 0),
    isPPTFamily_execMachine_hComMulSimWord hpow⟩

-- `eval_exec_fHComMulWord_hComMulSimWord_eq` instantiates across all four static corruption sets
-- at superpolynomial binary capacity `cap k = 2 ^ k`.
private example
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    let cap : ℕ → ℕ := fun k => 2 ^ k
    (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) ∅ Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) ∅ Z κ z).eval ∧
      (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) {0} Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) {0} Z κ z).eval ∧
      (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) {1} Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) {1} Z κ z).eval ∧
      (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) Finset.univ Z κ z).eval =
        (exec (fHComMul cap).toProtocol (hComMulSim cap) Finset.univ Z κ z).eval :=
  ⟨eval_exec_fHComMulWord_hComMulSimWord_eq _ ∅ Z κ z,
    eval_exec_fHComMulWord_hComMulSimWord_eq _ {0} Z κ z,
    eval_exec_fHComMulWord_hComMulSimWord_eq _ {1} Z κ z,
    eval_exec_fHComMulWord_hComMulSimWord_eq _ Finset.univ Z κ z⟩

-- The extracted `PPTCertificate` from `hComMulSimWord_isPPT` preserves its additive state-growth
-- bound on a concrete state-changing corrupt-receiver OT activation (`C = {1}`, `cap κ = 2 ^ κ`)
-- for every reply bound `b`.
private example (b : ℕ) :
    let cap : ℕ → ℕ := fun κ => 2 ^ κ
    let C : Finset (Fin 2) := {1}
    let sid : MulOTSID := ⟨⟨0, 1, 2, 0⟩, 0, 0⟩
    let q : RoutedNetQ 2 HComMulInput HComMulCompNetQ :=
      .inr (.sub 1 (.inl (1, ⟨sid, .choose true⟩)))
    let s : HComMulSimWordState := HComMulSimWordState.init 2 1
    let s' : HComMulSimWordState := { s with ot := { s.ot with choice := [(sid, true)] } }
    let w := hcomMulRealNetPort.query q
    s' ≠ s ∧
      ∃ cert : PPTCertificate (hComMulSimWord cap)
          (WordInterface.net hcomMulIdealNetPort) (WordInterface.net hcomMulRealNetPort),
        ((cert.codec 1 C).enc s').length ≤
          ((cert.codec 1 C).enc s).length + cert.growth ⟨1, b, C⟩ w := by
  intro cap C sid q s s' w
  refine ⟨fun h => absurd (congrArg (fun t => t.ot.choice) h) (by decide), ?_⟩
  obtain ⟨cert⟩ := hComMulSimWord_isPPT (cap := cap) ComputableInPolyTime.binary_two_pow
  let req : (WordInterface.net hcomMulRealNetPort).Channel × List Bool := ((), w)
  let st : (hComMulSimWord cap 1 C).State := s
  let st' : (hComMulSimWord cap 1 C).State := s'
  refine ⟨cert, cert.preserve ⟨1, b, C⟩ req st
    (hcomMulRealNetPort.reply (.inr (.inr ⟨1, .inl none⟩)), (cert.codec 1 C).enc st') ?_⟩
  dsimp only [wordHandle, WordInterface.net, req]
  rw [(cert.codec 1 C).decode_enc st]
  refine OracleComp.mem_supportWith_map_iff.mpr ⟨(.inr (.inr ⟨1, .inl none⟩), st'), ?_, rfl⟩
  have hdec : hcomMulRealNetPort.queryDecoder.decode w = q :=
    hcomMulRealNetPort.queryDecoder.decode_enc q
  have hstep : simHandleWord cap 1 C q s = pure (.inr (.inr ⟨1, .inl none⟩), s') := by
    simp [q, simHandleWord, simSub1Word, C, MulOTWordState.stepIn, s, HComMulSimWordState.init, s']
    rfl
  change (Sum.inr (Sum.inr ⟨1, Sum.inl none⟩), s') ∈
    OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulIdealNetPort) b
      (simHandleWord cap 1 C (hcomMulRealNetPort.queryDecoder.decode w) s))
  rw [hdec, hstep, ProbOracleComp.lowerWith_pure]
  exact Set.mem_singleton _

-- Concrete `eval_exec_fHComMulWord_hComMulSimWord_eq` check on a boundary `cap = 0` execution
-- whose environment inspects a routed adversary query and outputs `true` deterministically.
private example :
    let cap : ℕ → ℕ := fun _ => 0
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR) :=
      fun _ _ => do
        let r ← queryAdv (.inl (0, .queryCommit 0))
        pure (match r with | .inl none => true | _ => false)
    (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) {0} Z 0 []).eval = PMF.pure true := by
  intro cap Z
  let M := execMachine (fHComMul cap).toProtocol (hComMulSim cap) 0 {0}
  let s0 : M.State := (HComMulSimState.init 0 0, HComMulState.init 0 {0})
  have hinit : M.init.eval = PMF.pure s0 := by
    simp [M, s0, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      hComMulSim, fHComMul, IdealFunctionality.toProtocol, cap]
  have hq : Machine.closeEval ((M.handle (.inr (.inl (0, .queryCommit 0)))).run s0) =
      PMF.pure (.inl none, s0) := by
    refine (closeEval_execMachine_ideal_inr (fHComMul cap) (hComMulSim cap) 0 {0}
      (.inl (0, .queryCommit 0)) (HComMulSimState.init 0 0) (HComMulState.init 0 {0})).trans ?_
    dsimp only [fHComMul] at M ⊢
    simp [hComMulSim, StateT.run, ProbOracleComp.runWith_pure, PMF.pure_map, s0]
    rfl
  rw [eval_exec_fHComMulWord_hComMulSimWord_eq, exec, Machine.eval_run_eq_bind_closeEval,
    hinit, PMF.pure_bind, Machine.closeEval_runFrom]
  dsimp only [Z, queryAdv]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.pure_map]

end StrictPPTTests

end HComMulSimWordTests

/-!
## External `module`-mode tests for `HComMulProtocolWord.Hybrid`
-/
namespace CslibFrontierTests.Crypto.HComMulWordHybridTests

open Cslib Cslib.Crypto.Protocols.UC

/-- Boundary and head-shadowing witnesses for shared request lookup (`lookupMulReq`,
`lookupMulReq_inBounds`) and `HComMulProtocolWord.Hybrid` helpers (`p0XorUWord`, `p1XorCWord`,
`p1XorVWord`), including zero-capacity filtering (`c = 0`). -/
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let reqs : List (ℕ × MulSpec) :=
      [(0, sp), (1, ⟨0, 1, 4, 3⟩), (1, sp), (2, ⟨0, 1, 0, 3⟩)]
    let p0 : MulP0WordState :=
      { otData := [((0, 0), ([], [true])), ((0, 1), ([], [true])), ((0, 1), ([], [false]))] }
    let p1 : MulP1WordState :=
      { choice := [((0, 0), false), ((0, 1), true), ((0, 0), true)]
        recvV := [((0, 0), []), ((0, 1), [true]), ((0, 0), [true])] }
    lookupMulReq 4 reqs 0 = some sp ∧
      sp.inBounds 4 = true ∧
      lookupMulReq 4 reqs 1 = none ∧
      lookupMulReq 4 reqs 2 = none ∧
      lookupMulReq 0 reqs 0 = none ∧
      p0XorUWord p0 0 2 = false ∧
      p1XorCWord p1 0 2 = true ∧
      p1XorVWord p1 0 2 = true := by
  intro sp reqs p0 p1
  have h0 : lookupMulReq 4 reqs 0 = some sp := rfl
  exact ⟨h0, lookupMulReq_inBounds h0, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete behavioral external `module`-mode witness for `eval_exec_hComMulWordProtocol_eq`:
under `C = ∅`, an initial `queryMul 0` returns `none`, a `reqMul 0` registers session `0`, an
outer `.abortParty 0 0` marks session `0` aborted for party `0`, and a subsequent `queryMul 0`
returns `some .aborted` in both `hComMulWordProtocol (fun _ => 2)` and
`hComMulProtocol (fun _ => 2)`. -/
private example :
    let sp : MulSpec := ⟨0, 0, 1, 1⟩
    let ZMul : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let r0 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .queryMul 0))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .reqMul 0 sp))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.outer (.abortParty 0 0))))
      let r1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .queryMul 0))
      pure (r0.isNone && (r1 == some .aborted))
    (exec (hComMulWordProtocol (fun _ => 2)) (dummyAdversary 2 _ _) ∅ ZMul 0 []).eval =
        PMF.pure true ∧
      (exec (hComMulProtocol (fun _ => 2)) (dummyAdversary 2 _ _) ∅ ZMul 0 []).eval =
        PMF.pure true := by
  intro sp ZMul
  have hs :
      (exec (hComMulProtocol (fun _ => 2)) (dummyAdversary 2 _ _) ∅ ZMul 0 []).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let M := corruptRouter ∅ (hComMulProtocol (fun _ => 2) 0 ∅)
    let Sub := hetSessionRouter ∅ fun j => hComMulIdealSubs (fun _ => 2) j 0 ∅
    let sw0 : HComMulHybridState := {}
    let sw1 : HComMulHybridState := { p0 := { req := Function.update sw0.p0.req 0 (some sp) } }
    let sw2 : HComMulHybridState :=
      { sw1 with p0 := { sw1.p0 with aborted := Function.update sw1.p0.aborted 0 true } }
    let mkS : HComMulHybridState → Sub.State → M.State := fun sw sSub =>
      show HComMulHybridState × Sub.State from (sw, sSub)
    change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (ZMul 0 []) s)).map
      Prod.fst) = PMF.pure true
    have hinit : M.init.eval = Sub.init.eval.bind (fun sSub => PMF.pure (mkS sw0 sSub)) := by
      simp only [M, Sub, sw0, mkS, corruptRouter, hComMulProtocol, composeHetFamily,
        pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap, hComMulHybrid, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind]
    rw [hinit, PMF.bind_bind]
    refine (congrArg (PMF.bind _) (funext fun sSub => ?_)).trans (PMF.bind_const _ _)
    have hInl {x : HComMulInput} {out : Option HComMulOutput} {sw sw' : HComMulHybridState}
        (hx : hComMulPartyHandle 2 ∅ 0 x sw = pure (out, sw')) :
        Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkS sw sSub)) =
          PMF.pure (out, mkS sw' sSub) := by
      simp only [M, mkS, corruptRouter, Finset.notMem_empty, ↓reduceIte, hComMulProtocol,
        composeHetFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap, hComMulHybrid,
        StateT.run, liftHetMultiParty, hx]
      rfl
    have hq0 := hInl (x := .queryMul 0) (out := none) (sw := sw0) (sw' := sw0) rfl
    have hqReq := hInl (x := .reqMul 0 sp) (out := none) (sw := sw0) (sw' := sw1) (by
      simp [hComMulPartyHandle, sp, sw0, sw1, MulSpec.inBounds])
    have hq1 := hInl (x := .queryMul 0) (out := some .aborted) (sw := sw2) (sw' := sw2) (by
      simp [hComMulPartyHandle, sw2, sw1, sw0])
    have hqAb :
        Machine.closeEval ((M.handle (.inr (.inr (.outer (.abortParty 0 0))))).run (mkS sw1 sSub)) =
          PMF.pure (.inr (.inl .ack), mkS sw2 sSub) := by
      simp only [M, mkS, sw1, sw2, corruptRouter, routeNet_inr, hComMulProtocol, composeHetFamily,
        pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap, hComMulHybrid, StateT.run,
        Functor.map, StateT.map, hComMulNetHandle, hComMulNetP0, Finset.notMem_empty, ↓reduceIte,
        Nat.zero_lt_succ, Option.isNone_none, Function.update_self, Option.isSome_some,
        liftHetMultiParty]
      rfl
    rw [PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZMul]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hqReq, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hqAb, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq1, PMF.pure_bind,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  exact ⟨(eval_exec_hComMulWordProtocol_eq (fun _ => 2) (dummyAdversary 2 _ _) ∅ ZMul 0 []).trans
    hs, hs⟩

/-- External `module`-mode witness for `eval_exec_composeHetFamily_hComMulHybridWord_eq` under
partial corruption `C = {0}` over `hComMulWordIdealSubs (fun _ => 2)`: corrupt party `0`'s
`reqMul` and outer `abortParty 0 0` are ignored, while honest party `1`'s `reqMul` followed by
`abortParty 0 1` produces `some .aborted`. -/
private example :
    let sp : MulSpec := ⟨0, 0, 1, 1⟩
    let C : Finset (Fin 2) := {0}
    let ZMul : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ _ => do
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((0 : Fin 2), .reqMul 0 sp))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.outer (.abortParty 0 0))))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inl ((1 : Fin 2), .reqMul 0 sp))
      let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
        (.inr (.inr (.outer (.abortParty 0 1))))
      let r1 ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .queryMul 0))
      pure (r1 == some .aborted)
    (exec (composeHetFamily (hComMulHybridWord (fun _ => 2))
        (hComMulWordIdealSubs (fun _ => 2))) (dummyAdversary 2 _ _) C ZMul 0 []).eval =
        PMF.pure true ∧
      (exec (composeHetFamily (hComMulHybrid (fun _ => 2))
        (hComMulWordIdealSubs (fun _ => 2))) (dummyAdversary 2 _ _) C ZMul 0 []).eval =
        PMF.pure true := by
  intro sp C ZMul
  have hs :
      (exec (composeHetFamily (hComMulHybrid (fun _ => 2))
        (hComMulWordIdealSubs (fun _ => 2))) (dummyAdversary 2 _ _) C ZMul 0 []).eval =
        PMF.pure true := by
    rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
    let M := corruptRouter C
      (composeHetFamily (hComMulHybrid (fun _ => 2)) (hComMulWordIdealSubs (fun _ => 2)) 0 C)
    let Sub := hetSessionRouter C fun j => hComMulWordIdealSubs (fun _ => 2) j 0 C
    let sw0 : HComMulHybridState := {}
    let sw1 : HComMulHybridState := { p1 := { req := Function.update sw0.p1.req 0 (some sp) } }
    let sw2 : HComMulHybridState :=
      { sw1 with p1 := { sw1.p1 with aborted := Function.update sw1.p1.aborted 0 true } }
    let mkS (sw : HComMulHybridState) (sSub : Sub.State) : M.State := (sw, sSub)
    change (M.init.eval.bind fun s =>
      (Machine.closeEval (M.runFrom (ZMul 0 []) s)).map Prod.fst) = _
    rw [(by simp only [M, Sub, sw0, mkS, corruptRouter, composeHetFamily, pkgComposeHetFamily,
        Machine.comp, pkgMultiHybridWrap, hComMulHybrid, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.pure_bind] :
      M.init.eval = Sub.init.eval.bind fun sSub => PMF.pure (mkS sw0 sSub)), PMF.bind_bind]
    refine (congrArg (PMF.bind _) (funext fun sSub => ?_)).trans (PMF.bind_const _ _)
    have h0Mem : (0 : Fin 2) ∈ C := by decide
    have h1NotMem : (1 : Fin 2) ∉ C := by decide
    have hInl1 {x out sw sw'} (hx : hComMulPartyHandle 2 C 1 x sw = pure (out, sw')) :
        Machine.closeEval ((M.handle (.inl ((1 : Fin 2), x))).run (mkS sw sSub)) =
          PMF.pure (out, mkS sw' sSub) := by
      simp only [M, mkS, corruptRouter, h1NotMem, ↓reduceIte, composeHetFamily, pkgComposeHetFamily,
        Machine.comp, pkgMultiHybridWrap, hComMulHybrid, StateT.run, liftHetMultiParty, hx]
      rfl
    have hOut {q r sw sw'} (hq : hComMulNetHandle 2 0 C q sw = pure (r, sw')) :
        Machine.closeEval ((M.handle (.inr (.inr (.outer q)))).run (mkS sw sSub)) =
          PMF.pure (.inr (.inl r), mkS sw' sSub) := by
      simp only [M, mkS, corruptRouter, routeNet_inr, composeHetFamily, pkgComposeHetFamily,
        Machine.comp, pkgMultiHybridWrap, hComMulHybrid, StateT.run, Functor.map, StateT.map,
        liftHetMultiParty, hq]
      rfl
    have hq0 : Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .reqMul 0 sp))).run
        (mkS sw0 sSub)) = PMF.pure (none, mkS sw0 sSub) := by
      simp only [M, mkS, corruptRouter, h0Mem, ↓reduceIte]
      rfl
    rw [PMF.pure_bind, Machine.closeEval_runFrom]
    dsimp only [ZMul]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hq0, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hOut (r := .ack) (sw' := sw0) (by simp [hComMulNetHandle, hComMulNetP0, h0Mem]),
      PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hInl1 (out := none) (sw' := sw1)
        (by simp [h1NotMem, hComMulPartyHandle, sp, sw0, sw1, MulSpec.inBounds]),
      PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hOut (r := .ack) (sw' := sw2)
        (by simp [hComMulNetHandle, hComMulNetP1, h1NotMem, sw1, sw2]),
      PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      hInl1 (out := some .aborted) (sw' := sw2)
        (by simp [h1NotMem, hComMulPartyHandle, sw2, sw1, sw0]),
      PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  exact ⟨(eval_exec_composeHetFamily_hComMulHybridWord_eq (fun _ => 2)
    (hComMulWordIdealSubs (fun _ => 2)) (dummyAdversary 2 _ _) C ZMul 0 []).trans hs, hs⟩

end CslibFrontierTests.Crypto.HComMulWordHybridTests

/-!
## External `module`-mode tests for `HComMulProtocolWord.PolyTime` and `NetPPT`
-/
namespace CslibFrontierTests.Crypto.HComMulWordPPTTests

open Turing.MultiTapeTM Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Crypto.Protocols.UC.HComMulProtoWordInternal

-- Non-trivial encoding distinctness for `HComMulHybridWordState` and `CheckLoopRes`, plus reply
-- extractor pins distinguishing `openedLin`, `delivered`, `aborted`, and silent replies.
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let sPop : HComMulHybridWordState :=
      { p0 :=
          { bits := [(0, true)], req := [(0, sp)], rBit := [(0, false)]
            otData := [((0, 0), ([true, false], [true, false, true]))]
            chal1Done := [(0, 0)], chal2 := [((0, 0), [true])], sessOk := [((0, 0), true)]
            beaverD := [(0, true)], beaverU := [(0, false)], outShare := [(0, false)]
            aborted := [1] }
        p1 :=
          { bits := [(1, false)], req := [(0, sp)], choice := [((0, 0), true)]
            recvV := [((0, 0), [false, true, true])], ready0 := [(0, 0)]
            chal1 := [((0, 0), [false])], check1Ok := [((0, 0), true)]
            check2Ok := [((0, 0), true)], beaverE := [(0, false)], beaverV := [(0, true)]
            outShare := [(0, true)], aborted := [2] } }
    0 < (encHComMulHybridWordState ({} : HComMulHybridWordState)).length ∧
      encHComMulHybridWordState {} ≠ encHComMulHybridWordState sPop ∧
      encCheckLoopRes .waiting ≠ encCheckLoopRes .failed ∧
      encCheckLoopRes .failed ≠ encCheckLoopRes (.passed []) ∧
      andOutOpenedBit none = none ∧
      andOutOpenedBit (some (.committed 0)) = none ∧
      andOutOpenedBit (some (.openedLin [0, 1] true)) = some true ∧
      andOutOpenedBit (some (.andVerified 0 0 1 2)) = none ∧
      andOutOpenedBit (some .aborted) = none ∧
      andOutIsAborted (some .aborted) = true ∧
      andOutIsAborted (some (.openedLin [0] false)) = false ∧
      andOutIsAborted none = false ∧
      otOutDelivered none = none ∧
      otOutDelivered (some .aborted) = none ∧
      otOutDelivered (some (.delivered [true, false])) = some [true, false] ∧
      otOutIsAborted (some .aborted) = true ∧
      otOutIsAborted (some (.delivered [])) = false ∧
      otOutIsAborted none = false := by
  decide

-- Parameter schedule certificates instantiate cleanly at zero and linear capacities.
private example :
    let capLin : ℕ → ℕ := fun κ => κ + 4
    mulOTLen 0 = 3 ∧ mulExtCap capLin 0 = 32 ∧
      ComputableInPolyTime mulCheckReps encUnary encUnary ∧
      ComputableInPolyTime mulOTLen encUnary encUnary ∧
      ComputableInPolyTime mulCheckReps encUnary encNat ∧
      ComputableInPolyTime mulOTLen encUnary encNat ∧
      ComputableInPolyTime (mulExtCap (fun _ => 0)) encUnary encNat ∧
      ComputableInPolyTime (mulExtCap capLin) encUnary encNat := by
  have hlin : ComputableInPolyTime (fun κ => κ + 4) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 4))
  exact ⟨by decide, by decide, computable_mulCheckReps_unary .id',
    computable_mulOTLen_unary .id', computable_mulCheckReps_bin .id',
    computable_mulOTLen_bin .id', computable_mulExtCap (.const 0), computable_mulExtCap hlin⟩

-- External `module`-mode composition across the consolidated `StringOT.Ports`, `WordState2`,
-- `HComMulPorts`, and `MulOTWord` (`HComMulLayout`) `@[fun_prop]` certificates.
private example :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × (MulSpec × OTMessages (List Bool) × List (ℕ × MulSpec))) ×
          (MulOTWordState × SubSessionBackdoor MulOTSID OTBackdoor × HCom2WordState) =>
        let (κ, c, mId) := p.1.1
        let (sp, msgs, reqs) := p.1.2
        let (ot, q, hcom2) := p.2
        let sid : MulOTSID := ⟨sp, mId, 0⟩
        let mFit := fitOTMessages (mulOTLen κ) msgs
        let mSel := mFit.select true
        let ot1 := (ot.stepIn (mulOTLen κ) false 0 ⟨sid, OTInput.send mFit⟩).2
        let slots := mulSlotStride κ + slotR c κ mId + slotMaskR c κ mId 0 0 +
          slotMaskU c κ mId 0 0 + slotChoiceC c κ mId 0 + slotRecvV c κ mId 0 0
        let lins := linB2 c κ mId 0 0 (mSel.getD 0 false) false ++ linD c κ mId 0 ++
          linE c κ mId 0 ++ linCheckU c κ mId 0 false ++ linCheckV c κ mId 0 false
        (sp.inBounds c, lookupMulReq c reqs mId, hcom2.bank 0, slots, lins, ot1.stepBack q))
      (encProd (encProd (encProd encUnary (encProd encNat encNat))
        (encProd encMulSpec (encProd encOTBitsMsgs (encList (encProd encNat encMulSpec)))))
        (encProd encMulOTWordState (encProd mulOTBackPort.query encHCom2WordState)))
      (encProd encBool (encProd (encSilentOption encMulSpec) (encProd encHComWordState
        (encProd encNat (encProd (encList encNat)
          (encProd mulOTBackPort.reply encMulOTWordState)))))) := by
  have hL : ComputableInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × (MulSpec × OTMessages (List Bool) × List (ℕ × MulSpec))) ×
          (MulOTWordState × SubSessionBackdoor MulOTSID OTBackdoor × HCom2WordState) =>
        mulOTLen p.1.1.1)
      (encProd (encProd (encProd encUnary (encProd encNat encNat))
        (encProd encMulSpec (encProd encOTBitsMsgs (encList (encProd encNat encMulSpec)))))
        (encProd encMulOTWordState (encProd mulOTBackPort.query encHCom2WordState))) encUnary := by
    realize_ppt
  realize_ppt

-- Non-degenerate honest vs corrupted party and outer-network handler traces.
private example :
    let sp : MulSpec := ⟨0, 1, 2, 3⟩
    let s1 : HComMulHybridWordState := { p0 := { req := [(0, sp)] } }
    let s2 : HComMulHybridWordState := { p0 := { req := [(0, sp)], aborted := [0] } }
    (hComMulPartyHandleWord 4 ∅ 0 (.reqMul 0 sp) {} = pure (none, s1)) ∧
      (hComMulPartyHandleWord 4 {0} 0 (.reqMul 0 sp) {} = pure (none, {})) ∧
      (hComMulNetHandleWord 4 0 ∅ (.abortParty 0 0) s1 = pure (.ack, s2)) ∧
      (hComMulNetHandleWord 4 0 {0} (.abortParty 0 0) s1 = pure (.ack, s1)) ∧
      (hComMulPartyHandleWord 4 ∅ 0 (.queryMul 0) s2 = pure (some .aborted, s2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte, MulSpec.inBounds]; rfl
  · simp only [hComMulPartyHandleWord, Finset.mem_singleton, ↓reduceIte]
  · simp only [hComMulNetHandleWord, hComMulNetP0Word, mulNetAbort0Word, Finset.notMem_empty,
      ↓reduceIte]; rfl
  · simp only [hComMulNetHandleWord, hComMulNetP0Word, Finset.mem_singleton, ↓reduceIte]
  · simp only [hComMulPartyHandleWord, Finset.notMem_empty, ↓reduceIte]; rfl

-- External `module`-mode instantiation of `oppt_hComMulPartyHandleWord`,
-- `oppt_hComMulNetHandleWord`, `mulOppt_commitListLoop`, and `mulOppt_pollCommitsLoop`.
private example :
    (IsOraclePPTOn encMulPartyCall encMulPartyOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulPartyHandleWord 0 x.1.1.corrupted x.2.1 x.2.2 x.1.2)) ∧
    (IsOraclePPTOn encMulNetCall encMulNetOut fun x =>
      mulLow x.1.1.replyBound
        (hComMulNetHandleWord (x.1.1.secParam + 4) x.1.1.secParam x.1.1.corrupted x.2 x.1.2)) ∧
    (IsOraclePPTOn encUnary encUnit fun k =>
      mulLow k (commitListLoop 0 (fun t => t) [] k)) ∧
    (IsOraclePPTOn encUnary encBool fun k =>
      mulLow k (pollCommitsLoop 1 (fun t => t) k)) := by
  have hlin : ComputableInPolyTime (fun κ => κ + 4) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' .id' (.const 4))
  have hparty := oppt_hComMulPartyHandleWord (.const 0)
  have hnet := oppt_hComMulNetHandleWord hlin
  exact ⟨hparty, hnet,
    mulOppt_commitListLoop 0 .id'
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) (.const []) .id',
    mulOppt_pollCommitsLoop 1 .id'
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)) .id'⟩

end CslibFrontierTests.Crypto.HComMulWordPPTTests

/-!
## External `module`-mode tests for `HComMulWordRealize`
-/
namespace CslibFrontierTests.Crypto.HComMulWordRealizeTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HComMulSimWord
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private def linCap (κ : ℕ) : ℕ := κ + 2

private theorem computable_linCap : ComputableInPolyTime linCap encUnary encNat := by
  unfold linCap
  realize_ppt

private theorem polyBounded_linCap : PolynomiallyBounded linCap := by
  unfold linCap
  fun_prop

-- All strict-PPT endpoint/simulator certificates and the concrete and asymptotic emulation steps
-- share their ports and capacity hypothesis at `cap κ = κ + 2`; `hComMulWord_concreteEmulates` also
-- accepts the superpolynomial binary capacity `cap κ = 2 ^ κ` (where the error bound is `≥ 1`).
private example {Q R : Type} (control : WordPort Q R) :
    (hComMulWordProtocol linCap).IsPPT hcomMulPartyPort hcomMulCompNetPort ∧
      (fHComMulWord linCap).IsPPT hcomMulPartyPort hcomMulBackPort ∧
      (hComMulSimWord linCap).IsPPT (hComMulTarget Q R).network (hComMulSource control).network ∧
      Machine.IsPPTFamily
        (execMachine (fHComMulWord linCap).toProtocol (hComMulSimWord linCap))
        WordInterface.empty (WordInterface.exec hcomMulPartyPort hcomMulRealNetPort) ∧
      Computational.ConcreteEmulates (hComMulRuntimeSource control) (hComMulRuntimeTarget control)
        (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol (fun _ b => b)
        (fun κ _ => (linCap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.ConcreteEmulates (hComMulRuntimeSource control) (hComMulRuntimeTarget control)
        (hComMulWordProtocol fun κ => 2 ^ κ) (fHComMulWord fun κ => 2 ^ κ).toProtocol (fun _ b => b)
        (fun κ _ => ((2 ^ κ : ℕ) : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      (1 : ℝ≥0) ≤ ((2 ^ 7 : ℕ) : ℝ≥0) * ((7 + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (7 + 1) ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulSource control) (hComMulTarget Q R)
        (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol ∧
      Computational.EmulatesOn hcomMulPartyPort control (hComMulSource control) (hComMulTarget Q R)
        (hComMulWordProtocol linCap) (fHComMul linCap).toProtocol :=
  ⟨hComMulWordProtocol_isPPT computable_linCap,
    fHComMulWord_isPPT computable_linCap,
    hComMulSimWord_isPPT computable_linCap,
    isPPTFamily_execMachine_hComMulSimWord computable_linCap,
    hComMulWord_concreteEmulates computable_linCap control,
    hComMulWord_concreteEmulates ComputableInPolyTime.binary_two_pow control,
    (by
      rw [← NNReal.coe_le_coe]
      simp only [NNReal.coe_one, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv,
        NNReal.coe_natCast, NNReal.coe_ofNat]
      norm_num),
    hComMulWord_emulatesOn_fHComMulWord_admissible computable_linCap polyBounded_linCap control,
    hComMulWord_emulatesOn_admissible computable_linCap polyBounded_linCap control⟩

-- Concrete numeric error and exact zero-error regimes at `cap κ = κ + 2`: the error is strictly
-- between `0` and `1 / 2` at `κ = 7` (`81 / 256 < 1 / 2`) and below `1 / 10` at `κ = 10`
-- (`144 / 2048 < 1 / 10`), and distinguishing advantage is `0` when both parties are honest
-- (`C = ∅`) or both are corrupted (`C = Finset.univ`), for both `dummyAdversary` and any `A`.
private example {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R)
    (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (ZD : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let err7 : ℝ≥0 := (linCap 7 : ℝ≥0) * ((7 + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (7 + 1)
    (0 < err7 ∧ err7 < (2 : ℝ≥0)⁻¹) ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol D
        (hComMulSimWord linCap) {0} ZD 7 z < (2 : ℝ≥0)⁻¹ ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulSimWord linCap) A) {0} Z 7 z < (2 : ℝ≥0)⁻¹ ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulSimWord linCap) A) {1} Z 10 z < (10 : ℝ≥0)⁻¹ ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol D
        (hComMulSimWord linCap) ∅ ZD κ z = 0 ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol D
        (hComMulSimWord linCap) Finset.univ ZD κ z = 0 ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulSimWord linCap) A) ∅ Z κ z = 0 ∧
      advantage (hComMulWordProtocol linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulSimWord linCap) A) Finset.univ Z κ z = 0 := by
  intro D err7
  have herr7 : 0 < err7 ∧ err7 < (2 : ℝ≥0)⁻¹ := by norm_num [err7, linCap]
  refine ⟨herr7,
    (advantage_hComMulWord_dummy_le linCap {0} ZD 7 z).trans_lt herr7.2,
    (advantage_hComMulWord_compSim_le linCap A {0} Z 7 z).trans_lt herr7.2,
    (advantage_hComMulWord_compSim_le linCap A {1} Z 10 z).trans_lt (by norm_num [linCap]),
    ?_, ?_, ?_, ?_⟩
  · rw [advantage, eval_exec_hComMulWord_bothHonest linCap κ (Finset.notMem_empty 0)
      (Finset.notMem_empty 1), Game.advantage_self]
  · rw [advantage, eval_exec_hComMulWord_bothCorrupt linCap κ (Finset.mem_univ 0)
      (Finset.mem_univ 1), Game.advantage_self]
  · rw [advantage, exec_eq_exec_dummy, exec_compSim, eval_exec_hComMulWord_bothHonest linCap κ
      (Finset.notMem_empty 0) (Finset.notMem_empty 1), Game.advantage_self]
  · rw [advantage, exec_eq_exec_dummy, exec_compSim, eval_exec_hComMulWord_bothCorrupt linCap κ
      (Finset.mem_univ 0) (Finset.mem_univ 1), Game.advantage_self]

-- Positive `RuntimeBudget` and asymptotic non-vacuity witness at `cap κ = κ + 2` for every static
-- corruption set `C`: `dummyAdversary`, an auxiliary-input-reading strict-PPT environment `Z`, and
-- the scaling sampler `encUnary` satisfy both asymptotic witnesses and admit a polynomial
-- `RuntimeBudget` schedule with positive `env.states` and sampled advantage `< 1 / 2` at `κ = 7`.
private example (C : Finset (Fin 2)) :
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    Computational.Close (exec (hComMulWordProtocol linCap) D C Z)
        (exec (fHComMulWord linCap).toProtocol (hComMulSimWord linCap) C Z) ∧
      Computational.Close (exec (hComMulWordProtocol linCap) D C Z)
        (exec (fHComMulWord linCap).toProtocol (compSim (hComMulSimWord linCap) D) C Z) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        (∀ κ, 0 < (budget κ).env.states ∧
          (hComMulRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage
            (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) draw κ)
            (Computational.sampled (exec (fHComMulWord linCap).toProtocol
              (compSim (hComMulSimWord linCap) D) C Z) draw κ) ≤
            (linCap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
        Game.advantage
          (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) draw 7)
          (Computational.sampled (exec (fHComMulWord linCap).toProtocol
            (compSim (hComMulSimWord linCap) D) C Z) draw 7) < (2 : ℝ≥0)⁻¹ := by
  intro D Z draw
  have hZ : Z.IsPPT hcomMulPartyPort hcomMulRealNetPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have hC := hComMulWord_concreteWitness computable_linCap hcomMulRealNetPort
    hComMulSource_eligible_dummy
  have hstep (κ : ℕ) :
      0 < (budget κ).env.states ∧
        (hComMulRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z draw ∧
        Game.advantage
          (Computational.sampled (exec (hComMulWordProtocol linCap) D C Z) draw κ)
          (Computational.sampled (exec (fHComMulWord linCap).toProtocol
            (compSim (hComMulSimWord linCap) D) C Z) draw κ) ≤
          (linCap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
    have ht : (hComMulRuntimeSource hcomMulRealNetPort).tester κ (budget κ) D C Z draw :=
      ⟨trivial, Nat.zero_le _, hrun κ⟩
    have hpos : 0 < (budget κ).env.states := by
      have henv := (hrun κ).1
      cases hst : (budget κ).env with
      | mk tapes states steps =>
        rw [hst] at henv
        cases states with
        | zero => exact absurd henv Computational.not_withinEnvControlTime_zero_states
        | succ m => exact Nat.succ_pos m
    exact ⟨hpos, ht, hC.bound κ (budget κ) C Z draw ht⟩
  exact ⟨(hComMulWordDummyWitness computable_linCap polyBounded_linCap).close C Z ⟨hZ, trivial⟩,
    (hComMulWordWitness computable_linCap polyBounded_linCap hcomMulRealNetPort
      hComMulSource_eligible_dummy).close C Z ⟨hZ, trivial⟩,
    budget, hpoly, hstep, (hstep 7).2.2.trans_lt (by norm_num [linCap])⟩

-- Zero-capacity boundary (`cap κ = 0`, `κ = 0`, `z = []`) and negative witnesses rejecting
-- degenerate zero-state `RuntimeBudget`s on both `hComMulRuntimeSource` and `hComMulRuntimeTarget`.
private example (C : Finset (Fin 2)) :
    let cap0 : ℕ → ℕ := fun _ => 0
    let D := dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
    let Z : Environment 2 HComMulInput HComMulOutput
        (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR) := fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure []
    Computational.ConcreteEmulates (hComMulRuntimeSource hcomMulRealNetPort)
        (hComMulRuntimeTarget hcomMulRealNetPort) (hComMulWordProtocol cap0)
        (fHComMulWord cap0).toProtocol (fun _ b => b)
        (fun κ _ => (cap0 κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.EmulatesOn hcomMulPartyPort hcomMulRealNetPort
        (hComMulSource hcomMulRealNetPort)
        (hComMulTarget (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
          (RoutedNetR HComMulOutput HComMulCompNetR))
        (hComMulWordProtocol cap0) (fHComMulWord cap0).toProtocol ∧
      Computational.EmulatesOn hcomMulPartyPort hcomMulRealNetPort
        (hComMulSource hcomMulRealNetPort)
        (hComMulTarget (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
          (RoutedNetR HComMulOutput HComMulCompNetR))
        (hComMulWordProtocol cap0) (fHComMul cap0).toProtocol ∧
      advantage (hComMulWordProtocol cap0) (fHComMulWord cap0).toProtocol D
        (compSim (hComMulSimWord cap0) D) C Z 0 [] = 0 ∧
      ¬ (hComMulRuntimeSource hcomMulRealNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw ∧
      ¬ (hComMulRuntimeSource hcomMulRealNetPort).tester 7
        ⟨⟨2, 0, 100⟩, ⟨2, 1, 100⟩, 16, 8⟩ D C Z draw ∧
      ¬ (hComMulRuntimeTarget hcomMulRealNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ (hComMulSimWord cap0) C Z draw := by
  intro cap0 D Z draw
  have hcap0 : ComputableInPolyTime cap0 encUnary encNat := .const 0
  have hpoly0 : PolynomiallyBounded cap0 := .const 0
  refine ⟨hComMulWord_concreteEmulates hcap0 hcomMulRealNetPort,
    hComMulWord_emulatesOn_fHComMulWord_admissible hcap0 hpoly0 hcomMulRealNetPort,
    hComMulWord_emulatesOn_admissible hcap0 hpoly0 hcomMulRealNetPort,
    le_antisymm ?_ zero_le,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun⟩
  simpa [cap0] using advantage_hComMulWord_compSim_le cap0 D C Z 0 []

-- Honest-run completeness transfer at `cap κ = κ + 2`, `κ = 2` (`linCap 2 = 4`), `C = ∅`: both the
-- word-state real execution and the simulated word-state ideal execution output `true` with
-- probability `1` for every input pair `(a, b)`.
private example (a b : Bool) (z : List Bool) :
    (exec (hComMulWordProtocol linCap) (dummyAdversary 2 _ _) ∅
        (hComMulHonestEnv linCap a b) 2 z).eval = PMF.pure true ∧
      (exec (fHComMulWord linCap).toProtocol (hComMulSimWord linCap) ∅
        (hComMulHonestEnv linCap a b) 2 z).eval = PMF.pure true := by
  have hreal : (exec (hComMulWordProtocol linCap) (dummyAdversary 2 _ _) ∅
      (hComMulHonestEnv linCap a b) 2 z).eval = PMF.pure true := by
    rw [eval_exec_hComMulWordProtocol_eq]
    exact eval_exec_hComMulHonestEnv linCap 2 (by decide) a b z
  exact ⟨hreal, (eval_exec_hComMulWord_bothHonest linCap 2 (Finset.notMem_empty 0)
    (Finset.notMem_empty 1) (hComMulHonestEnv linCap a b) z).symm.trans hreal⟩

-- External `module`-mode usability check for `HComMulWordOfHCom2` at `cap κ = κ + 2`:
-- `hComMulWordProtocolOfHCom2 linCap` is strict PPT, concretely emulates `(fHComMulWord linCap)`
-- over `hComMulOfHCom2RuntimeSource`, asymptotically emulates the abstract `(fHComMul linCap)`
-- with `dummyAdversary` against a concrete strict-PPT environment and scaling sampler, and retains
-- only the committed-AND error term when both parties are corrupted.
private example {Q R : Type} (control : WordPort Q R)
    (ZD : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR)
    (κ : ℕ) (z : List Bool) :
    let D := dummyAdversary 2 HComMulOfHCom2RealQ HComMulOfHCom2RealR
    let Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2RealQ HComMulOfHCom2RealR :=
      fun _ bs => pure (bs.headD false)
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    (hComMulWordProtocolOfHCom2 linCap).IsPPT hcomMulPartyPort hComMulOfHCom2CompNetPort ∧
      Computational.ConcreteEmulates (hComMulOfHCom2RuntimeSource control)
        (hComMulRuntimeTarget control) (hComMulWordProtocolOfHCom2 linCap)
        (fHComMulWord linCap).toProtocol (fun _ b => b)
        (fun k _ => hComMulOfHCom2Err linCap k) ∧
      (∃ S, (hComMulTarget HComMulOfHCom2RealQ HComMulOfHCom2RealR).Eligible
          hComMulOfHCom2RealNetPort S ∧
        Negligible fun k => Game.advantage
          (Computational.sampled (exec (hComMulWordProtocolOfHCom2 linCap) D ∅ Z) draw k)
          (Computational.sampled (exec (fHComMul linCap).toProtocol S ∅ Z) draw k)) ∧
      advantage (hComMulWordProtocolOfHCom2 linCap) (fHComMulWord linCap).toProtocol
        D (hComMulWordSimOfHCom2 linCap) Finset.univ ZD κ z ≤
          (mulExtCap linCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  intro D Z draw
  have hZ : Z.IsPPT hcomMulPartyPort hComMulOfHCom2RealNetPort :=
    (show ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool by
      realize_ppt).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨S, w⟩ := hComMulWordOfHCom2_emulatesOn_admissible computable_linCap polyBounded_linCap
    hComMulOfHCom2RealNetPort D hComMulOfHCom2Source_eligible_dummy
  exact ⟨hComMulWordProtocolOfHCom2_isPPT computable_linCap,
    hComMulWordOfHCom2_concreteEmulates computable_linCap control,
    ⟨S, w.eligible, w.close ∅ Z ⟨hZ, trivial⟩ draw hdraw⟩,
    advantage_hComMulWordProtocolOfHCom2_dummy_le_of_iff linCap (by simp) ZD κ z⟩

-- External `module`-mode usability check for `HComMulWordOfHCom2OT` at `cap κ = κ + 2` and the
-- only corruption set with a string-OT error term, `C = {1}`: the composed protocol is strict PPT,
-- its simulator is `SteadyAdversaryAdmissible`, a strict-PPT environment that calls the honest
-- party is admitted with a call bound of `1` but not of `0`, its advantage against the abstract
-- functionality `fHComMul` is negligible, and the concrete bound at `κ = 60` lies strictly between
-- `0` and `1`.
private example :
    let D := dummyAdversary 2 HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR
    let Z : Environment 2 HComMulInput HComMulOutput HComMulOfHCom2OTRealQ
        HComMulOfHCom2OTRealR := fun _ bs =>
      (fun _ => bs.headD false) <$> ProbOracleComp.query (.inl (0, .queryCommit 0))
    let draw : Computational.Sampler := fun k => pure (encUnary k)
    let port := hComMulOfHCom2OTRealNetPort
    let err : ℝ≥0 := hComMulOfHCom2Err linCap 60 + hComMulOTErr 60 1
    (hComMulWordProtocolOfHCom2OT linCap).IsPPT hcomMulPartyPort hComMulOfHCom2OTCompNetPort ∧
      SteadyAdversaryAdmissible hcomMulIdealNetPort port (hComMulWordSimOfHCom2OT linCap) ∧
      (∃ S, (hComMulTarget HComMulOfHCom2OTRealQ HComMulOfHCom2OTRealR).Eligible port S ∧
        Negligible fun k => Game.advantage
          (Computational.sampled (exec (hComMulWordProtocolOfHCom2OT linCap) D {1} Z) draw k)
          (Computational.sampled (exec (fHComMul linCap).toProtocol S {1} Z) draw k)) ∧
      ¬ (hComMulOfHCom2OTCallSource port).tester 60 0 D {1} Z draw ∧
      (0 < err ∧ err < 1) ∧
      Game.advantage
        (Computational.sampled (exec (hComMulWordProtocolOfHCom2OT linCap) D {1} Z) draw 60)
        (Computational.sampled (exec (fHComMulWord linCap).toProtocol
          (compSim (hComMulWordSimOfHCom2OT linCap) D) {1} Z) draw 60) ≤ err := by
  intro D Z draw port err
  let iE := WordInterface.exec hcomMulPartyPort port
  have hZ : Z.IsPPT hcomMulPartyPort port := by
    have hq := iE.isOraclePPTOn_lowerWith_query (input := encEnvParam)
      (query := fun _ => .inl (0, .queryCommit 0)) (limit := fun e => e.replyBound)
      (.const (encOut := encFinite iE.Channel) (.inl ())) (.const _) (by realize_ppt)
    exact (hq.map_with (f := fun e _ => e.aux.headD false) (by realize_ppt)).of_eq fun _ => by
      dsimp only [Z]
      rw [ProbOracleComp.lowerWith_map, Functor.map_map]
  have hq (κ : ℕ) (z : List Bool) : OracleComp.IsQueryBounded (absorbAdversary {1} D Z κ z) 1 := by
    rw [absorbAdversary_dummy]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  have hdraw : IsPPTOn encUnary encBits draw :=
    (show ComputableInPolyTime encUnary encUnary encBits by realize_ppt).isPPTOn
  obtain ⟨S, w⟩ := hComMulWordOfHCom2OT_emulatesOn_admissible computable_linCap polyBounded_linCap
    port D hComMulOfHCom2OTSource_eligible_dummy
  refine ⟨hComMulWordProtocolOfHCom2OT_isPPT computable_linCap,
    steadyAdversaryAdmissible_hComMulWordSimOfHCom2OT computable_linCap,
    ⟨S, w.eligible, w.close {1} Z ⟨hZ, .inr ⟨1, fun κ z => by
      simpa only [Polynomial.eval_one] using hq κ z⟩⟩ draw hdraw⟩, ?_, ?_,
    (hComMulWordOfHCom2OT_concreteWitness computable_linCap port
      hComMulOfHCom2OTSource_eligible_dummy).bound 60 1 {1} Z draw (.inr fun z _ => hq 60 z)⟩
  · rintro (h | h)
    · simp at h
    · have h0 := h (encUnary 60) (by simp [draw])
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp
        ((OracleComp.isCostBounded_map_iff _ _ _).mp h0)).1 (by decide)
  · norm_num [err, hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, ucAbsorbBound, linCap,
      mulExtCap, mulSlotStride, mulCheckReps, mulOTLen]

-- Every corruption set other than `{1}` needs no call bound: the string-OT term disappears against
-- an arbitrary adversary and environment, and at capacity `0` the executions agree exactly.
private example {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulOfHCom2OTCompNetQ
      HComMulOfHCom2OTCompNetR Q R)
    (Z : Environment 2 HComMulInput HComMulOutput Q R) (C : Finset (Fin 2)) (hC : C ≠ {1})
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocolOfHCom2OT linCap) (fHComMulWord linCap).toProtocol A
        (compSim (hComMulWordSimOfHCom2OT linCap) A) C Z κ z ≤ hComMulOfHCom2Err linCap κ ∧
      advantage (hComMulWordProtocolOfHCom2OT fun _ => 0) (fHComMulWord fun _ => 0).toProtocol A
        (compSim (hComMulWordSimOfHCom2OT fun _ => 0) A) C Z κ z = 0 := by
  have hC' : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C := by
    revert hC
    decide +revert
  exact ⟨advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact linCap A hC' Z κ z,
    nonpos_iff_eq_zero.mp ((advantage_hComMulWordProtocolOfHCom2OT_compSim_le_of_exact _ A hC' Z κ
      z).trans_eq (by simp [hComMulOfHCom2Err, mulExtCap]))⟩

end CslibFrontierTests.Crypto.HComMulWordRealizeTests

/-!
## Two-party malicious GMW over bit oblivious transfer alone

External checks for `maliciousGMW2WordProtocolOfBitOT` on the one-gate circuit `andCircuit`, with an
interactive two-query environment and the growing sampler `1 ^ κ`: strict-PPT certificates, concrete
and asymptotic emulation of `fsfe` for all four static corruption sets, a numeric `0 < err < 1`
check at `Cset = {1}`, rejection of an insufficient call budget, and two `¬ EmulatesOn` separations
for endpoints that release an output before both inputs have arrived.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMW2OfBitOTTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private abbrev dummy : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR
    (RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfBitOTNetQ)
    (RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfBitOTNetR) :=
  dummyAdversary 2 _ _

private abbrev andSFE : Protocol 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (SFEBackdoor 2) (SFEBackdoorReply 2) :=
  (fsfe (MPC.circuitFunctionality 2 1 1 andCircuit)).toProtocol

private def unaryDraw : Computational.Sampler := fun κ => pure (encUnary κ)

private theorem unaryDraw_isPPT : IsPPTOn encUnary encBits unaryDraw :=
  (ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn

/-- Submits the first auxiliary bit as party `0`'s input, polls party `0`'s output, and reports
whether an output arrived. -/
private def pollEnv {Q R : Type} :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R := fun _ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((0 : Fin 2), .input fun _ => z.headD false))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((0 : Fin 2), .query))
  pure o.isSome

private theorem pollEnv_isQueryBounded {Q R : Type} (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pollEnv (Q := Q) (R := R) κ z) 2 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem pollEnv_isPPT {Q R : Type} (control : WordPort Q R) :
    pollEnv.IsPPT (sfePartyPort 2 1 1) control := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) control
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hin : ComputableInPolyTime (fun e : EnvParam =>
      (sfePartyPort 2 1 1).query ((0 : Fin 2), .input fun _ => e.aux.headD false))
      encEnvParam encBits := by
    convert ComputableInPolyTime.ite hb
      (.const ((sfePartyPort 2 1 1).query ((0 : Fin 2), .input fun _ => true)))
      (.const ((sfePartyPort 2 1 1).query ((0 : Fin 2), .input fun _ => false))) using 2 with e
    cases e.aux.headD false <;> rfl
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) hin hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query))) hlim
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.bind_with
    (second := fun _ u => pure ((sfePartyPort 2 1 1).replyDecoder.decode u).isSome)
    hfin.isOraclePPTOn)).congr fun e _ o t => by
      apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
      simp only [pollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
        bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
        Sum.map_inl, Sum.elim_inl]
      rfl

private theorem pollEnv_tests (Cset : Finset (Fin 2)) :
    (maliciousGMW2WordOfBitOTSource 1 1 (maliciousGMW2WordOfBitOTRealNetPort 1 1)).Tests
      (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1) dummy Cset pollEnv :=
  ⟨pollEnv_isPPT _, .inr ⟨2, fun κ z => by
    rw [absorbAdversary_dummy, Polynomial.eval_ofNat]
    exact pollEnv_isQueryBounded κ z⟩⟩

private theorem pollEnv_close (Cset : Finset (Fin 2)) :
    Computational.Close
      (exec (maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit) dummy Cset pollEnv)
      (exec andSFE (maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit) Cset pollEnv) :=
  (maliciousGMW2WordOfBitOTDummyWitness_of_syncBarrier andCircuit).close Cset pollEnv
    (pollEnv_tests Cset)

-- Certificates, polymorphic emulation, and a negligible sampled advantage for every corruption set.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit
    π.IsPPT (sfePartyPort 2 1 1) maliciousGMW2WordOfBitOTCompNetPort ∧
      S.IsPPT (gmwAuthIdealNetPort 2 1 1) port ∧
      (compSim S dummy).IsPPT (gmwAuthIdealNetPort 2 1 1) port ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordOfBitOTSource 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R) π andSFE ∧
      Computational.ConcreteEmulates (maliciousGMW2WordOfBitOTCallSource 1 1 control)
        (maliciousGMW2WordOfBitOTCallTarget 1 1 control) π andSFE (fun _ q => q)
        (maliciousGMW2WordOfBitOTErr 1 1 andCircuit) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec π dummy Cset pollEnv) unaryDraw κ)
        (Computational.sampled (exec andSFE S Cset pollEnv) unaryDraw κ)) :=
  ⟨maliciousGMW2WordProtocolOfBitOT_isPPT_of_fixedFinite 1 1 andCircuit,
    maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite 1 1 andCircuit,
    isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite 1 1 andCircuit
      (maliciousGMW2WordOfBitOTSource_eligible_dummy 1 1).2,
    maliciousGMW2WordOfBitOT_emulatesOn_of_syncBarrier andCircuit control,
    maliciousGMW2WordOfBitOT_concreteEmulates_of_syncBarrier andCircuit control,
    pollEnv_close Cset unaryDraw unaryDraw_isPPT⟩

private theorem gmwCap_andCircuit : gmwCap 2 1 1 andCircuit 60 = 11 := by
  rw [gmwCap, gmwCapVal_eq, gmwOutBase_eq]
  decide

private theorem gmwHybridBudget_andCircuit : gmwHybridBudget 2 1 1 andCircuit = 13 := by
  rw [gmwHybridBudget_eq, gmwWireSpec_eq, gmwOutBase_eq]
  decide

private theorem err_andCircuit_bounds :
    0 < maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 2 ∧
      maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 2 < 1 := by
  rw [maliciousGMW2WordOfBitOTErr, gmwHybridBudget_andCircuit]
  norm_num [authGMW2OfBitOTTotalErr, authGMW2OfBitOTErr, authGMW2OfBitOTOTErr,
    hComMulOfBitOTErr, hComMulBitOTOTErr, hComMulBitOTSlotSimBudget, hComMulOfHCom2Err,
    hComMulOTErr, hComMulOTCalls, ucAbsorbBound, authGMW2MulCap, mulExtCap, mulSlotStride,
    mulCheckReps, mulOTLen, gmwCap_andCircuit]

-- At `Cset = {1}`, the two-call environment is rejected at call index `1`, while `Cset = {0}`
-- accepts it even at call index `0`.
private example :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    ¬ (maliciousGMW2WordOfBitOTCallSource 1 1 port).tester 60 1 dummy {1} pollEnv unaryDraw ∧
      (maliciousGMW2WordOfBitOTCallSource 1 1 port).tester 60 0 dummy {0} pollEnv unaryDraw := by
  refine ⟨?_, .inl (.inl (by decide))⟩
  rintro (h | h)
  · revert h
    decide
  · have h0 := h (encUnary 60) (by simp [unaryDraw])
    rw [absorbAdversary_dummy] at h0
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h0).2 none
    exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h1).1 (by decide)

-- At `Cset = {1}` and `κ = 60`, the two-call environment distinguishes with advantage below `1`.
private example (z : List Bool) :
    advantage (maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit) andSFE dummy
      (maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit) {1} pollEnv 60 z < 1 :=
  (advantage_maliciousGMW2WordOfBitOT_dummy_le 1 1 andCircuit {1} pollEnv 60 2 z
    (pollEnv_isQueryBounded 60 z)).trans_lt err_andCircuit_bounds.2

-- Every other corruption set needs no call bound: the bounds hold for arbitrary adversaries and
-- environments, and tighten to the committed-AND term when the parties share corruption status.
private example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR Q R)
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (κ : ℕ) (z : List Bool) :
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let S := compSim (maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit) A
    let andErr : ℝ≥0 := mulExtCap (authGMW2MulCap (gmwCap 2 1 1 andCircuit)) κ * (2 : ℝ≥0)⁻¹ ^ κ
    advantage π andSFE A S ∅ Z κ z ≤ andErr ∧
      advantage π andSFE A S {0, 1} Z κ z ≤ andErr ∧
      advantage π andSFE A S {0} Z κ z ≤ authGMW2OfBitOTErr (gmwCap 2 1 1 andCircuit) κ :=
  ⟨advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff 1 1 andCircuit A (by decide) Z κ z,
    advantage_maliciousGMW2WordOfBitOT_compSim_le_of_iff 1 1 andCircuit A (by decide) Z κ z,
    advantage_maliciousGMW2WordOfBitOT_compSim_le_of_exact 1 1 andCircuit A (by decide) Z κ z⟩

/-- Broken endpoint answering every party query with the output `1`, before any input arrives. -/
private def eager {NQ NR : Type} (r : NR) :
    Protocol 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) NQ NR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output fun _ => true))
      | .inr _ => pure r }

/-- With both parties honest, `fsfe` withholds party `0`'s output until party `1` has an input,
against every simulator. -/
private theorem exec_andSFE_pollEnv {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (κ : ℕ) (z : List Bool) :
    (exec andSFE S ∅ pollEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let M := execMachine andSFE S κ ∅
  let mkSt (sA : (S κ ∅).State) (sF : SFEState 2 (BitString 1)) : M.State := (sA, sF)
  have hstep (x : SFEInput (BitString 1)) (sA : (S κ ∅).State) (sF : SFEState 2 (BitString 1)) :
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run (mkSt sA sF)) =
        PMF.pure ((SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).1,
          mkSt sA (SFEState.input (MPC.circuitFunctionality 2 1 1 andCircuit) 0 x sF).2) := by
    simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, andSFE, fsfe, IdealFunctionality.toProtocol, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  have hinit : M.init.eval = (S κ ∅).init.eval.map fun sA => mkSt sA {} := by
    simp only [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, andSFE, fsfe, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    rfl
  change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (pollEnv κ z) s)).map Prod.fst) =
    PMF.pure false
  rw [hinit, PMF.bind_map]
  refine (congrArg (PMF.bind (S κ ∅).init.eval) (funext fun sA => ?_)).trans (PMF.bind_const _ _)
  dsimp only [Function.comp_def, pollEnv]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hstep, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  simp [SFEState.input, SFEState.partyOutput]

/-- With both parties honest, `eager` always releases party `0`'s output. -/
private theorem exec_eager_pollEnv {NQ NR Q R : Type} (r : NR)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) NQ NR Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (eager r) A ∅ pollEnv κ z).eval = PMF.pure true := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  let M := execMachine (eager r) A κ ∅
  have hstep (x : SFEInput (BitString 1)) (s : M.State) :
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), x))).run s) =
        PMF.pure (some (.output fun _ => true), s) := by
    simp only [M, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, eager, StateT.run]
    rfl
  change (M.init.eval.bind fun s => (Machine.closeEval (M.runFrom (pollEnv κ z) s)).map Prod.fst) =
    PMF.pure true
  refine (congrArg (PMF.bind M.init.eval) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  dsimp only [pollEnv]
  rw [Machine.closeEval_runFrom, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    hstep, PMF.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
    PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem not_close_of_eval {x y : Computational.Run}
    (hx : ∀ κ z, (x κ z).eval = PMF.pure true) (hy : ∀ κ z, (y κ z).eval = PMF.pure false) :
    ¬ Computational.Close x y := fun h => by
  have hlim := h unaryDraw unaryDraw_isPPT 0
  simp [Computational.sampled, hx, hy, Game.succProbability] at hlim

-- Under the same source and target profiles, a broken real protocol does not emulate `fsfe`, and
-- `maliciousGMW2WordProtocolOfBitOT` does not emulate a broken ideal endpoint.
private example :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let source := maliciousGMW2WordOfBitOTSource 1 1 port
    let target := maliciousGMWAuthTarget 2 1 1 _ _
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port source target
        (eager (.inl ())) andSFE ∧
      ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port source target
        (maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit) (eager .ack) := by
  intro port source target
  have hD := maliciousGMW2WordOfBitOTSource_eligible_dummy 1 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_pollEnv _ dummy) (exec_andSFE_pollEnv S)
      (w.close ∅ pollEnv (pollEnv_tests ∅))
  · obtain ⟨S, w⟩ := h dummy hD
    exact not_close_of_eval (exec_eager_pollEnv _ S) (exec_andSFE_pollEnv _)
      ((w.close ∅ pollEnv (pollEnv_tests ∅)).symm.trans (pollEnv_close ∅))

end CslibFrontierTests.Crypto.MaliciousGMW2OfBitOTTests

/-!
## Execution-capped emulation for two-party malicious GMW over bit OT

External `module`-mode checks for `MaliciousGMW2WordOfBitOTExecCut` (`#1212`, `#10521`):
* positive multi-round interactive `(κ, z)`-reading `HasPolyRequestCost` environment
  `execCutPollEnv` (querying honest/corrupt party ports, session `0`'s `hCom2BitOTWordProtocol`, and
  a nested `fot Bool` backdoor in session `1`'s `dynStringOTWordProtocol`) with the scaling sampler
  `1 ^ κ`, exercising `maliciousGMW2WordOfBitOTExecCutSource`, ideal and real `ExecCap`, the dummy,
  admissible, and concrete witnesses (with `0 < err < 1` at `κ = 60, q = 5`), `EmulatesOn` over an
  arbitrary control port (on `andCircuit`, `asymAndNotCircuit`, and a zero-width wiring circuit),
  closed untruncated ideal and real `IsPPT` output laws across all four static corruption sets `∅`,
  `{0}`, `{1}`, and `{0, 1}`, and `¬ EmulatesOn` refutations against `eager`;
* non-steady adversary `saveReplyAdv` (`IsPPT` and `AdversaryRequestCostBounded`, yet
  `¬ SteadyAdversaryAdmissible`) accepted by `execCap_maliciousGMW2WordProtocolOfBitOT_of_cost`,
  `isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut`, and
  `isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut` against the `(κ, z)`-reading interactive
  `bitsPollEnv`, alongside the concrete non-dummy steady `doublingAdv` accepted with `bitsPollEnv`;
* target-hardening separation via `doublingAdv` (`w ↦ w ++ w`) and the `(κ + 1)`-round
  `feedbackEnv`, admitted by `maliciousGMW2WordOfBitOTSource` and `maliciousGMWAuthTarget` across
  every static corruption set (including `Cset = {1}`), yet violating `Computational.AdversaryCap`
  on both sides and rejected by `maliciousGMWAuthExecCutTarget` and
  `maliciousGMW2WordOfBitOTExecCutSource`;
* `Cset = {1}` call-bound-removal separation via `auxPollEnv` (`z.length` party polls), admitted by
  `maliciousGMW2WordOfBitOTExecCutSource` and rejected by `maliciousGMW2WordOfBitOTSource`.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMW2OfBitOTExecCutTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private abbrev RealQ : Type :=
  RoutedNetQ 2 (SFEInput (BitString 1)) MaliciousGMW2OfBitOTNetQ

private abbrev RealR : Type :=
  RoutedNetR (SFEOutput (BitString 1)) MaliciousGMW2OfBitOTNetR

private abbrev RealExecSpec :=
  execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR

private def bitsPort : WordPort (List Bool) (List Bool) :=
  ⟨encBits, Decoder.bits, encBits, Decoder.bits⟩

/-- Commitment query forwarded to session `0`'s `hCom2BitOTWordProtocol`. -/
private def hcom2BitOTQuery : RealQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 0 (.inr (.inr (.inl (0, .commit 2 true)))))))))

/-- Backdoor query reaching a nested `fot Bool` session inside session `1`'s
`dynStringOTWordProtocol`. -/
private def mulBitOTQuery : RealQ :=
  .inr (.inr (.inr (.inr (.inr (.sub 1 (.inr (.sub ⟨⟨0, 0, 0, 0⟩, 0, 0⟩
    (.inr (.sub 0 (.inr .query))))))))))

/-- Five-query interactive environment reading both `κ` and `z`: submits `z.headD false` on party
`1`, forwards `(encUnary κ).headD false` (`true` iff `0 < κ`) as party `0`'s input plus session-`0`
commitment and session-`1` `fot Bool` queries through the adversary, polls party `1`, and combines
the reply with `κ` and `z`. -/
private def execCutPollEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inl ((1 : Fin 2), .input fun _ => z.headD false))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _)
    (.inr (.inl ((0 : Fin 2), .input fun _ => (encUnary κ).headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr hcom2BitOTQuery)
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inr mulBitOTQuery)
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ _ _) (.inl ((1 : Fin 2), .query))
  pure (o.isSome || xor (z.headD false) ((encUnary κ).headD false))

private theorem computable_sfeInput_query {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) (i : Fin 2) :
    ComputableInPolyTime (fun a => (sfePartyPort 2 1 1).query (i, .input fun _ => b a))
      enc encBits := by
  convert ComputableInPolyTime.ite hb
    (.const ((sfePartyPort 2 1 1).query (i, .input fun _ => true)))
    (.const ((sfePartyPort 2 1 1).query (i, .input fun _ => false))) using 2 with a
  cases b a <;> rfl

private theorem computable_realNetInput_query {α : Type} {enc : α ↪ List Bool} {b : α → Bool}
    (hb : ComputableInPolyTime b enc encBool) (i : Fin 2) :
    ComputableInPolyTime
      (fun a => (maliciousGMW2WordOfBitOTRealNetPort 1 1).query (.inl (i, .input fun _ => b a)))
      enc encBits := by
  let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
  convert ComputableInPolyTime.ite hb
    (.const (port.query (.inl (i, .input fun _ => true))))
    (.const (port.query (.inl (i, .input fun _ => false)))) using 2 with a
  cases b a <;> rfl

private theorem execCutPollEnv_isPPT :
    execCutPollEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1) := by
  let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
  let iE := WordInterface.exec (sfePartyPort 2 1 1) port
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hz : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have _ : ComputableInPolyTime (fun e : EnvParam => encUnary e.secParam) encEnvParam encBits :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).encoding_comp
  have hk : ComputableInPolyTime (fun e : EnvParam => (encUnary e.secParam).headD false)
      encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query hz 1) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (computable_realNetInput_query hk 0) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query hcom2BitOTQuery)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query mulBitOTQuery)) hlim
  have hq₅ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .query))) hlim
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      (encUnary p.1.secParam).headD false) (encProd encEnvParam encBits) encBool :=
    hk.comp (.fst _ _)
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome ||
        xor (p.1.aux.headD false) ((encUnary p.1.secParam).headD false))
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq (hq₅.bind_with
    (second := fun e u => pure (((sfePartyPort 2 1 1).replyDecoder.decode u).isSome ||
      xor (e.aux.headD false) ((encUnary e.secParam).headD false)))
    hfin.isOraclePPTOn))))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [execCutPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem execCutPollEnv_hasPolyCost :
    HasPolyRequestCost (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
      execCutPollEnv := by
  let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
  have _ : ComputableInPolyTime (fun p : ℕ × List Bool => encUnary p.1)
      (encProd encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp
  have _ := computable_sfeInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 1
  have _ := computable_realNetInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => (encUnary p.1).headD false) (by realize_ppt) 0
  exact ⟨fun p =>
      ((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
      (((port.query (.inl ((0 : Fin 2), .input fun _ => (encUnary p.1).headD false)))).length + 1 +
      (((port.query hcom2BitOTQuery).length + 1) +
      (((port.query mulBitOTQuery).length + 1) +
      ((((sfePartyPort 2 1 1).query ((1 : Fin 2), .query)).length + 1) + 0)))),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ =>
              (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

private theorem execCutPollEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (execCutPollEnv κ z) 5 :=
  (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem pollEnv_hasPolyCost :
    HasPolyRequestCost (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
      MaliciousGMW2OfBitOTTests.pollEnv := by
  have _ := computable_sfeInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 0
  exact ⟨fun p =>
      ((sfePartyPort 2 1 1).query ((0 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
      ((((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1) + 0),
    by realize_ppt, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Positive multi-round check on `andCircuit` for every static corruption set
`Cset : Finset (Fin 2)` covering source eligibility and admission, ideal and real `ExecCap`, dummy,
admissible, and concrete witnesses, all three closed strict-PPT output laws, and negligible sampled
advantage under `1 ^ κ`. -/
private theorem positive_andCircuit (Cset : Finset (Fin 2)) :
    let D := MaliciousGMW2OfBitOTTests.dummy
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let F := MaliciousGMW2OfBitOTTests.andSFE
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Eligible port D ∧
    (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D Cset
      execCutPollEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) (sfeBackPort 2) port F S Cset execCutPollEnv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfBitOTCompNetPort port π D Cset
      execCutPollEnv ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit port).Tests (sfePartyPort 2 1 1) port S Cset
      execCutPollEnv ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit port).Tests (sfePartyPort 2 1 1) port
      (compSim S D) Cset execCutPollEnv ∧
    Game.advantage (Computational.sampled (exec π D Cset execCutPollEnv) draw 60)
      (Computational.sampled (exec F (compSim S D) Cset execCutPollEnv) draw 60) ≤
      maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 ∧
    IsPPT encBool (fun κ z => exec F S Cset execCutPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S D) Cset execCutPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset execCutPollEnv κ z) ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π D Cset execCutPollEnv) draw κ)
      (Computational.sampled (exec F S Cset execCutPollEnv) draw κ)) := by
  intro D port π F S draw
  have hD : (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Eligible port D :=
    maliciousGMW2WordOfBitOTSource_eligible_dummy 1 1
  have hZ : (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D
      Cset execCutPollEnv := ⟨execCutPollEnv_isPPT, execCutPollEnv_hasPolyCost⟩
  have hdummy := maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier andCircuit
  have hadm := maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier
    andCircuit port hD
  have hconc := maliciousGMW2WordOfBitOT_concreteWitness_of_syncBarrier andCircuit port hD
  have hcl : Computational.Close (exec π D Cset execCutPollEnv) (exec F S Cset execCutPollEnv) :=
    hdummy.close Cset execCutPollEnv hZ
  have hq5 : (maliciousGMW2WordOfBitOTCallSource 1 1 port).tester 60 5 D Cset execCutPollEnv draw :=
    .inr fun z _ => by
      rw [absorbAdversary_dummy]
      exact execCutPollEnv_isQueryBounded 60 z
  have hcb : Game.advantage (Computational.sampled (exec π D Cset execCutPollEnv) draw 60)
      (Computational.sampled (exec F (compSim S D) Cset execCutPollEnv) draw 60) ≤
      maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 := by
    have hb := hconc.bound 60 5 Cset execCutPollEnv draw hq5
    with_reducible exact hb
  exact ⟨hD, hZ,
    execCap_fsfe_circuitFunctionality_of_cost 2 1 1 andCircuit
      (maliciousGMW2WordDummySimOfBitOT_isPPT_of_fixedFinite 1 1 andCircuit) Cset execCutPollEnv
      hZ.2,
    execCap_maliciousGMW2WordProtocolOfBitOT_of_cost 1 1 andCircuit hD.1 hD.2.requestCostBounded
      Cset execCutPollEnv hZ.2,
    hdummy.carry Cset execCutPollEnv hZ,
    hadm.carry Cset execCutPollEnv hZ,
    hcb,
    hdummy.isPPT_ideal_exec rfl
      (fun h => ((Computational.Profile.tests_execCut_iff (sfePartyPort 2 1 1) (sfeBackPort 2)
        port F S Cset execCutPollEnv).mp h).2)
      (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 andCircuit).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut 1 1 andCircuit port hD.1
      hD.2.requestCostBounded Cset hZ,
    isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut 1 1 andCircuit port hD.1
      hD.2.requestCostBounded Cset hZ,
    hcl draw MaliciousGMW2OfBitOTTests.unaryDraw_isPPT⟩

-- Explicit instantiation across all four static corruption sets, concrete `0 < err < 1` at
-- `(κ = 60, q = 5)`, arbitrary control ports (on `andCircuit`, `asymAndNotCircuit`, and zero-width
-- wiring), nontrivial `(κ, z)` dependence of `execCutPollEnv`, and `¬ EmulatesOn` against `eager`.
private example {Q R : Type} (control : WordPort Q R) :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let zeroC : Circuit Boolean.signature (2 * 0) (2 * 0) :=
      Circuit.wiring Boolean.signature _root_.id
    let D := MaliciousGMW2OfBitOTTests.dummy
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit
    let src := maliciousGMW2WordOfBitOTExecCutSource 1 1 port
    let tgt := maliciousGMWAuthExecCutTarget 2 1 1 andCircuit port
    execCutPollEnv 0 [true] ≠ execCutPollEnv 1 [true] ∧
    execCutPollEnv 1 [true] ≠ execCutPollEnv 1 [false] ∧
    (0 < maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 ∧
      maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 < 1) ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMW2WordOfBitOTExecCutSource 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit control)
      π MaliciousGMW2OfBitOTTests.andSFE ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMW2WordOfBitOTExecCutSource 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit control)
      (maliciousGMW2WordProtocolOfBitOT 1 1 UCGMW2PCProtocol.asymAndNotCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 0 0) control
      (maliciousGMW2WordOfBitOTExecCutSource 0 0 control)
      (maliciousGMWAuthExecCutTarget 2 0 0 zeroC control)
      (maliciousGMW2WordProtocolOfBitOT 0 0 zeroC)
      (fsfe (MPC.circuitFunctionality 2 0 0 zeroC)).toProtocol ∧
    (∀ Cset ∈ ([∅, {0}, {1}, {0, 1}] : List (Finset (Fin 2))),
      IsPPT encBool (fun κ z => exec π D Cset execCutPollEnv κ z) ∧
      IsPPT encBool (fun κ z =>
        exec MaliciousGMW2OfBitOTTests.andSFE (compSim S D) Cset execCutPollEnv κ z)) ∧
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port src tgt
      (MaliciousGMW2OfBitOTTests.eager (.inl ())) MaliciousGMW2OfBitOTTests.andSFE ∧
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port src tgt
      π (MaliciousGMW2OfBitOTTests.eager .ack) := by
  intro port zeroC D π S src tgt
  have hD : src.Eligible port D := maliciousGMW2WordOfBitOTSource_eligible_dummy 1 1
  have hPoll : src.Tests (sfePartyPort 2 1 1) port D ∅ MaliciousGMW2OfBitOTTests.pollEnv :=
    ⟨MaliciousGMW2OfBitOTTests.pollEnv_isPPT port, pollEnv_hasPolyCost⟩
  have herr : 0 < maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 ∧
      maliciousGMW2WordOfBitOTErr 1 1 andCircuit 60 5 < 1 := by
    rw [maliciousGMW2WordOfBitOTErr, MaliciousGMW2OfBitOTTests.gmwHybridBudget_andCircuit]
    norm_num [authGMW2OfBitOTTotalErr, authGMW2OfBitOTErr, authGMW2OfBitOTOTErr,
      hComMulOfBitOTErr, hComMulBitOTOTErr, hComMulBitOTSlotSimBudget, hComMulOfHCom2Err,
      hComMulOTErr, hComMulOTCalls, ucAbsorbBound, authGMW2MulCap, mulExtCap, mulSlotStride,
      mulCheckReps, mulOTLen, MaliciousGMW2OfBitOTTests.gmwCap_andCircuit]
  have hne {κ₁ κ₂ : ℕ} {z₁ z₂ : List Bool}
      (hd : xor (z₁.headD false) ((encUnary κ₁).headD false) ≠
        xor (z₂.headD false) ((encUnary κ₂).headD false)) :
      execCutPollEnv κ₁ z₁ ≠ execCutPollEnv κ₂ z₂ := fun h => by
    let o0 : (q : (Fin 2 × SFEInput (BitString 1)) ⊕ RealQ) →
        ProbComp (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR q)
      | .inl _ => pure none
      | .inr _ => pure (.inl none)
    have hr := congrArg (fun p => (p.run o0).eval) h
    simp only [execCutPollEnv, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      ProbOracleComp.run_pure, o0, pure_bind, Option.isSome_none, Bool.false_or,
      ProbComp.eval_pure] at hr
    exact hd ((PMF.mem_support_pure_iff _ _).mp (hr ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
  refine ⟨hne (by decide), hne (by decide), herr,
    maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier andCircuit control,
    maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier _ control,
    maliciousGMW2WordOfBitOT_emulatesOn_execCut_admissible_of_syncBarrier zeroC control,
    fun Cset _ => by
      obtain ⟨_, _, _, _, _, _, _, _, hIdeal, hReal, _⟩ := positive_andCircuit Cset
      exact ⟨hReal, hIdeal⟩,
    fun h => by
      obtain ⟨S', w⟩ := h D hD
      exact MaliciousGMW2OfBitOTTests.not_close_of_eval
        (MaliciousGMW2OfBitOTTests.exec_eager_pollEnv _ D)
        (MaliciousGMW2OfBitOTTests.exec_andSFE_pollEnv S')
        (w.close ∅ _ hPoll),
    fun h => by
      obtain ⟨S', w⟩ := h D hD
      exact MaliciousGMW2OfBitOTTests.not_close_of_eval
        (MaliciousGMW2OfBitOTTests.exec_eager_pollEnv _ S')
        (MaliciousGMW2OfBitOTTests.exec_andSFE_pollEnv _)
        ((w.close ∅ _ hPoll).symm.trans (MaliciousGMW2OfBitOTTests.pollEnv_close ∅))⟩

/-! ### Non-steady adversary and concrete non-dummy steady adversary on `bitsPort` -/

/-- Strict-PPT adversary that issues one fixed network query and saves the encoded reply in its
state, outputting the previously saved reply. -/
private noncomputable def saveReplyAdv :
    ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec RealQ RealR) (.inl ((0 : Fin 2), .query))
      return (s, (maliciousGMW2WordOfBitOTRealNetPort 1 1).reply r) }

private theorem saveReplyAdv_isPPT :
    saveReplyAdv.IsPPT (maliciousGMW2WordOfBitOTRealNetPort 1 1) bitsPort := by
  let net := maliciousGMW2WordOfBitOTRealNetPort 1 1
  let iN := WordInterface.net net
  let iE := WordInterface.net bitsPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  let q0 : RealQ := .inl ((0 : Fin 2), .query)
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0)) (by
      unfold EArg encHandlerCall
      fun_prop)
  have hmap : IsOraclePPTOn EArg (encProd encBits encBits) fun x =>
      (fun w => (x.2.2, w)) <$> (iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0)) :=
    hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
  have hgrow : PolyBounded (fun x => (encProd (encPPTParam 2) encBits x).length)
      (fun x => bound x.1) :=
    ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono fun x => hcd x.1
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const (encIn := encPPTParam 2)
              ([] : List Bool)).isPPTOn.congr fun _ => by
                dsimp only [saveReplyAdv]
                simp only [map_pure]
                rfl
            handle := hmap.of_eq fun x => by
              dsimp only [wordHandle, saveReplyAdv, StateT.run, iN, net]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := hgrow
            preserve := fun p _ s y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [saveReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
  have hb := hbound_le p q0 u
  rw [List.take_of_length_le hu] at hb
  change (encBits (net.reply (iN.decodeReply q0 u))).length ≤ _
  rw [encBits_apply]
  exact hb.trans (Nat.le_add_left _ _)

private theorem saveReplyAdv_costBounded :
    AdversaryRequestCostBounded (maliciousGMW2WordOfBitOTRealNetPort 1 1) bitsPort saveReplyAdv :=
  ⟨fun _ _ =>
      ((maliciousGMW2WordOfBitOTRealNetPort 1 1).query (.inl ((0 : Fin 2), .query))).length + 1,
    .const _, fun _ _ _ => by
      dsimp only [saveReplyAdv, StateT.run, ProbOracleComp.query, OracleComp.query]
      exact ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (maliciousGMW2WordOfBitOTRealNetPort 1 1)).requestCost)
        (Sum.inr (Sum.inl ((0 : Fin 2), SFEInput.query)))).bind
        fun _ => .pure _ 0).mono (by simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_saveReplyAdv :
    ¬ SteadyAdversaryAdmissible (maliciousGMW2WordOfBitOTRealNetPort 1 1) bitsPort
      saveReplyAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := maliciousGMW2WordOfBitOTRealNetPort 1 1
  let s0 : (saveReplyAdv 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : RealR := .inr (.inr (.inr (.inr (.inl (some (.committed k.val))))))
  let replyOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (replyOf k).length
  let req0 : (WordInterface.net bitsPort).Channel × List Bool := ((), [])
  have hlen : ∀ k : Fin N, ((cert.codec 0 ∅).enc (replyOf k)).length ≤ L := fun k => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf k)) ∈ OracleComp.support
        (wordHandle saveReplyAdv (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf k), ?_, rfl⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨rawOf k, ?_, ?_⟩
      · exact (WordInterface.net net).mem_support_lowerWith_query
          (.inl ((0 : Fin 2), .query)) (rawOf k) cap
          (Finset.le_sup (f := fun j => (replyOf j).length) (Finset.mem_univ k))
      · rw [ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : Fin N → Fin (L + 1) × (Fin L → Bool) := fun k =>
    let w := (cert.codec 0 ∅).enc (replyOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf k₁)).length =
        ((cert.codec 0 ∅).enc (replyOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (replyOf k₁) = (cert.codec 0 ∅).enc (replyOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hdec := congrArg net.replyDecoder.decode ((cert.codec 0 ∅).enc.injective hw)
    simp only [replyOf, net.replyDecoder.decode_enc, rawOf] at hdec
    exact Fin.ext (HComMulOutput.committed.inj (Option.some.inj (Sum.inl.inj
      (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hdec)))))))
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

/-- Interactive `(κ, z)`-reading `bitsPort` environment sending a `(κ + 1)`-bit control word
`z.headD false :: List.replicate κ true` and a second probe `[true]` to the adversary. -/
private def bitsPollEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inl ((1 : Fin 2), .input fun _ => z.headD false))
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inr (z.headD false :: List.replicate κ true))
    let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr [true])
    let o ← ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool))
      (.inl ((1 : Fin 2), .query))
    pure (o.isSome || z.headD false)

private theorem bitsPollEnv_isPPT : bitsPollEnv.IsPPT (sfePartyPort 2 1 1) bitsPort := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) bitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hk : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true)
      encEnvParam encBits :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).encoding_comp
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeInput_query hb 1) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hb.encoding_comp.bitsAppend hk) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const ([true] : List Bool)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfePartyPort 2 1 1).query ((1 : Fin 2), .query))) hlim
  have _ := (sfePartyPort 2 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort 2 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfePartyPort 2 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [bitsPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left, iE, WordInterface.exec, WordInterface.sum, WordInterface.net, bitsPort,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
    rfl

private theorem bitsPollEnv_hasPolyCost :
    HasPolyRequestCost (sfePartyPort 2 1 1) bitsPort bitsPollEnv := by
  have _ := computable_sfeInput_query (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 1
  exact ⟨fun p =>
      ((sfePartyPort 2 1 1).query ((1 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
      ((p.1 + 2) + (2 + ((((sfePartyPort 2 1 1).query ((1 : Fin 2), .query)).length + 1) + 0))),
    by realize_ppt, fun κ z => by
      refine (OracleComp.IsCostBounded.query _).bind fun _ => ?_
      refine ((OracleComp.IsCostBounded.query _).mono ?_).bind fun _ => ?_
      · simp [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
          bitsPort]
      · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Stateless adversary issuing no network queries and answering every control word `w` with
`w ++ w`. -/
private def doublingAdv :
    ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      MaliciousGMW2OfBitOTNetQ MaliciousGMW2OfBitOTNetR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT :
    doublingAdv.IsPPT (maliciousGMW2WordOfBitOTRealNetPort 1 1) bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady :
    SteadyAdversaryAdmissible (maliciousGMW2WordOfBitOTRealNetPort 1 1) bitsPort doublingAdv where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

-- `saveReplyAdv` is rejected by `maliciousGMW2WordOfBitOTExecCutSource.Eligible` (non-steady), yet
-- accepted by the real-side `ExecCap` and both closed strict-PPT output laws on `bitsPollEnv`.
-- Meanwhile the concrete non-dummy steady `doublingAdv` is accepted by the admissible witness on
-- `bitsPollEnv` with negligible sampled advantage across every static corruption set.
private example (Cset : Finset (Fin 2)) :
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let F := MaliciousGMW2OfBitOTTests.andSFE
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit
    let src := maliciousGMW2WordOfBitOTExecCutSource 1 1 bitsPort
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    ¬ src.Eligible bitsPort saveReplyAdv ∧
    Computational.ExecCap (sfePartyPort 2 1 1) maliciousGMW2WordOfBitOTCompNetPort bitsPort
      π saveReplyAdv Cset bitsPollEnv ∧
    IsPPT encBool (fun κ z => exec π saveReplyAdv Cset bitsPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec F (compSim S saveReplyAdv) Cset bitsPollEnv κ z) ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit bitsPort).Tests (sfePartyPort 2 1 1) bitsPort
      (compSim S doublingAdv) Cset bitsPollEnv ∧
    Negligible (fun κ => Game.advantage
      (Computational.sampled (exec π doublingAdv Cset bitsPollEnv) draw κ)
      (Computational.sampled (exec F (compSim S doublingAdv) Cset bitsPollEnv) draw κ)) := by
  intro π F S src draw
  have hZ : src.Tests (sfePartyPort 2 1 1) bitsPort saveReplyAdv Cset bitsPollEnv :=
    ⟨bitsPollEnv_isPPT, bitsPollEnv_hasPolyCost⟩
  have hZD : src.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset bitsPollEnv :=
    ⟨bitsPollEnv_isPPT, bitsPollEnv_hasPolyCost⟩
  have wD := maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier andCircuit
    bitsPort ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hclD : Computational.Close (exec π doublingAdv Cset bitsPollEnv)
      (exec F (compSim S doublingAdv) Cset bitsPollEnv) :=
    wD.close Cset bitsPollEnv hZD
  exact ⟨fun h => not_steady_saveReplyAdv h.2,
    execCap_maliciousGMW2WordProtocolOfBitOT_of_cost 1 1 andCircuit saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset bitsPollEnv bitsPollEnv_hasPolyCost,
    isPPT_real_exec_maliciousGMW2WordOfBitOT_execCut 1 1 andCircuit bitsPort saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset hZ,
    isPPT_ideal_exec_maliciousGMW2WordOfBitOT_execCut 1 1 andCircuit bitsPort saveReplyAdv_isPPT
      saveReplyAdv_costBounded Cset hZ,
    wD.carry Cset bitsPollEnv hZD,
    hclD draw MaliciousGMW2OfBitOTTests.unaryDraw_isPPT⟩

/-! ### Target-hardening separation from `maliciousGMWAuthTarget` -/

/-- Environment feeding each control reply back as the next control request for `κ + 1` rounds,
starting from `[true]`. -/
private def feedbackEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w))
      [true]
    pure true

private theorem feedbackEnv_isPPT : feedbackEnv.IsPPT (sfePartyPort 2 1 1) bitsPort := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (count := fun e => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun e _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem absorb_doublingAdv_feedbackEnv_polyBounded (Cset : Finset (Fin 2)) :
    (absorbAdversary Cset doublingAdv feedbackEnv).PolyBounded 0 := by
  intro κ z
  rw [Polynomial.eval_zero]
  let LA := liftAdversary (n := 2) (In := SFEInput (BitString 1)) (Out := SFEOutput (BitString 1))
    (doublingAdv κ Cset)
  let s0 : LA.State := PUnit.unit
  have hiter : ∀ (k : ℕ) (w : List Bool),
      LA.runFrom (OracleComp.iterate k
        (fun u => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr u))
        w >>= fun _ => pure true) s0 = pure (true, s0) := by
    intro k
    induction k with
    | zero =>
      intro w
      rw [OracleComp.iterate_zero, pure_bind, Machine.runFrom_pure]
    | succ k ih =>
      intro w
      rw [OracleComp.iterate_succ_bind, bind_assoc, Machine.runFrom_bind, Machine.runFrom_query]
      have hstep : (LA.handle (.inr w)).run s0 = pure (w ++ w, s0) := by
        change Machine.liftRightProgram _ (pure (w ++ w, PUnit.unit)) = _
        exact Machine.liftRightProgram_pure _ _
      rw [hstep, pure_bind]
      exact ih (w ++ w)
  have heq : absorbAdversary Cset doublingAdv feedbackEnv κ z = pure true := by
    dsimp only [absorbAdversary, Machine.link, feedbackEnv]
    change (ProbOracleComp.sample (pure s0) >>= fun s =>
      Prod.fst <$> LA.runFrom _ s) = pure true
    rw [ProbOracleComp.sample_pure, pure_bind, hiter (κ + 1) [true], map_pure]
  rw [heq]
  exact OracleComp.IsCostBounded.pure _ 0

private theorem two_pow_mul_le_of_repliesFitOn {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec 2 (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfePartyPort 2 1 1) bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [pow_one, two_mul, ← List.length_append]
        exact hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv {NQ NR : Type} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (Cset : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) net bitsPort S Cset feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

-- Echo-doubling target-hardening separation (`#10521`) across every static corruption set `Cset`
-- (including `Cset = {1}`): `doublingAdv` and `feedbackEnv` are admitted by the uncapped source and
-- target (with a valid `Witness` for `S := compSim _ doublingAdv`), yet violate `AdversaryCap` on
-- both the real and ideal sides and are rejected by `maliciousGMWAuthExecCutTarget` and
-- `maliciousGMW2WordOfBitOTExecCutSource`.
private example (Cset : Finset (Fin 2)) :
    let π := maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit
    let F := MaliciousGMW2OfBitOTTests.andSFE
    let S := compSim (maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit) doublingAdv
    let uncappedSrc := maliciousGMW2WordOfBitOTSource 1 1 bitsPort
    let cappedSrc := maliciousGMW2WordOfBitOTExecCutSource 1 1 bitsPort
    let uncappedTgt := maliciousGMWAuthTarget 2 1 1 (List Bool) (List Bool)
    let cappedTgt := maliciousGMWAuthExecCutTarget 2 1 1 andCircuit bitsPort
    cappedSrc.Eligible bitsPort doublingAdv ∧
    uncappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv ∧
    Computational.Witness (sfePartyPort 2 1 1) bitsPort uncappedSrc uncappedTgt π F doublingAdv S ∧
    S.IsPPT (gmwAuthIdealNetPort 2 1 1) bitsPort ∧
    uncappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
      bitsPort doublingAdv Cset feedbackEnv ∧
    ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (gmwAuthIdealNetPort 2 1 1)
      bitsPort S Cset feedbackEnv ∧
    ¬ cappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv ∧
    ¬ cappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort 2 1 1) bitsPort uncappedSrc cappedTgt
      π F doublingAdv S) := by
  intro π F S uncappedSrc cappedSrc uncappedTgt cappedTgt
  have hA : cappedSrc.Eligible bitsPort doublingAdv := ⟨doublingAdv_isPPT, doublingAdv_steady⟩
  have hUncap : uncappedSrc.Tests (sfePartyPort 2 1 1) bitsPort doublingAdv Cset feedbackEnv :=
    ⟨feedbackEnv_isPPT, .inr ⟨0, absorb_doublingAdv_feedbackEnv_polyBounded Cset⟩⟩
  have hnoReal := not_adversaryCap_feedbackEnv (net := maliciousGMW2WordOfBitOTRealNetPort 1 1)
    (S := doublingAdv) Cset fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (sfePartyPort 2 1 1) (gmwAuthIdealNetPort 2 1 1)
      bitsPort S Cset feedbackEnv :=
    not_adversaryCap_feedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrejTgt : ¬ cappedTgt.Tests (sfePartyPort 2 1 1) bitsPort S Cset feedbackEnv := fun h =>
    hnoIdeal ((Computational.Profile.tests_execCut_iff (sfePartyPort 2 1 1) (sfeBackPort 2) bitsPort
      F S Cset feedbackEnv).mp h).2.1
  exact ⟨hA, hUncap,
    maliciousGMW2WordOfBitOTWitness_of_syncBarrier andCircuit bitsPort hA,
    isPPT_compSim_maliciousGMW2WordSimOfBitOT_of_fixedFinite 1 1 andCircuit hA.2,
    ⟨feedbackEnv_isPPT, trivial⟩, hnoReal, hnoIdeal, hrejTgt,
    fun h => hrejTgt
      ((maliciousGMW2WordOfBitOT_execCut_admissible_witness_of_syncBarrier andCircuit bitsPort
        hA).carry Cset feedbackEnv h),
    fun ⟨w⟩ => hrejTgt (w.carry Cset feedbackEnv hUncap)⟩

/-! ### `Cset = {1}` call-bound-removal separation -/

private def auxPollStep (_ : Unit) : ProbOracleComp RealExecSpec Unit :=
  (fun _ => ()) <$> ProbOracleComp.query (spec := RealExecSpec) (.inl ((0 : Fin 2), .query))

/-- Environment polling party `0` exactly `z.length` times, so its request cost is linear in
`z.length` while no `z`-independent polynomial in `κ` bounds its call count. -/
private def auxPollEnv :
    Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) RealQ RealR := fun _ z => do
  let _ ← OracleComp.iterate z.length auxPollStep ()
  pure true

private theorem auxPollEnv_isPPT :
    auxPollEnv.IsPPT (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1) := by
  let iE := WordInterface.exec (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.aux.length) encEnvParam encUnary := by
    realize_ppt
  have hq : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encBits
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), (sfePartyPort 2 1 1).query ((0 : Fin 2), .query))) :=
    IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const _) (by fun_prop)
  let step (e : EnvParam) (_ : Unit) : FunctionOracleComp iE.Channel Unit :=
    (fun _ => ()) <$> (List.take e.replyBound <$> ProbOracleComp.query
      (spec := fun _ : iE.Channel × List Bool => List Bool)
      (.inl (), (sfePartyPort 2 1 1).query ((0 : Fin 2), .query)))
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      (fun p => step p.1 p.2) :=
    hq.map (ComputableInPolyTime.const (encOut := encUnit) ())
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.aux.length) (step := step)
    hcnt (ComputableInPolyTime.const (encOut := encUnit) ()) hstep (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [auxPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate e.aux.length f ()) (funext fun _ => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, auxPollStep,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

private theorem auxPollEnv_hasPolyCost :
    HasPolyRequestCost (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
      auxPollEnv := by
  let c := ((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1
  let iE := WordInterface.exec (sfePartyPort 2 1 1) (maliciousGMW2WordOfBitOTRealNetPort 1 1)
  have hiter : ∀ k : ℕ, OracleComp.IsCostBounded iE.requestCost
      (OracleComp.iterate k auxPollStep () >>= fun _ => pure true) (k * c) := by
    intro k
    induction k with
    | zero =>
      simpa [OracleComp.iterate_zero] using OracleComp.IsCostBounded.pure (cost := iE.requestCost)
        true 0
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, bind_assoc]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost)
          (Sum.inr (Sum.inl ((0 : Fin 2), .query))))).bind fun _ => ih).mono (by
            change c + k * c ≤ (k + 1) * c
            rw [Nat.succ_mul, Nat.add_comm])
  exact ⟨fun p => p.2.length * c, by realize_ppt, fun _ z => hiter z.length⟩

private theorem le_of_auxPoll_isQueryBounded : ∀ (k q : ℕ),
    OracleComp.IsQueryBounded (OracleComp.iterate k auxPollStep () >>= fun _ => pure true) q →
      k ≤ q
  | 0, _, _ => Nat.zero_le _
  | k + 1, q, h => by
    rw [OracleComp.iterate_succ_bind, bind_assoc, auxPollStep, bind_map_left] at h
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have ih := le_of_auxPoll_isQueryBounded k (q - 1) (hcont none)
    omega

-- At `Cset = {1}`, `maliciousGMW2WordOfBitOTExecCutSource` admits `auxPollEnv` (and yields both
-- target `ExecCap` and `Close`), while `maliciousGMW2WordOfBitOTSource` rejects it because its
-- call count grows with `z.length`.
private example :
    let port := maliciousGMW2WordOfBitOTRealNetPort 1 1
    let D := MaliciousGMW2OfBitOTTests.dummy
    let S := maliciousGMW2WordDummySimOfBitOT 1 1 andCircuit
    (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D {1}
      auxPollEnv ∧
    (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit port).Tests (sfePartyPort 2 1 1) port S {1}
      auxPollEnv ∧
    Computational.Close
      (exec (maliciousGMW2WordProtocolOfBitOT 1 1 andCircuit) D {1} auxPollEnv)
      (exec MaliciousGMW2OfBitOTTests.andSFE S {1} auxPollEnv) ∧
    ¬ (maliciousGMW2WordOfBitOTSource 1 1 port).Tests (sfePartyPort 2 1 1) port D {1}
      auxPollEnv := by
  intro port D S
  have hZ : (maliciousGMW2WordOfBitOTExecCutSource 1 1 port).Tests (sfePartyPort 2 1 1) port D {1}
      auxPollEnv := ⟨auxPollEnv_isPPT, auxPollEnv_hasPolyCost⟩
  have w := maliciousGMW2WordOfBitOT_execCut_dummy_witness_of_syncBarrier andCircuit
  refine ⟨hZ, w.carry {1} auxPollEnv hZ, w.close {1} auxPollEnv hZ, ?_⟩
  rintro ⟨_, hC | ⟨pZ, hpZ⟩⟩
  · revert hC
    decide
  · have hq := hpZ 0 (List.replicate (pZ.eval 0 + 1) true)
    rw [absorbAdversary_dummy] at hq
    have hle := le_of_auxPoll_isQueryBounded (pZ.eval 0 + 1) (pZ.eval 0)
      (by simpa only [auxPollEnv, List.length_replicate] using hq)
    omega

end CslibFrontierTests.Crypto.MaliciousGMW2OfBitOTExecCutTests

/-!
## Execution-capped emulation for `n`-party malicious GMW over `(fMultiHComWord, fHComMulWord)`

External `module`-mode checks for `AuthGMWMultiParty.MaliciousGMWWordExecCut` (`#1212`, `#10521`):
* positive instantiations across `n = 1` (single-party boundary, `pairCount 1 = 0`, error `0`),
  `n = 2` (`andCircuit`, `asymAndNotCircuit`), and `n = 3` (`threePartyAndOrCircuit` with
  `0 < err < 2⁻¹` at `κ = 12`, plus a zero-width wiring circuit), arbitrary control ports, and
  arbitrary static corruption sets (including `∅`, `{0}`, dishonest-majority `{0, 2}`, and
  `Finset.univ`), covering all 11 new public declarations plus definitional `dummyAdversary`
  eligibility via `maliciousGMWWordSource_eligible_dummy` and polynomial `RuntimeBudget` schedules;
* genuinely `(κ, z)`-scaling interactive environments: `mpScaleEnv` (polling party `0`
  `κ + z.length` times, sending an adversary probe, and reading `z`, proved unbounded in request
  cost by any constant in either `κ` or `z.length`) and `mpBitsScaleEnv` (sending the
  `(z.length + κ)`-bit control word `z ++ List.replicate κ true`, also proved unbounded in both `κ`
  and `z.length`), plus an arbitrary-predicate (not assumed strict-PPT) environment witnessing that
  both standalone `ExecCap` theorems omit `Environment.IsPPT`;
* concrete stateful non-steady adversary `mpSaveReplyAdv` (strict PPT and
  `AdversaryRequestCostBounded`, yet proved `¬ SteadyAdversaryAdmissible` and rejected by both
  `maliciousGMWWordExecCutSource` and `maliciousGMWWordExecCutRuntimeSource` for every `n ≥ 1`),
  accepted by `execCap_maliciousGMWWordSim_compSim_of_cost`,
  `execCap_maliciousGMWWordProtocol_of_cost`, `isPPT_ideal_exec_maliciousGMWWord_of_cost` (including
  transfer to the left-associated `compSim (maliciousGMWWordDummySim ...) A`), and
  `isPPT_real_exec_maliciousGMWWord_of_cost` at `n = 1, 2, 3`;
* `#10521` echo-doubling separation (`mpDoublingAdv` and `mpFeedbackEnv`) at `n = 1` and `n = 3`
  (plus `n = 2` reusing `MaliciousGMW2OfBitOTExecCutTests.feedbackEnv`) across every static
  corruption set, showing uncapped asymptotic and `RuntimeBudget` profiles accept the interaction
  while `maliciousGMWAuthExecCutTarget`, `maliciousGMWWordExecCutSource`, and
  `maliciousGMWWordExecCutRuntimeSource` reject it, whereas `mpDoublingAdv` remains admitted and
  yields closed `IsPPT` laws on `mpBitsScaleEnv`;
* broken-endpoint `¬ EmulatesOn` and `¬ ConcreteEmulates` (for every error `< 1`) refutations at
  `n = 2` reusing `MaliciousGMW2OfBitOTTests.eager` and `MaliciousGMW2OfBitOTTests.pollEnv`.
-/
namespace CslibFrontierTests.Crypto.MaliciousGMWWordExecCutTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private abbrev MPRealQ (n : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString 1)) (Unit ⊕ AuthGMWRealQ n)

private abbrev MPRealR (n : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AuthGMWRealR n)

private abbrev mpBitsPort : WordPort (List Bool) (List Bool) :=
  MaliciousGMW2OfBitOTExecCutTests.bitsPort

private abbrev mpCompSim {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)

/-- Single-bit identity wiring circuit for `n` parties. -/
private def idBitCircuit (n : ℕ) : Circuit Boolean.signature (n * 1) (n * 1) :=
  Circuit.wiring Boolean.signature _root_.id

/-- Two-gate 3-party circuit computing `(x₀ ∧ x₁) ∨ x₂` for all three parties. -/
private def threePartyAndOrCircuit : Circuit Boolean.signature (3 * 1) (3 * 1) where
  size := 2
  program :=
    let w0 : Wire (3 * 1) 0 := .input (finProdFinEquiv (0, 0))
    let w1 : Wire (3 * 1) 0 := .input (finProdFinEquiv (1, 0))
    let w2 : Wire (3 * 1) 1 := .input (finProdFinEquiv (2, 0))
    let p1 : Program Boolean.signature (3 * 1) 1 :=
      Program.empty.gate ⟨Boolean.Op.and, fun j => if j = 0 then w0 else w1⟩
    p1.gate ⟨Boolean.Op.or, fun j => if j = 0 then .gate 0 else w2⟩
  outputs := fun _ => .gate 1

/-- Session-`0` `fMultiHComWord` backdoor probe valid for every `n ≥ 1` (including `n = 1`). -/
private def mhProbe (n : ℕ) [NeZero n] : MPRealQ n :=
  .inr (.inr (.inr (.sub 0 (.inr (.queryCommit 0 0)))))

/-! ### `(κ, z)`-scaling interactive environments -/

private def mpPollStep (n : ℕ) [NeZero n] (Q R : Type) (_ : Unit) :
    ProbOracleComp (execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R) Unit :=
  (fun _ => ()) <$> ProbOracleComp.query
    (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (.inl ((0 : Fin n), .query))

/-- Interactive `(κ, z)`-scaling environment over any control port: polls party `0` `κ + z.length`
times, sends `ping` to the adversary, polls party `0` once more, and returns
`o.isSome || z.headD false`. -/
private def mpScaleEnv (n : ℕ) [NeZero n] {Q R : Type} (ping : Q) :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R := fun κ z => do
  let _ ← OracleComp.iterate (κ + z.length) (mpPollStep n Q R) ()
  let _ ← ProbOracleComp.query
    (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R) (.inr ping)
  let o ← ProbOracleComp.query
    (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (.inl ((0 : Fin n), .query))
  pure (o.isSome || z.headD false)

private theorem mpScaleEnv_isPPT (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    (ping : Q) : (mpScaleEnv n ping).IsPPT (sfePartyPort n 1 1) control := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) control
  let q0 := (sfePartyPort n 1 1).query ((0 : Fin n), .query)
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  let step (e : EnvParam) (_ : Unit) := (fun _ => ()) <$> (List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (.inl (), q0))
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encUnit) encUnit
      (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const q0) (by fun_prop)).map
      (ComputableInPolyTime.const (encOut := encUnit) ())
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) hcnt
    (ComputableInPolyTime.const (encOut := encUnit) ()) hstep (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _
  have hping := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (control.query ping)) hlim
  have hlast := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ()) (.const q0) hlim
  have _ := (sfePartyPort n 1 1).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfePartyPort n 1 1).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  refine (hloop.seq (hping.seq (hlast.bind_with
    (second := fun e u => pure (((sfePartyPort n 1 1).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn))).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [mpScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    bind_map_left]
  refine congrArg (fun p => p >>= _) ?_
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun f => OracleComp.iterate (e.secParam + e.aux.length) f ())
    (funext fun _ => ?_)
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate, mpPollStep,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]
  rfl

private theorem mpScaleEnv_hasPolyCost (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R)
    (ping : Q) : HasPolyRequestCost (sfePartyPort n 1 1) control (mpScaleEnv n ping) := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) control
  let c0 := ((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1
  let cp := (control.query ping).length + 1
  have hiter : ∀ k : ℕ, OracleComp.IsCostBounded iE.requestCost
      (OracleComp.iterate k (mpPollStep n Q R) ()) (k * c0) := by
    intro k
    induction k with
    | zero =>
      simpa [OracleComp.iterate_zero] using
        OracleComp.IsCostBounded.pure (cost := iE.requestCost) () 0
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost)
          (Sum.inr (Sum.inl ((0 : Fin n), .query))))).bind fun _ => ih).mono (by
            change c0 + k * c0 ≤ (k + 1) * c0
            rw [Nat.succ_mul, Nat.add_comm])
  refine ⟨fun p => (p.1 + p.2.length) * c0 + (cp + (c0 + 0)), by realize_ppt, fun κ z => ?_⟩
  exact (hiter (κ + z.length)).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem le_of_mpPoll_isCostBounded {n : ℕ} [NeZero n] {Q R : Type}
    (control : WordPort Q R)
    (cont : Unit → ProbOracleComp
      (execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R) Bool) :
    ∀ (k B : ℕ), OracleComp.IsCostBounded
      (WordInterface.exec (sfePartyPort n 1 1) control).requestCost
      (OracleComp.iterate k (mpPollStep n Q R) () >>= cont) B → k ≤ B
  | 0, _, _ => Nat.zero_le _
  | k + 1, B, h => by
    rw [OracleComp.iterate_succ_bind, bind_assoc, mpPollStep, bind_map_left] at h
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    let c0 := ((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1
    have hc0 : 1 ≤ c0 := Nat.succ_pos _
    have h1' : c0 ≤ B := h1
    have ih := le_of_mpPoll_isCostBounded control cont k (B - c0) (hcont none)
    omega

/-- Interactive `mpBitsPort` environment whose single control request `z ++ List.replicate κ true`
grows in length with both `κ` and `z`, then polls party `0` and inspects the reply. -/
private def mpBitsScaleEnv (n : ℕ) [NeZero n] :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ z => do
    let r ← ProbOracleComp.query
      (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (List Bool) (List Bool)) (.inr (z ++ List.replicate κ true))
    let _ ← ProbOracleComp.query
      (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (List Bool) (List Bool)) (.inl ((0 : Fin n), .query))
    pure (decide (0 < r.length) || z.headD false)

private theorem mpBitsScaleEnv_isPPT (n : ℕ) [NeZero n] :
    (mpBitsScaleEnv n).IsPPT (sfePartyPort n 1 1) mpBitsPort := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) mpBitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hk : ComputableInPolyTime (fun e : EnvParam => List.replicate e.secParam true)
      encEnvParam encBits :=
    (show ComputableInPolyTime EnvParam.secParam encEnvParam encUnary by fun_prop).encoding_comp
  have haux : ComputableInPolyTime EnvParam.aux encEnvParam encBits := by fun_prop
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (haux.bitsAppend hk) hlim
  have hq₂ : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => List.take p.1.replyBound <$> ProbOracleComp.query
        (spec := fun _ : iE.Channel × List Bool => List Bool)
        (.inl (), (sfePartyPort n 1 1).query ((0 : Fin n), .query))) :=
    IsOraclePPTOn.query_take (Sum.inl () : iE.Channel) (.const _) (by fun_prop)
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      decide (0 < p.2.length) || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by realize_ppt
  refine (hq₁.bind_with (second := fun e r =>
      (fun _ => decide (0 < r.length) || e.aux.headD false) <$> (List.take e.replyBound <$>
        ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool)
          (.inl (), (sfePartyPort n 1 1).query ((0 : Fin n), .query))))
    (hq₂.map_discard hfin)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  simp only [mpBitsScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rfl

private theorem mpBitsScaleEnv_hasPolyCost (n : ℕ) [NeZero n] :
    HasPolyRequestCost (sfePartyPort n 1 1) mpBitsPort (mpBitsScaleEnv n) := by
  let c0 := ((sfePartyPort n 1 1).query ((0 : Fin n), .query)).length + 1
  refine ⟨fun p => (p.2.length + p.1 + 1) + (c0 + 0), by realize_ppt, fun κ z => ?_⟩
  refine ((OracleComp.IsCostBounded.query _).mono ?_).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  simp [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
    mpBitsPort, MaliciousGMW2OfBitOTExecCutTests.bitsPort]

/-! ### Non-steady reply-stashing adversary and steady echo-doubling adversary -/

/-- Strict-PPT, `AdversaryRequestCostBounded` adversary that queries `mhProbe n` once and stores the
encoded reply in its state, returning the previous reply. Fails `SteadyAdversaryAdmissible` for
every `n ≥ 1` because `MPRealR n` contains infinitely many `MultiHComOutput.committed 0 k` replies.
-/
private noncomputable def mpSaveReplyAdv (n : ℕ) [NeZero n] :
    ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec (MPRealQ n) (MPRealR n)) (mhProbe n)
      return (s, (maliciousGMWWordRealNetPort n 1 1).reply r) }

private theorem mpSaveReplyAdv_isPPT (n : ℕ) [NeZero n] :
    (mpSaveReplyAdv n).IsPPT (maliciousGMWWordRealNetPort n 1 1) mpBitsPort := by
  let net := maliciousGMWWordRealNetPort n 1 1
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := n)
  obtain ⟨c, d, hcd⟩ := hbound_poly.exists_le
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply (mhProbe n) <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) (mhProbe n)) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel (mhProbe n)))
      (.const (iN.request (mhProbe n))) (by
        unfold EArg encHandlerCall
        fun_prop)
  have hmap := hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt)
  have hfst := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  refine ⟨{ codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
            init := (ComputableInPolyTime.const (encIn := encPPTParam n)
              ([] : List Bool)).isPPTOn.congr fun _ => by
                simp only [mpSaveReplyAdv, map_pure]
                rfl
            handle := hmap.of_eq fun _ => by
              dsimp only [wordHandle, mpSaveReplyAdv, StateT.run, iN, net]
              rw [ProbOracleComp.lowerWith_bind]
              simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
              rfl
            normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
            growth := fun p _ => bound p
            growth_poly := ((PolyBounded.const c).mul ((hfst.add (.const 1)).pow d)).mono
              fun x => hcd x.1
            preserve := fun p _ _ y hy => ?_ }⟩
  rw [wordHandle] at hy
  dsimp only [mpSaveReplyAdv, StateT.run] at hy
  rw [ProbOracleComp.lowerWith_bind] at hy
  simp only [ProbOracleComp.lowerWith_pure] at hy
  obtain ⟨z, hz, hyz⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨r, hr, hzr⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
  rw [OracleComp.eq_of_mem_supportWith_pure hzr] at hyz
  obtain ⟨rfl, rfl⟩ := hyz.symm
  obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound (mhProbe n) hr
  have hb := hbound_le p (mhProbe n) u
  rw [List.take_of_length_le hu] at hb
  exact hb.trans (Nat.le_add_left _ _)

private theorem mpSaveReplyAdv_costBounded (n : ℕ) [NeZero n] :
    AdversaryRequestCostBounded (maliciousGMWWordRealNetPort n 1 1) mpBitsPort
      (mpSaveReplyAdv n) :=
  ⟨fun _ _ => ((maliciousGMWWordRealNetPort n 1 1).query (mhProbe n)).length + 1,
    .const _, fun _ _ _ =>
      ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net (maliciousGMWWordRealNetPort n 1 1)).requestCost)
        (Sum.inr (mhProbe n))).bind fun _ => .pure _ 0).mono (by
          simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_mpSaveReplyAdv (n : ℕ) [NeZero n] :
    ¬ SteadyAdversaryAdmissible (maliciousGMWWordRealNetPort n 1 1) mpBitsPort
      (mpSaveReplyAdv n) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := maliciousGMWWordRealNetPort n 1 1
  let s0 : (mpSaveReplyAdv n 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : MPRealR n :=
    .inr (.inr (.inr (.inr ⟨0, .inr (some (.committed 0 k.val))⟩)))
  let replyOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (replyOf k).length
  let req0 : (WordInterface.net mpBitsPort).Channel × List Bool := ((), [])
  have hlen : ∀ k : Fin N, ((cert.codec 0 ∅).enc (replyOf k)).length ≤ L := fun k => by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (replyOf k)) ∈ OracleComp.support
        (wordHandle (mpSaveReplyAdv n) (WordInterface.net net) (WordInterface.net mpBitsPort)
          cert.codec ⟨0, cap, ∅⟩ req0 ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [mpSaveReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind]
      refine OracleComp.mem_supportWith_map_iff.mpr ⟨([], replyOf k), ?_, rfl⟩
      refine OracleComp.mem_supportWith_bind_iff.mpr ⟨rawOf k, ?_, ?_⟩
      · exact (WordInterface.net net).mem_support_lowerWith_query (mhProbe n) (rawOf k) cap
          (Finset.le_sup (f := fun j => (replyOf j).length) (Finset.mem_univ k))
      · rw [ProbOracleComp.lowerWith_pure]
        exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ req0 s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ : Fin N → Fin (L + 1) × (Fin L → Bool) := fun k =>
    let w := (cert.codec 0 ∅).enc (replyOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (replyOf k₁)).length =
        ((cert.codec 0 ∅).enc (replyOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (replyOf k₁) = (cert.codec 0 ∅).enc (replyOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hdec := net.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    have hsig := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj
      (Sum.inr.inj (Sum.inr.inj hdec))))).2
    exact Fin.ext (MultiHComOutput.committed.inj (Option.some.inj (Sum.inr.inj hsig))).2
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

/-- Stateless steady adversary answering every control word `w` with `w ++ w` and making no network
queries. -/
private def mpDoublingAdv (n : ℕ) :
    ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem mpDoublingAdv_eligible (n : ℕ) [NeZero n] :
    (maliciousGMWWordExecCutSource n 1 1 mpBitsPort).Eligible mpBitsPort (mpDoublingAdv n) := by
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam n × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  have hppt : (mpDoublingAdv n).IsPPT (maliciousGMWWordRealNetPort n 1 1) mpBitsPort :=
    ⟨{ codec := fun _ _ => punitWordCodec
       init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
       handle := (((hreq.bitsAppend hreq).prod
         (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
           fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
       normalize := ComputableInPolyTime.const []
       growth := fun _ _ => 0
       growth_poly := PolyBounded.const 0
       preserve := fun _ _ _ _ hx => by
         obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
         exact le_rfl }⟩
  refine ⟨hppt, ?_, ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩⟩
  obtain ⟨a⟩ := hppt
  exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)

/-- `(κ + 1)`-round reply-feedback environment over `mpBitsPort`, starting from `[true]`. -/
private def mpFeedbackEnv (n : ℕ) :
    Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1)) (List Bool) (List Bool) :=
  fun κ _ => do
    let _ ← OracleComp.iterate (κ + 1)
      (fun w => ProbOracleComp.query
        (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (List Bool) (List Bool)) (.inr w)) [true]
    pure true

private theorem mpFeedbackEnv_isPPT (n : ℕ) [NeZero n] :
    (mpFeedbackEnv n).IsPPT (sfePartyPort n 1 1) mpBitsPort := by
  let iE := WordInterface.exec (sfePartyPort n 1 1) mpBitsPort
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  let step (e : EnvParam) (w : List Bool) := List.take e.replyBound <$>
    ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool => List Bool) (.inr (), w)
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + 1) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits) (by fun_prop)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) hcnt
    (ComputableInPolyTime.const (encOut := encBits) [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ _ hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [mpFeedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem mp_two_pow_mul_le_of_repliesFitOn {n : ℕ} [NeZero n]
    {ιI : Type} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp (execSpec n (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec (sfePartyPort n 1 1) mpBitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
          (List Bool) (List Bool)) (.inr u)) w >>= cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec n (SFEInput (BitString 1))
      (SFEOutput (BitString 1)) (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · rw [pow_one, two_mul, ← List.length_append]
        exact hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_mpFeedbackEnv {n : ℕ} [NeZero n] {NQ NR : Type}
    {net : WordPort NQ NR} {S : Adversary n (List Bool) (List Bool) NQ NR}
    (Cset : Finset (Fin n))
    (hS : ∀ κ w s, ∃ s', ((S κ Cset).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap (sfePartyPort n 1 1) net mpBitsPort S Cset (mpFeedbackEnv n) := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ Cset).init.eval.support_nonempty
  have h := mp_two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ Cset)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

/-! ### Positive, scaling, and `RuntimeBudget` checks -/

-- Polymorphic control-port concrete and asymptotic `execCut` emulation across `n = 1, 2, 3`,
-- asymmetric 2-party `asymAndNotCircuit`, and a zero-width 3-party wiring circuit.
private example {Q R : Type} (control : WordPort Q R) :
    let C₁ := idBitCircuit 1
    let C₃ := threePartyAndOrCircuit
    let zeroC : Circuit Boolean.signature (3 * 0) (3 * 0) :=
      Circuit.wiring Boolean.signature _root_.id
    Computational.ConcreteEmulates
      (maliciousGMWWordExecCutRuntimeSource 1 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 1 1 1) control
        (maliciousGMWAuthExecCutTarget 1 1 1 C₁ control) (fun _ => 0))
      (maliciousGMWWordProtocol 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 1 (gmwCap 1 1 1 C₁) κ) ∧
    Computational.ConcreteEmulates
      (maliciousGMWWordExecCutRuntimeSource 3 1 1 control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 3 1 1) control
        (maliciousGMWAuthExecCutTarget 3 1 1 C₃ control) (fun _ => 0))
      (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr 3 (gmwCap 3 1 1 C₃) κ) ∧
    Computational.EmulatesOn (sfePartyPort 1 1 1) control
      (maliciousGMWWordExecCutSource 1 1 1 control)
      (maliciousGMWAuthExecCutTarget 1 1 1 C₁ control)
      (maliciousGMWWordProtocol 1 1 1 C₁)
      (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 2 1 1) control
      (maliciousGMWWordExecCutSource 2 1 1 control)
      (maliciousGMWAuthExecCutTarget 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit control)
      (maliciousGMWWordProtocol 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit)
      (fsfe (MPC.circuitFunctionality 2 1 1 UCGMW2PCProtocol.asymAndNotCircuit)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 3 1 1) control
      (maliciousGMWWordExecCutSource 3 1 1 control)
      (maliciousGMWAuthExecCutTarget 3 1 1 C₃ control)
      (maliciousGMWWordProtocol 3 1 1 C₃)
      (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol ∧
    Computational.EmulatesOn (sfePartyPort 3 0 0) control
      (maliciousGMWWordExecCutSource 3 0 0 control)
      (maliciousGMWAuthExecCutTarget 3 0 0 zeroC control)
      (maliciousGMWWordProtocol 3 0 0 zeroC)
      (fsfe (MPC.circuitFunctionality 3 0 0 zeroC)).toProtocol :=
  ⟨maliciousGMWWord_execCut_concreteEmulates_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWord_execCut_concreteEmulates_of_syncBarrier 3 1 1 _ control,
    maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 1 1 1 _ control,
    maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 2 1 1 _ control,
    maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 3 1 1 _ control,
    maliciousGMWWord_emulatesOn_execCut_admissible_of_syncBarrier 3 0 0 _ control⟩

/-- Shared positive scaling check at any `n ≥ 1`, circuit `C`, and static corruption set `Cset`
using `dummyAdversary`, `mpScaleEnv n (mhProbe n)`, and the scaling sampler `1 ^ κ`. -/
private theorem positive_dummy_scaling (n : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (Cset : Finset (Fin n)) :
    let port := maliciousGMWWordRealNetPort n 1 1
    let D : ExecAdversary n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) (MPRealQ n) (MPRealR n) :=
      dummyAdversary n _ _
    let π := maliciousGMWWordProtocol n 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let SD := maliciousGMWWordDummySim n 1 1 C
    let S := mpCompSim C D
    let Z : Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (MPRealQ n) (MPRealR n) := mpScaleEnv n (mhProbe n)
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    let rtTgt := Computational.ConcreteProfile.ofRuntime (sfePartyPort n 1 1) port
      (maliciousGMWAuthExecCutTarget n 1 1 C port) (fun _ => 0)
    (maliciousGMWWordExecCutSource n 1 1 port).Eligible port D ∧
    (maliciousGMWWordExecCutSource n 1 1 port).Tests (sfePartyPort n 1 1) port D Cset Z ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordNetPort n) port π D Cset Z ∧
    (maliciousGMWAuthExecCutTarget n 1 1 C port).Tests (sfePartyPort n 1 1) port SD Cset Z ∧
    (maliciousGMWAuthExecCutTarget n 1 1 C port).Tests (sfePartyPort n 1 1) port S Cset Z ∧
    IsPPT encBool (fun κ z => exec F SD Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec F S Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π D Cset Z κ z) ∧
    Negligible (fun κ => Game.advantage (Computational.sampled (exec π D Cset Z) draw κ)
      (Computational.sampled (exec F SD Cset Z) draw κ)) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (maliciousGMWWordExecCutRuntimeSource n 1 1 port).tester κ (budget κ) D Cset Z draw ∧
        rtTgt.tester κ (budget κ) S Cset Z draw ∧
        Game.advantage (Computational.sampled (exec π D Cset Z) draw κ)
          (Computational.sampled (exec F S Cset Z) draw κ) ≤
          authGMWWordErr n (gmwCap n 1 1 C) κ := by
  intro port D π F SD S Z draw rtTgt
  have hD : (maliciousGMWWordExecCutSource n 1 1 port).Eligible port D :=
    maliciousGMWWordSource_eligible_dummy n 1 1
  have hZppt := mpScaleEnv_isPPT n port (mhProbe n)
  have hZcost := mpScaleEnv_hasPolyCost n port (mhProbe n)
  have hZ : (maliciousGMWWordExecCutSource n 1 1 port).Tests (sfePartyPort n 1 1) port D Cset Z :=
    ⟨hZppt, hZcost⟩
  have wD := maliciousGMWWord_execCut_dummy_witness_of_syncBarrier n 1 1 C
  have wA := maliciousGMWWord_execCut_admissible_witness_of_syncBarrier n 1 1 C port hD
  have wC := maliciousGMWWord_execCut_concreteWitness_of_syncBarrier n 1 1 C port hD
  obtain ⟨budget, hbp, hble, hbrun⟩ := Computational.exists_polyRuntimeSchedule hZppt
    MaliciousGMW2OfBitOTTests.unaryDraw_isPPT (fun _ => 0) (.const 0)
  refine ⟨hD, hZ,
    execCap_maliciousGMWWordProtocol_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset Z hZcost,
    wD.carry Cset Z hZ, wA.carry Cset Z hZ,
    wD.isPPT_ideal_exec rfl (fun h => h.2) (WordPort.computable_partyIndex (sfeInputPort 1 1))
      (fsfe_circuitFunctionality_isPPT_of_fixedFinite n 1 1 C).toProtocol hZ,
    isPPT_ideal_exec_maliciousGMWWord_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset hZppt
      hZcost,
    isPPT_real_exec_maliciousGMWWord_of_cost n 1 1 C hD.1 hD.2.requestCostBounded Cset hZppt
      hZcost,
    wD.close Cset Z hZ draw MaliciousGMW2OfBitOTTests.unaryDraw_isPPT,
    budget, hbp, fun κ => ?_⟩
  have ht : (maliciousGMWWordExecCutRuntimeSource n 1 1 port).tester κ (budget κ) D Cset Z draw :=
    ⟨hZcost, hble κ, hbrun κ⟩
  exact ⟨ht, wC.carry κ (budget κ) Cset Z draw ht, wC.bound κ (budget κ) Cset Z draw ht⟩

-- Single-party boundary `n = 1` (`pairCount 1 = 0`, zero concrete error for every `C₁set`).
private example (C₁set : Finset (Fin 1)) :
    let C₁ := idBitCircuit 1
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    let Z₁ : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (MPRealQ 1) (MPRealR 1) := mpScaleEnv 1 (mhProbe 1)
    pairCount 1 = 0 ∧
    IsPPT encBool (fun κ z =>
      exec (maliciousGMWWordProtocol 1 1 1 C₁) (dummyAdversary 1 _ _) C₁set Z₁ κ z) ∧
    IsPPT encBool (fun κ z =>
      exec (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol
        (maliciousGMWWordDummySim 1 1 1 C₁) C₁set Z₁ κ z) ∧
    ∀ κ, Game.advantage
      (Computational.sampled (exec (maliciousGMWWordProtocol 1 1 1 C₁)
        (dummyAdversary 1 _ _) C₁set Z₁) draw κ)
      (Computational.sampled (exec (fsfe (MPC.circuitFunctionality 1 1 1 C₁)).toProtocol
        (mpCompSim C₁ (dummyAdversary 1 _ _)) C₁set Z₁) draw κ) = 0 := by
  intro C₁ draw Z₁
  obtain ⟨_, _, _, _, _, hID, _, hR, _, _, _, hrt1⟩ := positive_dummy_scaling 1 C₁ C₁set
  exact ⟨rfl, hR, hID, fun κ => le_antisymm ((hrt1 κ).2.2.trans_eq (by simp [authGMWWordErr]))
    zero_le⟩

-- Three-party instantiation on `threePartyAndOrCircuit` across empty, single, dishonest-majority
-- `{0, 2}`, and full corruption, with `0 < err < 2⁻¹` at `κ = 12`.
private example :
    let C₃ := threePartyAndOrCircuit
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    let Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (MPRealQ 3) (MPRealR 3) := mpScaleEnv 3 (mhProbe 3)
    (0 < authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 ∧ authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 < 2⁻¹) ∧
    ∀ Cset ∈ ([∅, {0}, {0, 2}, Finset.univ] : List (Finset (Fin 3))),
      IsPPT encBool (fun κ z =>
        exec (maliciousGMWWordProtocol 3 1 1 C₃) (dummyAdversary 3 _ _) Cset Z₃ κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
          (mpCompSim C₃ (dummyAdversary 3 _ _)) Cset Z₃ κ z) ∧
      Game.advantage
        (Computational.sampled (exec (maliciousGMWWordProtocol 3 1 1 C₃)
          (dummyAdversary 3 _ _) Cset Z₃) draw 12)
        (Computational.sampled (exec (fsfe (MPC.circuitFunctionality 3 1 1 C₃)).toProtocol
          (mpCompSim C₃ (dummyAdversary 3 _ _)) Cset Z₃) draw 12) < 2⁻¹ := by
  intro C₃ draw Z₃
  have hcap3 : gmwCapVal 3 1 1 C₃ = 17 := by
    rw [gmwCapVal_eq, gmwOutBase_eq]
    rfl
  have herr3 : 0 < authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 ∧
      authGMWWordErr 3 (gmwCap 3 1 1 C₃) 12 < 2⁻¹ := by
    norm_num [authGMWWordErr, gmwCap, hcap3]
  refine ⟨herr3, fun Cset _ => ?_⟩
  obtain ⟨_, _, _, _, _, _, hI, hR, _, _, _, hrt3⟩ := positive_dummy_scaling 3 C₃ Cset
  exact ⟨hR, hI, (hrt3 12).2.2.trans_lt herr3.2⟩

-- Unboundedness of `mpScaleEnv` and `mpBitsScaleEnv` request cost in both `κ` and `z.length`.
private example (B : ℕ) :
    let port3 := maliciousGMWWordRealNetPort 3 1 1
    let Z₃ : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (MPRealQ 3) (MPRealR 3) := mpScaleEnv 3 (mhProbe 3)
    ¬ OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 3 1 1) port3).requestCost
        (Z₃ (B + 1) []) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 3 1 1) port3).requestCost
        (Z₃ 0 (List.replicate (B + 1) true)) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 3 1 1) mpBitsPort).requestCost
        (mpBitsScaleEnv 3 B []) B ∧
    ¬ OracleComp.IsCostBounded (WordInterface.exec (sfePartyPort 3 1 1) mpBitsPort).requestCost
        (mpBitsScaleEnv 3 0 (List.replicate B true)) B := by
  intro port3 Z₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hle := le_of_mpPoll_isCostBounded port3 _ (B + 1) B
      (by simpa only [Z₃, mpScaleEnv, List.length_nil, Nat.add_zero] using h)
    omega
  · intro h
    have hle := le_of_mpPoll_isCostBounded port3 _ (B + 1) B
      (by simpa only [Z₃, mpScaleEnv, List.length_replicate, Nat.zero_add] using h)
    omega
  · intro h
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
      mpBitsPort, MaliciousGMW2OfBitOTExecCutTests.bitsPort, Sum.elim_inr, List.nil_append,
      encBits_apply, List.length_replicate] at h1
    omega
  · intro h
    have h1 := (OracleComp.IsCostBounded.liftBind_iff.mp h).1
    simp only [WordInterface.exec, WordInterface.requestCost, WordInterface.sum, WordInterface.net,
      mpBitsPort, MaliciousGMW2OfBitOTExecCutTests.bitsPort, Sum.elim_inr, List.replicate_zero,
      List.append_nil, encBits_apply, List.length_replicate] at h1
    omega

/-! ### Non-steady adversary, non-PPT environment, and steady non-dummy checks -/

/-- Shared check that `mpSaveReplyAdv n` fails `SteadyAdversaryAdmissible` and both source
eligibility predicates, yet satisfies both steadiness-free `ExecCap` theorems (including on an
arbitrary `g : ℕ → Bool` environment without `Environment.IsPPT`) and both closed `IsPPT` output
laws (plus transfer to left-associated `compSim (maliciousGMWWordDummySim ...) A`) on
`mpBitsScaleEnv n`. -/
private theorem nonsteady_and_doubling_check (n : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (Cset : Finset (Fin n)) (g : ℕ → Bool) :
    let π := maliciousGMWWordProtocol n 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let A := mpSaveReplyAdv n
    let D2 := mpDoublingAdv n
    let Z := mpBitsScaleEnv n
    let Zg : Environment n (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool) := fun κ _ => pure (g κ)
    let src := maliciousGMWWordExecCutSource n 1 1 mpBitsPort
    ¬ SteadyAdversaryAdmissible (maliciousGMWWordRealNetPort n 1 1) mpBitsPort A ∧
    ¬ src.Eligible mpBitsPort A ∧
    ¬ (maliciousGMWWordExecCutRuntimeSource n 1 1 mpBitsPort).adversary A ∧
    Computational.ExecCap (sfePartyPort n 1 1) (sfeBackPort n) mpBitsPort F
      (mpCompSim C A) Cset Z ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordNetPort n) mpBitsPort π A Cset Z ∧
    Computational.ExecCap (sfePartyPort n 1 1) (sfeBackPort n) mpBitsPort F
      (mpCompSim C A) Cset Zg ∧
    Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordNetPort n) mpBitsPort π A Cset Zg ∧
    IsPPT encBool (fun κ z => exec F (mpCompSim C A) Cset Z κ z) ∧
    IsPPT encBool (fun κ z =>
      exec F (compSim (maliciousGMWWordDummySim n 1 1 C) A) Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π A Cset Z κ z) ∧
    (maliciousGMWAuthExecCutTarget n 1 1 C mpBitsPort).Tests (sfePartyPort n 1 1) mpBitsPort
      (mpCompSim C D2) Cset Z ∧
    IsPPT encBool (fun κ z => exec F (mpCompSim C D2) Cset Z κ z) ∧
    IsPPT encBool (fun κ z => exec π D2 Cset Z κ z) := by
  intro π F A D2 Z Zg src
  have hns := not_steady_mpSaveReplyAdv n
  have hA := mpSaveReplyAdv_isPPT n
  have hcA := mpSaveReplyAdv_costBounded n
  have hZ := mpBitsScaleEnv_isPPT n
  have hcZ := mpBitsScaleEnv_hasPolyCost n
  have hcZg : HasPolyRequestCost (sfePartyPort n 1 1) mpBitsPort Zg :=
    ⟨fun _ => 0, .const 0, fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hI := isPPT_ideal_exec_maliciousGMWWord_of_cost n 1 1 C hA hcA Cset hZ hcZ
  have hD2 := mpDoublingAdv_eligible n
  have wD2 := maliciousGMWWord_execCut_admissible_witness_of_syncBarrier n 1 1 C mpBitsPort hD2
  exact ⟨hns, fun h => hns h.2, fun h => hns h.2,
    execCap_maliciousGMWWordSim_compSim_of_cost n 1 1 C hA hcA Cset Z hcZ,
    execCap_maliciousGMWWordProtocol_of_cost n 1 1 C hA hcA Cset Z hcZ,
    execCap_maliciousGMWWordSim_compSim_of_cost n 1 1 C hA hcA Cset Zg hcZg,
    execCap_maliciousGMWWordProtocol_of_cost n 1 1 C hA hcA Cset Zg hcZg,
    hI, hI.congr fun κ z => by
      simp only [F, A, Z, maliciousGMWWordDummySim, exec_compSim, absorbAdversary_compSim],
    isPPT_real_exec_maliciousGMWWord_of_cost n 1 1 C hA hcA Cset hZ hcZ,
    wD2.carry Cset Z ⟨hZ, hcZ⟩,
    isPPT_ideal_exec_maliciousGMWWord_of_cost n 1 1 C hD2.1 hD2.2.requestCostBounded Cset hZ hcZ,
    isPPT_real_exec_maliciousGMWWord_of_cost n 1 1 C hD2.1 hD2.2.requestCostBounded Cset hZ hcZ⟩

-- Instantiate `nonsteady_and_doubling_check` at `n = 1` (including arbitrary-predicate `Zg`).
private example (C₁ : Finset (Fin 1)) (g : ℕ → Bool) :
    let F₁ := (fsfe (MPC.circuitFunctionality 1 1 1 (idBitCircuit 1))).toProtocol
    let π₁ := maliciousGMWWordProtocol 1 1 1 (idBitCircuit 1)
    let Zg : Environment 1 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool) := fun κ _ => pure (g κ)
    ¬ (maliciousGMWWordExecCutSource 1 1 1 mpBitsPort).Eligible mpBitsPort (mpSaveReplyAdv 1) ∧
    ¬ (maliciousGMWWordExecCutRuntimeSource 1 1 1 mpBitsPort).adversary (mpSaveReplyAdv 1) ∧
    Computational.ExecCap (sfePartyPort 1 1 1) (sfeBackPort 1) mpBitsPort F₁
      (mpCompSim (idBitCircuit 1) (mpSaveReplyAdv 1)) C₁ Zg ∧
    IsPPT encBool (fun κ z =>
      exec F₁ (mpCompSim (idBitCircuit 1) (mpSaveReplyAdv 1)) C₁ (mpBitsScaleEnv 1) κ z) ∧
    IsPPT encBool (fun κ z => exec π₁ (mpSaveReplyAdv 1) C₁ (mpBitsScaleEnv 1) κ z) := by
  obtain ⟨_, hne, hnrt, _, _, hcapIg, _, hI, _, hR, _, _, _⟩ :=
    nonsteady_and_doubling_check 1 (idBitCircuit 1) C₁ g
  exact ⟨hne, hnrt, hcapIg, hI, hR⟩

-- Instantiate `nonsteady_and_doubling_check` at `n = 3` (including left-associated transfer and
-- `mpDoublingAdv 3` on `mpBitsScaleEnv 3`).
private example (C₃ : Finset (Fin 3)) (g : ℕ → Bool) :
    let C := threePartyAndOrCircuit
    let F₃ := (fsfe (MPC.circuitFunctionality 3 1 1 C)).toProtocol
    let π₃ := maliciousGMWWordProtocol 3 1 1 C
    let Zg : Environment 3 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (List Bool) (List Bool) := fun κ _ => pure (g κ)
    ¬ (maliciousGMWWordExecCutSource 3 1 1 mpBitsPort).Eligible mpBitsPort (mpSaveReplyAdv 3) ∧
    Computational.ExecCap (sfePartyPort 3 1 1) (maliciousGMWWordNetPort 3) mpBitsPort π₃
      (mpSaveReplyAdv 3) C₃ Zg ∧
    IsPPT encBool (fun κ z =>
      exec F₃ (mpCompSim C (mpSaveReplyAdv 3)) C₃ (mpBitsScaleEnv 3) κ z) ∧
    IsPPT encBool (fun κ z =>
      exec F₃ (compSim (maliciousGMWWordDummySim 3 1 1 C) (mpSaveReplyAdv 3))
        C₃ (mpBitsScaleEnv 3) κ z) ∧
    (maliciousGMWAuthExecCutTarget 3 1 1 C mpBitsPort).Tests (sfePartyPort 3 1 1) mpBitsPort
      (mpCompSim C (mpDoublingAdv 3)) C₃ (mpBitsScaleEnv 3) ∧
    IsPPT encBool (fun κ z => exec π₃ (mpDoublingAdv 3) C₃ (mpBitsScaleEnv 3) κ z) := by
  obtain ⟨_, hne, _, _, _, _, hcapRg, hI, hIL, _, hD2T, _, hD2R⟩ :=
    nonsteady_and_doubling_check 3 threePartyAndOrCircuit C₃ g
  exact ⟨hne, hcapRg, hI, hIL, hD2T, hD2R⟩

-- Verify `mpSaveReplyAdv 2` against reused `MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv` on
-- `andCircuit`.
private example (C₂ : Finset (Fin 2)) :
    ¬ SteadyAdversaryAdmissible (maliciousGMWWordRealNetPort 2 1 1) mpBitsPort (mpSaveReplyAdv 2) ∧
    IsPPT encBool (fun κ z => exec (maliciousGMWWordProtocol 2 1 1 andCircuit)
      (mpSaveReplyAdv 2) C₂ MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv κ z) ∧
    IsPPT encBool (fun κ z => exec MaliciousGMW2OfBitOTTests.andSFE
      (mpCompSim andCircuit (mpSaveReplyAdv 2)) C₂
      MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv κ z) :=
  ⟨not_steady_mpSaveReplyAdv 2,
    isPPT_real_exec_maliciousGMWWord_of_cost 2 1 1 andCircuit (mpSaveReplyAdv_isPPT 2)
      (mpSaveReplyAdv_costBounded 2) C₂ MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv_isPPT
      MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv_hasPolyCost,
    isPPT_ideal_exec_maliciousGMWWord_of_cost 2 1 1 andCircuit (mpSaveReplyAdv_isPPT 2)
      (mpSaveReplyAdv_costBounded 2) C₂ MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv_isPPT
      MaliciousGMW2OfBitOTExecCutTests.bitsPollEnv_hasPolyCost⟩

/-! ### `#10521` echo-doubling separation and broken-endpoint refutations -/

/-- Shared `#10521` echo-doubling separation at any `n ≥ 1`, circuit `C`, and static corruption set
`Cset`: uncapped asymptotic and `RuntimeBudget` profiles accept `(mpDoublingAdv n, mpFeedbackEnv n)`
while `maliciousGMWAuthExecCutTarget`, `maliciousGMWWordExecCutSource`, and
`maliciousGMWWordExecCutRuntimeSource` reject it. -/
private theorem echo_doubling_separation (n : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * 1) (n * 1)) (Cset : Finset (Fin n)) :
    let π := maliciousGMWWordProtocol n 1 1 C
    let F := (fsfe (MPC.circuitFunctionality n 1 1 C)).toProtocol
    let A := mpDoublingAdv n
    let S := mpCompSim C A
    let Z := mpFeedbackEnv n
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    let uSrc := maliciousGMWWordSource n 1 1 mpBitsPort
    let cSrc := maliciousGMWWordExecCutSource n 1 1 mpBitsPort
    let uTgt := maliciousGMWAuthTarget n 1 1 (List Bool) (List Bool)
    let cTgt := maliciousGMWAuthExecCutTarget n 1 1 C mpBitsPort
    let cRtTgt := Computational.ConcreteProfile.ofRuntime (sfePartyPort n 1 1) mpBitsPort
      cTgt (fun _ => 0)
    cSrc.Eligible mpBitsPort A ∧
    uSrc.Tests (sfePartyPort n 1 1) mpBitsPort A Cset Z ∧
    Computational.Witness (sfePartyPort n 1 1) mpBitsPort uSrc uTgt π F A S ∧
    uTgt.Tests (sfePartyPort n 1 1) mpBitsPort S Cset Z ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (maliciousGMWWordNetPort n) mpBitsPort π A Cset Z ∧
    ¬ Computational.ExecCap (sfePartyPort n 1 1) (sfeBackPort n) mpBitsPort F S Cset Z ∧
    ¬ cTgt.Tests (sfePartyPort n 1 1) mpBitsPort S Cset Z ∧
    ¬ cSrc.Tests (sfePartyPort n 1 1) mpBitsPort A Cset Z ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort n 1 1) mpBitsPort uSrc cTgt π F A S) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (maliciousGMWWordRuntimeSource n 1 1 mpBitsPort).tester κ (budget κ) A Cset Z draw ∧
        ¬ (maliciousGMWWordExecCutRuntimeSource n 1 1 mpBitsPort).tester κ (budget κ) A Cset Z
          draw ∧
        ¬ cRtTgt.tester κ (budget κ) S Cset Z draw := by
  intro π F A S Z draw uSrc cSrc uTgt cTgt cRtTgt
  have hA := mpDoublingAdv_eligible n
  have hZ := mpFeedbackEnv_isPPT n
  have hnoReal := not_adversaryCap_mpFeedbackEnv (net := maliciousGMWWordRealNetPort n 1 1)
    (S := A) Cset fun _ _ s => ⟨s, rfl⟩
  have hnoIdeal : ¬ Computational.AdversaryCap (sfePartyPort n 1 1) (gmwAuthIdealNetPort n 1 1)
      mpBitsPort S Cset Z :=
    not_adversaryCap_mpFeedbackEnv Cset fun _ _ s => ⟨s, by
      simp only [S, mpCompSim, A, compSim, Machine.comp, mpDoublingAdv, StateT.run,
        Machine.runFrom_pure, map_pure]
      rfl⟩
  have hrejTgt : ¬ cTgt.Tests (sfePartyPort n 1 1) mpBitsPort S Cset Z := fun h => hnoIdeal h.2.1
  have hrejSrc : ¬ cSrc.Tests (sfePartyPort n 1 1) mpBitsPort A Cset Z := fun h =>
    hrejTgt ((maliciousGMWWord_execCut_admissible_witness_of_syncBarrier n 1 1 C mpBitsPort
      hA).carry Cset Z h)
  obtain ⟨budget, hbp, hble, hbrun⟩ := Computational.exists_polyRuntimeSchedule hZ
    MaliciousGMW2OfBitOTTests.unaryDraw_isPPT (fun _ => 0) (.const 0)
  exact ⟨hA, ⟨hZ, trivial⟩, maliciousGMWWordWitness_of_syncBarrier n 1 1 C mpBitsPort hA,
    ⟨hZ, trivial⟩, fun h => hnoReal h.1, fun h => hnoIdeal h.1, hrejTgt, hrejSrc,
    fun ⟨w⟩ => hrejTgt (w.carry Cset Z ⟨hZ, trivial⟩),
    budget, hbp, fun κ => ⟨⟨trivial, hble κ, hbrun κ⟩, fun h => hrejSrc ⟨hZ, h.1⟩,
      fun h => hnoIdeal h.1.1⟩⟩

-- Instantiate echo-doubling separation at `n = 1`.
private example (C₁ : Finset (Fin 1)) :
    let C := idBitCircuit 1
    let A := mpDoublingAdv 1
    let S := mpCompSim C A
    let Z := mpFeedbackEnv 1
    let uSrc := maliciousGMWWordSource 1 1 1 mpBitsPort
    let cTgt := maliciousGMWAuthExecCutTarget 1 1 1 C mpBitsPort
    uSrc.Tests (sfePartyPort 1 1 1) mpBitsPort A C₁ Z ∧
    ¬ cTgt.Tests (sfePartyPort 1 1 1) mpBitsPort S C₁ Z ∧
    ¬ (maliciousGMWWordExecCutSource 1 1 1 mpBitsPort).Tests (sfePartyPort 1 1 1) mpBitsPort
        A C₁ Z ∧
    ¬ Nonempty (Computational.Witness (sfePartyPort 1 1 1) mpBitsPort uSrc cTgt
        (maliciousGMWWordProtocol 1 1 1 C)
        (fsfe (MPC.circuitFunctionality 1 1 1 C)).toProtocol A S) := by
  obtain ⟨_, huT, _, _, _, _, hnoTgt, hnoSrc, hnoW, _⟩ :=
    echo_doubling_separation 1 (idBitCircuit 1) C₁
  exact ⟨huT, hnoTgt, hnoSrc, hnoW⟩

-- Instantiate echo-doubling separation at `n = 3` (including `RuntimeBudget` separation) and at
-- `n = 2` via the reused `MaliciousGMW2OfBitOTExecCutTests.feedbackEnv`.
private example (C₂ : Finset (Fin 2)) (C₃ : Finset (Fin 3)) :
    let C := threePartyAndOrCircuit
    let A₃ := mpDoublingAdv 3
    let S₃ := mpCompSim C A₃
    let Z₃ := mpFeedbackEnv 3
    let draw := MaliciousGMW2OfBitOTTests.unaryDraw
    ¬ (maliciousGMWWordExecCutSource 3 1 1 mpBitsPort).Tests (sfePartyPort 3 1 1) mpBitsPort
        A₃ C₃ Z₃ ∧
    ¬ (maliciousGMWAuthExecCutTarget 3 1 1 C mpBitsPort).Tests (sfePartyPort 3 1 1) mpBitsPort
        S₃ C₃ Z₃ ∧
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ κ, (maliciousGMWWordRuntimeSource 3 1 1 mpBitsPort).tester κ (budget κ) A₃ C₃ Z₃ draw ∧
        ¬ (maliciousGMWWordExecCutRuntimeSource 3 1 1 mpBitsPort).tester κ (budget κ)
          A₃ C₃ Z₃ draw) ∧
    ¬ (maliciousGMWAuthExecCutTarget 2 1 1 andCircuit mpBitsPort).Tests (sfePartyPort 2 1 1)
        mpBitsPort (mpCompSim andCircuit (mpDoublingAdv 2)) C₂
        MaliciousGMW2OfBitOTExecCutTests.feedbackEnv := by
  obtain ⟨_, _, _, _, _, _, hnoTgt, hnoSrc, _, budget, hbp, hrt⟩ :=
    echo_doubling_separation 3 threePartyAndOrCircuit C₃
  exact ⟨hnoSrc, hnoTgt, ⟨budget, hbp, fun κ => ⟨(hrt κ).1, (hrt κ).2.1⟩⟩,
    fun h => MaliciousGMW2OfBitOTExecCutTests.not_adversaryCap_feedbackEnv C₂
      (fun _ _ s => ⟨s, by
        simp only [mpCompSim, compSim, Machine.comp, mpDoublingAdv, StateT.run,
          Machine.runFrom_pure, map_pure]
        rfl⟩) h.2.1⟩

-- Broken-endpoint `¬ EmulatesOn` and `¬ ConcreteEmulates` (for every error `< 1`) at `n = 2`
-- against `MaliciousGMW2OfBitOTTests.eager`.
private example :
    let port2 := maliciousGMWWordRealNetPort 2 1 1
    let src2 := maliciousGMWWordExecCutSource 2 1 1 port2
    let tgt2 := maliciousGMWAuthExecCutTarget 2 1 1 andCircuit port2
    let rtSrc2 := maliciousGMWWordExecCutRuntimeSource 2 1 1 port2
    let rtTgt2 := Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 1 1) port2 tgt2
      (fun _ => 0)
    let bad := MaliciousGMW2OfBitOTTests.eager (NQ := Unit ⊕ AuthGMWRealQ 2)
      (NR := Unit ⊕ AuthGMWRealR 2) (.inl ())
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port2 src2 tgt2
        bad MaliciousGMW2OfBitOTTests.andSFE ∧
    ¬ Computational.EmulatesOn (sfePartyPort 2 1 1) port2 src2 tgt2
        (maliciousGMWWordProtocol 2 1 1 andCircuit) (MaliciousGMW2OfBitOTTests.eager .ack) ∧
    ∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
      ∀ (Φ : ℕ → Computational.RuntimeBudget → Computational.RuntimeBudget)
        (ε : ℕ → Computational.RuntimeBudget → ℝ≥0) (κ : ℕ), ε κ (budget κ) < 1 →
        ¬ Computational.ConcreteEmulates rtSrc2 rtTgt2 bad
          MaliciousGMW2OfBitOTTests.andSFE Φ ε := by
  intro port2 src2 tgt2 rtSrc2 rtTgt2 bad
  let D : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
    (Unit ⊕ AuthGMWRealQ 2) (Unit ⊕ AuthGMWRealR 2) (MPRealQ 2) (MPRealR 2) :=
    dummyAdversary 2 _ _
  have hD : src2.Eligible port2 D := maliciousGMWWordSource_eligible_dummy 2 1 1
  have _ := MaliciousGMW2OfBitOTExecCutTests.computable_sfeInput_query
    (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) 0
  have hPollCost : HasPolyRequestCost (sfePartyPort 2 1 1) port2
      MaliciousGMW2OfBitOTTests.pollEnv :=
    ⟨fun p =>
        ((sfePartyPort 2 1 1).query ((0 : Fin 2), .input fun _ => p.2.headD false)).length + 1 +
        ((((sfePartyPort 2 1 1).query ((0 : Fin 2), .query)).length + 1) + 0),
      by realize_ppt, fun _ _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0⟩
  have hPollPPT := MaliciousGMW2OfBitOTTests.pollEnv_isPPT port2
  have hPoll : src2.Tests (sfePartyPort 2 1 1) port2 D ∅ MaliciousGMW2OfBitOTTests.pollEnv :=
    ⟨hPollPPT, hPollCost⟩
  have hcl := (maliciousGMWWord_execCut_dummy_witness_of_syncBarrier 2 1 1 andCircuit).close
    ∅ MaliciousGMW2OfBitOTTests.pollEnv hPoll
  obtain ⟨budget, hbp, hble, hbrun⟩ := Computational.exists_polyRuntimeSchedule hPollPPT
    MaliciousGMW2OfBitOTTests.unaryDraw_isPPT (fun _ => 0) (.const 0)
  refine ⟨fun h => by
      obtain ⟨S', w⟩ := h D hD
      exact MaliciousGMW2OfBitOTTests.not_close_of_eval
        (MaliciousGMW2OfBitOTTests.exec_eager_pollEnv _ D)
        (MaliciousGMW2OfBitOTTests.exec_andSFE_pollEnv S') (w.close ∅ _ hPoll),
    fun h => by
      obtain ⟨S', w⟩ := h D hD
      exact MaliciousGMW2OfBitOTTests.not_close_of_eval
        (MaliciousGMW2OfBitOTTests.exec_eager_pollEnv _ S')
        (MaliciousGMW2OfBitOTTests.exec_andSFE_pollEnv _)
        ((w.close ∅ _ hPoll).symm.trans hcl),
    budget, hbp, fun Φ ε κ hlt hce => ?_⟩
  obtain ⟨S', w⟩ := hce D hD
  refine Computational.ConcreteWitness.not_of_lt (p := rtSrc2) κ (budget κ) ∅
    MaliciousGMW2OfBitOTTests.pollEnv MaliciousGMW2OfBitOTTests.unaryDraw
    ⟨hPollCost, hble κ, hbrun κ⟩ ?_ w
  simpa [bad, Computational.sampled, MaliciousGMW2OfBitOTTests.unaryDraw,
    MaliciousGMW2OfBitOTTests.exec_eager_pollEnv,
    MaliciousGMW2OfBitOTTests.exec_andSFE_pollEnv, Game.advantage_pure_false,
    Game.succProbability] using hlt

end CslibFrontierTests.Crypto.MaliciousGMWWordExecCutTests

/-!
## Uniform circuit-family two-party malicious GMW over homomorphic commitments and string OT

External checks (`#1212`, `#5285`, `#10521`) for `maliciousGMW2CircuitFamilyProtocolOfHCom2` on the
growing circuit family `bitwiseAndOrFamily`, whose `κ`-th member takes `κ + 1` bits from each party
and returns their bitwise AND to party `0` and their bitwise OR to party `1`:

* strict-PPT certificates and both uncapped emulation forms, with the interactive environment
  `scaleEnv` sending `κ`-dependent messages on all interfaces and the growing sampler `1 ^ κ`, for
  every static corruption set;
* a numeric `0 < err < 1` check at `κ = 80`, a polynomial `RuntimeBudget` schedule for the same
  test, and the tighter bound at `Cset = ∅` and `Cset = {0, 1}`;
* the execution-capped target: both `ExecCap` statements, emulation, and both closed-execution
  strict-PPT laws;
* separations: `¬ EmulatesOn` for a protocol releasing an output before any input has arrived, and
  an eligible doubling adversary whose feedback environment is admitted by the uncapped source and
  target but rejected by the execution-capped ones.
-/

namespace CslibFrontierTests.Crypto.MaliciousGMW2CircuitFamilyOfHCom2Tests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Probability Turing.MultiTapeTM
open FSFECircuitFamilyTests (bitwiseAndOrFamily computable_succ_unary
  computable_bitwiseAndOrFamily_code)
open MaliciousGMW2OfBitOTTests (unaryDraw unaryDraw_isPPT)
open MaliciousGMW2OfBitOTExecCutTests (bitsPort)
open scoped NNReal

private abbrev width (κ : ℕ) : ℕ := κ + 1

private noncomputable abbrev realPort := maliciousGMW2CircuitFamilyOfHCom2RealNetPort

private abbrev RealQ := RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ

private abbrev RealR :=
  RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR

private abbrev proto := maliciousGMW2CircuitFamilyProtocolOfHCom2 width width bitwiseAndOrFamily

private abbrev sim := maliciousGMW2CircuitFamilyDummySimOfHCom2 width width bitwiseAndOrFamily

private abbrev andOrSFE := (fsfeCircuitFamily 2 width width bitwiseAndOrFamily).toProtocol

private abbrev dummy : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR RealQ RealR :=
  dummyAdversary 2 _ _

/-! ### Growing interactive environment -/

/-- Submits `κ + 1`-bit inputs for both parties (the first bit of party `0`'s input is read from the
auxiliary input), sends `msg κ` to the adversary, and polls party `1`. -/
private def scaleEnv {Q R : Type} (msg : ℕ → Q) :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((0 : Fin 2), .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((1 : Fin 2), .input (true :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr (msg κ))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl ((1 : Fin 2), .query))
  pure (o.isSome || z.headD false)

private theorem computable_partyInput {α : Type} {enc : α ↪ List Bool} {b : α → Bool} {κ : α → ℕ}
    (hb : ComputableInPolyTime b enc encBool) (hκ : ComputableInPolyTime κ enc encUnary)
    (i : Fin 2) :
    ComputableInPolyTime (fun a => (sfeFamilyPartyPort 2).query
      (i, .input (b a :: List.replicate (κ a) true))) enc encBits := by
  have hval : ComputableInPolyTime (fun a => b a :: List.replicate (κ a) true) enc encBits :=
    (hb.encoding_comp.bitsAppend hκ.encoding_comp).of_enc_eq fun _ => rfl
  have h : ComputableInPolyTime (fun a => SFEInput.input (b a :: List.replicate (κ a) true)) enc
      sfeFamilyInputPort.query :=
    ((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod h).encoding_comp

private theorem scaleEnv_isPPT {Q R : Type} {control : WordPort Q R} {msg : ℕ → Q}
    (hmsg : ComputableInPolyTime (fun κ => control.query (msg κ)) encUnary encBits) :
    (scaleEnv msg).IsPPT (sfeFamilyPartyPort 2) control := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_partyInput hb hκ 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_partyInput (.const true) hκ 1) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ()) (hmsg.comp hκ) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((1 : Fin 2), .query))) hlim
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun p : EnvParam × List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode p.2).isSome || p.1.aux.headD false)
      (encProd encEnvParam encBits) encBool := by
    realize_ppt
  exact (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.bind_with
    (second := fun e u => pure (((sfeFamilyPartyPort 2).replyDecoder.decode u).isSome ||
      e.aux.headD false)) hfin.isOraclePPTOn)))).congr fun e _ o t => by
    apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
    simp only [scaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
      bind_map_left]
    rfl

private theorem scaleEnv_hasPolyRequestCost {Q R : Type} {control : WordPort Q R} {msg : ℕ → Q}
    (hmsg : ComputableInPolyTime (fun κ => control.query (msg κ)) encUnary encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort 2) control (scaleEnv msg) := by
  have hκ := ComputableInPolyTime.fst encUnary encBits
  have _ := computable_partyInput (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) hκ 0
  have _ := computable_partyInput (.const true) hκ 1
  have _ := hmsg.comp hκ
  exact ⟨fun p => ((sfeFamilyPartyPort 2).query
        ((0 : Fin 2), .input (p.2.headD false :: List.replicate p.1 true))).length + 1 +
      (((sfeFamilyPartyPort 2).query
        ((1 : Fin 2), .input (true :: List.replicate p.1 true))).length + 1 +
      ((control.query (msg p.1)).length + 1 +
      (((sfeFamilyPartyPort 2).query ((1 : Fin 2), .query)).length + 1 + 0))), by realize_ppt,
    fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

/-- A `κ + 1`-bit input for party `1`, submitted on the network interface. -/
private def realMsg (κ : ℕ) : RealQ :=
  .inl ((1 : Fin 2), .input (true :: List.replicate κ true))

private theorem computable_realMsg :
    ComputableInPolyTime (fun κ => realPort.query (realMsg κ)) encUnary encBits :=
  (ComputableInPolyTime.bitsCons (.const false)
    (computable_partyInput (.const true) .id' 1)).of_enc_eq fun _ => rfl

/-! ### Uncapped emulation and concrete error -/

-- Certificates, both uncapped emulation forms, and a negligible sampled advantage for every
-- corruption set.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    proto.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort ∧
      sim.IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      (compSim sim dummy).IsPPT (sfeFamilyIdealNetPort 2) realPort ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHCom2Source control) (maliciousGMWCircuitFamilyTarget 2 Q R)
        proto andOrSFE ∧
      Computational.ConcreteEmulates (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource control)
        (maliciousGMWCircuitFamilyRuntimeTarget 2 control) proto andOrSFE (fun _ b => b)
        (fun κ _ => maliciousGMW2CircuitFamilyOfHCom2Err width width bitwiseAndOrFamily κ) ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy Cset (scaleEnv realMsg)) unaryDraw κ)
        (Computational.sampled (exec andOrSFE sim Cset (scaleEnv realMsg)) unaryDraw κ)) :=
  have hw := computable_succ_unary
  have hC := computable_bitwiseAndOrFamily_code
  ⟨maliciousGMW2CircuitFamilyProtocolOfHCom2_isPPT _ hw hC,
    maliciousGMW2CircuitFamilyDummySimOfHCom2_isPPT _ hw hC,
    isPPT_compSim_maliciousGMW2CircuitFamilySimOfHCom2 _ hw hC
      maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy.2,
    maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_of_syncBarrier _ hw hC control,
    maliciousGMW2CircuitFamilyOfHCom2_concreteEmulates_of_syncBarrier bitwiseAndOrFamily hw hC
      control,
    (maliciousGMW2CircuitFamilyOfHCom2_dummy_witness_of_syncBarrier bitwiseAndOrFamily hw hC).close
      Cset _ ⟨scaleEnv_isPPT computable_realMsg, trivial⟩ unaryDraw unaryDraw_isPPT⟩

private theorem err_bitwiseAndOrFamily_bounds :
    0 < maliciousGMW2CircuitFamilyOfHCom2Err width width bitwiseAndOrFamily 80 ∧
      maliciousGMW2CircuitFamilyOfHCom2Err width width bitwiseAndOrFamily 80 < 1 := by
  have hcap : gmwCircuitFamilyCap 2 width width bitwiseAndOrFamily 80 = 974 := by
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    simp only [Circuit.code, List.length_ofFn, bitwiseAndOrFamily]
    rfl
  norm_num [maliciousGMW2CircuitFamilyOfHCom2Err, hComMulOfHCom2Err, authGMW2MulCap, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen, hcap]

-- The interactive test runs under one polynomial `RuntimeBudget` schedule. At `κ = 80` its sampled
-- advantage is below `1` for every corruption set, through the concrete witness and also through
-- the pointwise dummy bound.
private example (Cset : Finset (Fin 2)) (z : List Bool) :
    (∃ budget : ℕ → Computational.RuntimeBudget,
      Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource realPort).tester κ (budget κ) dummy
          Cset (scaleEnv realMsg) unaryDraw) ∧
      Game.advantage
        (Computational.sampled (exec proto dummy Cset (scaleEnv realMsg)) unaryDraw 80)
        (Computational.sampled (exec andOrSFE (compSim sim dummy) Cset (scaleEnv realMsg))
          unaryDraw 80) < 1 ∧
      advantage proto andOrSFE dummy sim Cset (scaleEnv realMsg) 80 z < 1 ∧
      Negligible (maliciousGMW2CircuitFamilyOfHCom2Err width width bitwiseAndOrFamily) := by
  have hw := computable_succ_unary
  have hC := computable_bitwiseAndOrFamily_code
  obtain ⟨budget, hpoly, hfloor, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (scaleEnv_isPPT computable_realMsg) unaryDraw_isPPT (fun _ => 0) (.const 0)
  have ht : ∀ κ, (maliciousGMW2CircuitFamilyOfHCom2RuntimeSource realPort).tester κ (budget κ)
      dummy Cset (scaleEnv realMsg) unaryDraw := fun κ => ⟨trivial, hfloor κ, hrun κ⟩
  exact ⟨⟨budget, hpoly, ht⟩,
    ((maliciousGMW2CircuitFamilyOfHCom2_concreteWitness_of_syncBarrier bitwiseAndOrFamily hw hC
      realPort maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy).bound 80 (budget 80) Cset _
        unaryDraw (ht 80)).trans_lt err_bitwiseAndOrFamily_bounds.2,
    (advantage_maliciousGMW2CircuitFamilyOfHCom2_dummy_le width width bitwiseAndOrFamily Cset _ 80
      z).trans_lt err_bitwiseAndOrFamily_bounds.2,
    negligible_maliciousGMW2CircuitFamilyOfHCom2Err _
      (polynomiallyBounded_gmwCircuitFamilyCap 2 hw hC)⟩

-- No call or runtime bound is needed at any corruption set, for arbitrary adversaries and
-- environments; the bound tightens to the committed-AND term when the parties share corruption
-- status.
private example {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR Q R)
    (Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) (z : List Bool) :
    let andErr (κ : ℕ) : ℝ≥0 := mulExtCap (authGMW2MulCap
      (gmwCircuitFamilyCap 2 width width bitwiseAndOrFamily)) κ * (2 : ℝ≥0)⁻¹ ^ κ
    (∀ Cset, advantage proto andOrSFE A (compSim sim A) Cset Z 80 z < 1) ∧
      ∀ κ, advantage proto andOrSFE A (compSim sim A) ∅ Z κ z ≤ andErr κ ∧
        advantage proto andOrSFE A (compSim sim A) {0, 1} Z κ z ≤ andErr κ :=
  ⟨fun Cset => (advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le width width
      bitwiseAndOrFamily A Cset Z 80 z).trans_lt err_bitwiseAndOrFamily_bounds.2,
    fun κ =>
      ⟨advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff _ _ _ A (by decide) Z κ z,
        advantage_maliciousGMW2CircuitFamilyOfHCom2_compSim_le_of_iff _ _ _ A (by decide) Z κ z⟩⟩

/-! ### Execution-capped emulation -/

-- Both `ExecCap` statements, both closed-execution strict-PPT laws, emulation at every control
-- port, and a negligible sampled advantage, for every corruption set.
private example (Cset : Finset (Fin 2)) {Q R : Type} (control : WordPort Q R) :
    let Z : Environment 2 _ _ RealQ RealR := scaleEnv realMsg
    Computational.ExecCap (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort
        realPort proto dummy Cset Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily realPort).Tests
        (sfeFamilyPartyPort 2) realPort sim Cset Z ∧
      IsPPT encBool (fun κ z => exec proto dummy Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim dummy) Cset Z κ z) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) control
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource control)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily control)
        proto andOrSFE ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy Cset Z) unaryDraw κ)
        (Computational.sampled (exec andOrSFE sim Cset Z) unaryDraw κ)) :=
  have hw := computable_succ_unary
  have hC := computable_bitwiseAndOrFamily_code
  have hD := maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy
  have hppt := scaleEnv_isPPT computable_realMsg
  have hcost := scaleEnv_hasPolyRequestCost computable_realMsg
  have w := maliciousGMW2CircuitFamilyOfHCom2_execCut_dummy_witness_of_syncBarrier
    bitwiseAndOrFamily hw hC
  ⟨execCap_maliciousGMW2CircuitFamilyProtocolOfHCom2_of_cost _ hw hC hD.1 hD.2.requestCostBounded
      Cset hcost,
    w.carry Cset _ ⟨hppt, hcost⟩,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost _ hw hC hD.1
      hD.2.requestCostBounded Cset hppt hcost,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost _ hw hC hD.1
      hD.2.requestCostBounded Cset hppt hcost,
    maliciousGMW2CircuitFamilyOfHCom2_emulatesOn_execCut_of_syncBarrier _ hw hC control,
    w.close Cset _ ⟨hppt, hcost⟩ unaryDraw unaryDraw_isPPT⟩

/-! ### Separation from a protocol that releases outputs early -/

/-- Broken protocol answering every party query with the output `1`, before any input arrives. -/
private def eager : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output [true]))
      | .inr _ => pure (.inl ()) }

/-- Polls party `0` once, before any input, and reports whether an output arrived. -/
private def earlyPoll {Q R : Type} :
    Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun _ _ =>
  ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl ((0 : Fin 2), .query)) >>= fun o =>
    pure o.isSome

private theorem earlyPoll_tests {Q R : Type} (control : WordPort Q R) :
    earlyPoll.IsPPT (sfeFamilyPartyPort 2) control ∧
      HasPolyRequestCost (sfeFamilyPartyPort 2) control earlyPoll := by
  let iE := WordInterface.exec (sfeFamilyPartyPort 2) control
  have hq := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const ((sfeFamilyPartyPort 2).query ((0 : Fin 2), .query)))
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by fun_prop)
  have _ := (sfeFamilyPartyPort 2).replyDecoder.computableInPolyTime
  have hfin : ComputableInPolyTime (fun w : List Bool =>
      ((sfeFamilyPartyPort 2).replyDecoder.decode w).isSome) encBits encBool := by realize_ppt
  refine ⟨(hq.map hfin).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_,
    fun _ => _, .const _, fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  simp only [earlyPoll, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    map_eq_bind_pure_comp]
  rfl

private theorem eval_run_earlyPoll {Q R σ : Type}
    (M : Machine OracleSpec.empty (execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R))
    (κ : ℕ) (z : List Bool) (b : Bool) {D : PMF σ} {mk : σ → M.State}
    (hinit : M.init.eval = D.map mk)
    (h : ∀ s, ∃ (o : Option (SFEOutput (List Bool))) (s' : M.State),
      Machine.closeEval ((M.handle (.inl ((0 : Fin 2), .query))).run (mk s)) = PMF.pure (o, s') ∧
      o.isSome = b) :
    (M.run (earlyPoll κ z)).eval = PMF.pure b := by
  rw [Machine.eval_run_eq_bind_closeEval, hinit, PMF.bind_map]
  refine (congrArg (PMF.bind D) (funext fun s => ?_)).trans (PMF.bind_const _ _)
  obtain ⟨o, s', hstep, rfl⟩ := h s
  rw [Function.comp_apply, Machine.closeEval_runFrom, earlyPoll, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, hstep, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- With both parties honest, `fsfeCircuitFamily` answers `earlyPoll` with no output, against every
simulator. -/
private theorem exec_andOrSFE_earlyPoll {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (κ : ℕ) (z : List Bool) :
    (exec andOrSFE S ∅ earlyPoll κ z).eval = PMF.pure false := by
  let M := execMachine andOrSFE S κ ∅
  let mkSt (sA : (S κ ∅).State) (sF : SFEFamilyState 2) : M.State := (sA, sF)
  have hinit : M.init.eval = (S κ ∅).init.eval.map fun sA => mkSt sA { secParam := κ } := by
    simp only [M, mkSt, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, andOrSFE, fsfeCircuitFamily, IdealFunctionality.toProtocol,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map]
    rfl
  refine eval_run_earlyPoll M κ z false hinit fun sA => ?_
  refine ⟨(SFEFamilyState.input width width bitwiseAndOrFamily 0 .query { secParam := κ }).1,
    mkSt sA (SFEFamilyState.input width width bitwiseAndOrFamily 0 .query { secParam := κ }).2,
    ?_, ?_⟩
  · simp only [M, mkSt, execMachine, Machine.closeEval, Machine.comp, liftAdversary,
      Machine.liftRight, corruptRouter, andOrSFE, fsfeCircuitFamily,
      IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    rfl
  · rw [SFEFamilyState.input_query_of_not_allSubmitted (j := 0)]
    · rfl
    · rfl
    · rfl

-- Under the same uncapped and execution-capped profiles, the broken protocol does not emulate
-- `fsfeCircuitFamily`.
private example :
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort
        (maliciousGMW2CircuitFamilyOfHCom2Source realPort)
        (maliciousGMWCircuitFamilyTarget 2 RealQ RealR) eager andOrSFE ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) realPort
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource realPort)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily realPort)
        eager andOrSFE := by
  have hD := maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy
  have ht := earlyPoll_tests realPort
  have heager (κ : ℕ) (z : List Bool) : (exec eager dummy ∅ earlyPoll κ z).eval = PMF.pure true :=
    eval_run_earlyPoll (execMachine eager dummy κ ∅) κ z true (PMF.map_id _).symm
      fun s => ⟨_, s, rfl, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h dummy hD
    exact MaliciousGMW2OfBitOTTests.not_close_of_eval heager (exec_andOrSFE_earlyPoll S)
      (w.close ∅ _ ⟨ht.1, trivial⟩)
  · obtain ⟨S, w⟩ := h dummy hD
    exact MaliciousGMW2OfBitOTTests.not_close_of_eval heager (exec_andOrSFE_earlyPoll S)
      (w.close ∅ _ ht)

/-! ### Echo-doubling separation of the uncapped and execution-capped targets -/

/-- Stateless adversary that issues zero network queries and answers every control word `w` by
`w ++ w`. -/
private def doublingAdv {In Out : Type} (NQ NR : Type) :
    ExecAdversary 2 In Out NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := PUnit
    init := pure PUnit.unit
    handle w _ := pure (w ++ w, PUnit.unit) }

private theorem doublingAdv_isPPT {In Out NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) :
    (doublingAdv NQ NR).IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.1.2) EArg encBits := by
    unfold EArg encHandlerCall
    fun_prop
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := (((hreq.bitsAppend hreq).prod
      (ComputableInPolyTime.const ([] : List Bool))).isOraclePPTOn).congr
        fun _ _ o t => congrArg (fun prog => ProbOracleComp.runWith o prog t) rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      exact le_rfl }⟩

private theorem doublingAdv_steady {In Out NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 In NQ) (RoutedNetR Out NR)) :
    SteadyAdversaryAdmissible net bitsPort (doublingAdv NQ NR) where
  steady := by
    obtain ⟨a⟩ := doublingAdv_isPPT net
    exact a.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ _ => 0, .const 0, fun _ _ _ => OracleComp.IsCostBounded.pure _ 0⟩

/-- Environment feeding each control reply back as the next control query for `κ + 1` rounds,
starting from `[true]`. -/
private def feedbackEnv {In Out : Type} :
    Environment 2 In Out (List Bool) (List Bool) := fun κ _ => do
  let _ ← OracleComp.iterate (κ + 1)
    (fun w => ProbOracleComp.query (spec := execSpec 2 _ _ (List Bool) (List Bool)) (.inr w)) [true]
  pure true

private theorem feedbackEnv_isPPT {In Out : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} : feedbackEnv.IsPPT party bitsPort := by
  let iE := WordInterface.exec party bitsPort
  let step (e : EnvParam) (w : List Bool) : FunctionOracleComp iE.Channel (List Bool) :=
    List.take e.replyBound <$> ProbOracleComp.query (spec := fun _ : iE.Channel × List Bool =>
      List Bool) (.inr (), w)
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hstep : IsOraclePPTOn (Operation := iE.Channel) (encProd encEnvParam encBits) encBits
      (fun p => step p.1 p.2) :=
    IsOraclePPTOn.query_take (Sum.inr () : iE.Channel) (.snd encEnvParam encBits)
      (hlim.comp (.fst encEnvParam encBits))
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (count := fun e : EnvParam => e.secParam + 1)
    (by fun_prop) (ComputableInPolyTime.const [true]) hstep
    (by simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      hlim.polyBounded_length)
    (fun _ _ next hnext => by
      obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact (List.length_take_le _ u).trans (Nat.le_add_left _ _))
  refine (hloop.map (ComputableInPolyTime.const true)).congr fun e _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t) ?_
  rw [feedbackEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun p => p >>= fun _ => pure true)
    (congrArg (fun f => OracleComp.iterate (e.secParam + 1) f [true]) (funext fun w => ?_))
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_query]
  rfl

private theorem two_pow_mul_le_of_repliesFitOn {In Out ιI : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} {I : ιI → Type} {iI : WordInterface I}
    {M : Machine I (execSpec 2 In Out (List Bool) (List Bool))}
    (hM : ∀ w s, ∃ s', (M.handle (.inr w)).run s = pure (w ++ w, s')) {L : ℕ}
    (cont : List Bool → ProbOracleComp
      (execSpec 2 In Out (List Bool) (List Bool)) Bool)
    (k : ℕ) (hk : 0 < k) (w : List Bool) (s : M.State)
    (hfit : RepliesFitOn M iI (WordInterface.exec party bitsPort) 0 L
      (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
      (OracleComp.iterate k (fun u => ProbOracleComp.query
        (spec := execSpec 2 In Out (List Bool) (List Bool)) (.inr u)) w >>=
          cont) s PUnit.unit) :
    2 ^ k * w.length ≤ L := by
  induction k generalizing w s with
  | zero => omega
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, bind_assoc] at hfit
    generalize hp : (ProbOracleComp.query (spec := execSpec 2 In Out
      (List Bool) (List Bool)) (.inr w) >>= _) = prog at hfit
    cases hfit with
    | pure _ _ _ | coin _ => cases hp
    | query fits next =>
      cases hp
      obtain ⟨s', hs'⟩ := hM w s
      have hmem : ((w ++ w, s'), PUnit.unit) ∈ (ProbOracleComp.runWith
          (fun _ => (pure [] : StateT PUnit PMF (List Bool)))
          (ProbOracleComp.lowerWith iI 0 ((M.handle (.inr w)).run s)) PUnit.unit).support := by
        rw [hs']
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      have hlen : (w ++ w).length ≤ L := fits _ hmem
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa [two_mul] using hlen
      · have h := ih hk (w ++ w) s' (next _ hmem)
        rw [List.length_append, ← two_mul, ← mul_assoc, ← pow_succ] at h
        exact h

private theorem not_adversaryCap_feedbackEnv {In Out NQ NR : Type}
    {party : WordPort (Fin 2 × In) (Option Out)} {net : WordPort NQ NR}
    {S : Adversary 2 (List Bool) (List Bool) NQ NR} (C : Finset (Fin 2))
    (hS : ∀ κ w s, ∃ s', ((S κ C).handle w).run s = pure (w ++ w, s')) :
    ¬ Computational.AdversaryCap party net bitsPort S C feedbackEnv := by
  rintro ⟨cap, hcap, hreach⟩
  have hp : ComputableInPolyTime (fun κ : ℕ => (⟨κ, 0, []⟩ : EnvParam)) encUnary encEnvParam := by
    have : ComputableInPolyTime (fun _ : ℕ => ([] : List Bool)) encUnary encBits := .const []
    fun_prop
  obtain ⟨c, d, hcd⟩ := (hcap.comp hp).polyBounded_length.exists_le
  obtain ⟨κ, hκR⟩ := Filter.eventually_atTop.mp
    (Cslib.ForMathlib.eventually_mul_add_one_pow_lt_pow (c : ℝ) d (by norm_num : (1 : ℝ) < 2))
  have hκ : c * (κ + 1) ^ d < 2 ^ κ := by exact_mod_cast hκR κ le_rfl
  have hle : cap ⟨κ, 0, []⟩ ≤ c * (κ + 1) ^ d := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using hcd κ
  obtain ⟨s₀, hs₀⟩ := (S κ C).init.eval.support_nonempty
  have h := two_pow_mul_le_of_repliesFitOn (M := liftAdversary (S κ C)) (fun w s => by
      obtain ⟨s', hs'⟩ := hS κ w s
      refine ⟨s', ?_⟩
      simp only [liftAdversary, Machine.liftRight, StateT.run] at hs' ⊢
      rw [hs', Machine.liftRightProgram_pure])
    (fun _ => pure true) (κ + 1) κ.succ_pos [true] s₀
    (hreach ⟨κ, 0, []⟩ PUnit (fun _ => pure []) PUnit.unit s₀ hs₀)
  simp only [List.length_singleton, mul_one, pow_succ] at h
  omega

private abbrev echo : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    MaliciousGMW2CircuitFamilyOfHCom2NetQ MaliciousGMW2CircuitFamilyOfHCom2NetR
      (List Bool) (List Bool) :=
  doublingAdv _ _

private theorem echo_eligible :
    (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource bitsPort).Eligible bitsPort echo :=
  ⟨doublingAdv_isPPT realPort, doublingAdv_steady realPort⟩

-- `echo` (`w ↦ w ++ w`) is eligible, its composed simulator is strict PPT, and with `feedbackEnv`
-- both pass the uncapped source and target at every corruption set.
private example (Cset : Finset (Fin 2)) :
    (compSim sim echo).IsPPT (sfeFamilyIdealNetPort 2) bitsPort ∧
      (maliciousGMW2CircuitFamilyOfHCom2Source bitsPort).Tests (sfeFamilyPartyPort 2) bitsPort echo
        Cset feedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 _ _).Tests (sfeFamilyPartyPort 2) bitsPort
        (compSim sim echo) Cset feedbackEnv :=
  have w := maliciousGMW2CircuitFamilyOfHCom2_witness_of_syncBarrier bitwiseAndOrFamily
    computable_succ_unary computable_bitwiseAndOrFamily_code bitsPort echo_eligible
  ⟨w.eligible.1, ⟨feedbackEnv_isPPT, trivial⟩,
    w.carry Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩⟩

-- The execution-capped target rejects the composed simulator on `feedbackEnv`, whose replies grow
-- to `2 ^ (κ + 1)` bits. Hence the execution-capped source rejects `feedbackEnv`, and no witness
-- from the uncapped source reaches the execution-capped target.
private example (Cset : Finset (Fin 2)) :
    let capped := maliciousGMW2CircuitFamilyOfHCom2ExecCutSource bitsPort
    let tgt := maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily bitsPort
    ¬ tgt.Tests (sfeFamilyPartyPort 2) bitsPort (compSim sim echo) Cset feedbackEnv ∧
      ¬ capped.Tests (sfeFamilyPartyPort 2) bitsPort echo Cset feedbackEnv ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 2) bitsPort
        (maliciousGMW2CircuitFamilyOfHCom2Source bitsPort) tgt proto andOrSFE echo
        (compSim sim echo)) := by
  intro capped tgt
  have hrej : ¬ tgt.Tests (sfeFamilyPartyPort 2) bitsPort (compSim sim echo) Cset feedbackEnv :=
    fun h => not_adversaryCap_feedbackEnv (S := compSim sim echo) Cset (fun κ w s => by
      rcases s with ⟨s₁, s₂⟩
      exact ⟨(PUnit.unit, s₂), by
        simp only [compSim, Machine.comp, StateT.run, Machine.runFrom]
        rfl⟩) h.2.1
  exact ⟨hrej, fun h => hrej
      ((maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier bitwiseAndOrFamily
        computable_succ_unary computable_bitwiseAndOrFamily_code bitsPort echo_eligible).carry
          Cset feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩)⟩

-- On `scaleEnv`, which carries `HasPolyRequestCost`, the same adversary passes the
-- execution-capped target with negligible sampled advantage and strict-PPT closed executions.
private example (Cset : Finset (Fin 2)) :
    let Z : Environment 2 _ _ (List Bool) (List Bool) := scaleEnv fun κ => List.replicate κ true
    (maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily bitsPort).Tests
        (sfeFamilyPartyPort 2) bitsPort (compSim sim echo) Cset Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto echo Cset Z) unaryDraw κ)
        (Computational.sampled (exec andOrSFE (compSim sim echo) Cset Z) unaryDraw κ)) ∧
      IsPPT encBool (fun κ z => exec proto echo Cset Z κ z) ∧
      IsPPT encBool (fun κ z => exec andOrSFE (compSim sim echo) Cset Z κ z) := by
  intro Z
  have hw := computable_succ_unary
  have hC := computable_bitwiseAndOrFamily_code
  have w := maliciousGMW2CircuitFamilyOfHCom2_execCut_witness_of_syncBarrier bitwiseAndOrFamily hw
    hC bitsPort echo_eligible
  have hmsg : ComputableInPolyTime (fun κ => bitsPort.query (List.replicate κ true)) encUnary
      encBits := ComputableInPolyTime.of_eq (f := fun κ => encUnary κ) fun _ => rfl
  have hppt := scaleEnv_isPPT hmsg
  have hcost := scaleEnv_hasPolyRequestCost hmsg
  have hsends := echo_eligible.2.requestCostBounded
  exact ⟨w.carry Cset Z ⟨hppt, hcost⟩, w.close Cset Z ⟨hppt, hcost⟩ unaryDraw unaryDraw_isPPT,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost _ hw hC echo_eligible.1 hsends Cset
      hppt hcost,
    isPPT_ideal_exec_maliciousGMW2CircuitFamilyOfHCom2_of_cost _ hw hC echo_eligible.1 hsends Cset
      hppt hcost⟩

end CslibFrontierTests.Crypto.MaliciousGMW2CircuitFamilyOfHCom2Tests

/-!
## Execution-capped target hardening and computational realization for `UC.ReceiverAnd`

External `module`-mode checks for `ReceiverAnd.ExecCut` (`#10521`, `#1212`), exercising all 38
public declarations across all four static corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}`, plus the
three shared `{n}`-generalized helpers `Computational.adversaryCap_dummy`,
`Machine.isReplyBounded_protocol_of_finite`, and `WordPort.computable_partyIndex_of_finite`:
* standard and non-standard (`altPartyPort` with swapped party index, `altRealNet` proved not to
  equal any `WordPort.sum`) `WordPort` presentations, strict-PPT certificates, global reply bounds,
  unconditional `ProtocolCap`, and finite-control `ExecCap`;
* `(κ, z)`-scaling interactive environment `raScaleEnv` (`κ + z.length` party-`0` polls, no constant
  query bound along either `κ` or `z.length`, and exact honest AND outputs at `C = ∅`) paired with
  `unaryDraw` and a polynomial `RuntimeBudget` schedule giving exact `0` advantage;
* non-steady adversary `stateLoopAdv` on `compose inOT (fot Bool).toProtocol` (`IsPPT`, yet
  `¬ AdversaryRequestCostBounded` and hence `¬ SteadyAdversaryAdmissible` via `sends`) admitted by
  `execCutSource`, `execCap_*_of_cost`, `execCut_concreteWitness`, `execCut_witness`,
  `boundedEmulation_receiverAnd`, `computationallyRealizes_receiverAnd`, and both closed `IsPPT`
  output laws, plus `sideSaveAdv` on the unbounded-reply `echoSideOT` (`IsPPT` and
  `AdversaryRequestCostBounded`, yet `¬ SteadyAdversaryAdmissible` via `steady`) admitted by
  `execCap_compose_inOT_of_cost` and `isPPT_real_exec_compose_inOT_of_cost`;
* `Profile.execCut` bit-OT composition transfer (`execCut_dummy_witness_of_fot`,
  `execCut_emulatesOn_admissible_of_fot`, and `boundedEmulation_of_fot_of_boundedState`) over
  `Profile.execCut`, uncapped `Profile.all` (including `withAdversaryCap`-source witnesses), and
  arbitrary child target profiles `pf`;
* `#10521` echo-doubling separation reusing `doublingAdv`, `feedbackEnv`, and
  `not_adversaryCap_feedbackEnv` (accepted by uncapped `Profile.all` and
  `computationallyRealizes_receiverAnd`, rejected by `execCutTarget`, `execCutSource`,
  `composedExecCutSource`, and `Profile.execCut`, while accepted on `raScaleEnv`);
* unmasked-receiver `inOTNoRecvMask` non-vacuity refutations at `C = {0}` reusing
  `noRecvMaskSepEnv` from `ReceiverAnd.MaskConcrete`.
-/
namespace CslibFrontierTests.Crypto.ReceiverAndExecCutTests

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.ReceiverAnd
open Cslib.Crypto.Protocols.UC.Computational.UCSharpnessInternal (unitPort boolPort)
open Cslib.Probability Turing.MultiTapeTM
open MaliciousGMW2OfBitOTTests (unaryDraw unaryDraw_isPPT not_close_of_eval)
open MaliciousGMW2OfBitOTExecCutTests (bitsPort)
open MaliciousGMW2CircuitFamilyOfHCom2Tests (doublingAdv doublingAdv_isPPT doublingAdv_steady
  feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv)
open scoped NNReal

private theorem finite_sfeOutBool : Finite (SFEOutput Bool) :=
  Finite.of_equiv _ (sfeOutputEquiv Bool).symm

attribute [local instance] finite_sfeOutBool finite_otOutputBool finite_otBackdoorReply

private def sfeBoolPartyPort : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)) :=
  WordPort.party (WordPort.ofEquiv (sfeInputEquiv Bool) (Decoder.option Decoder.bool)
    (sfeOutputEquiv Bool) (Decoder.option Decoder.bool))

/-- Non-standard party port swapping the two `Fin 2` party-index encodings. -/
private def altPartyPort : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)) :=
  WordPort.ofEquiv (Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _))
    sfeBoolPartyPort.queryDecoder (Equiv.refl _) sfeBoolPartyPort.replyDecoder

private def stdRealNet : WordPort ProtocolNetQ ProtocolNetR :=
  WordPort.sum unitPort fotBoolIdealNetPort

/-- Non-`WordPort.sum` presentation of `ProtocolNetQ`/`ProtocolNetR` with swapped sum tags. -/
private def altRealNet : WordPort ProtocolNetQ ProtocolNetR :=
  WordPort.ofEquiv (Equiv.sumComm _ _)
    (Decoder.sum fotBoolIdealNetPort.queryDecoder unitPort.queryDecoder)
    (Equiv.sumComm _ _)
    (Decoder.sum fotBoolIdealNetPort.replyDecoder unitPort.replyDecoder)

private abbrev stdRouted : WordPort NetQ NetR := WordPort.sum sfeBoolPartyPort stdRealNet

private abbrev stdIdeal : WordPort (RoutedNetQ 2 (SFEInput Bool) OTBackdoor)
    (RoutedNetR (SFEOutput Bool) OTBackdoorReply) :=
  WordPort.sum sfeBoolPartyPort fotBoolBackPort

private abbrev proto : Protocol 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR :=
  compose inOT (fot Bool).toProtocol

private abbrev dummy : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
    ProtocolNetQ ProtocolNetR NetQ NetR :=
  dummyAdversary 2 NetQ NetR

private abbrev allCorrupt : List (Finset (Fin 2)) := [∅, {0}, {1}, {0, 1}]

/-! ### Shared constant-query loop and `(κ, z)`-scaling interactive environment -/

private def iterQuery {ι : Type} {spec : ι → Type} (k : ℕ) (q : ι) : ProbOracleComp spec Unit :=
  OracleComp.iterate k (fun _ => (fun _ => ()) <$> ProbOracleComp.query (spec := spec) q) ()

private theorem le_of_iterQuery_cost {ι α : Type} {spec : ι → Type} {cost : ℕ ⊕ ι → ℕ}
    (q : ι) (r : spec q) (hq : 1 ≤ cost (.inr q)) (cont : Unit → ProbOracleComp spec α) :
    ∀ (k B : ℕ), OracleComp.IsCostBounded cost (iterQuery k q >>= cont) B → k ≤ B
  | 0, _, _ => Nat.zero_le _
  | k + 1, B, h => by
    rw [iterQuery, OracleComp.iterate_succ_bind, bind_assoc, bind_map_left] at h
    obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    have ih := le_of_iterQuery_cost q r hq cont k (B - cost (.inr q)) (hcont r)
    omega

private theorem isOraclePPTOn_iterQuery {α ι : Type} {enc : α ↪ List Bool} {spec : ι → Type}
    (iS : WordInterface spec) (q : ι) {count lim : α → ℕ}
    (hcnt : ComputableInPolyTime count enc encUnary)
    (hlim : ComputableInPolyTime lim enc encUnary) :
    IsOraclePPTOn (Operation := iS.Channel) enc encUnit fun x =>
      ProbOracleComp.lowerWith iS (lim x) (iterQuery (count x) q) := by
  let step (x : α) (_ : Unit) : FunctionOracleComp iS.Channel Unit :=
    (fun _ => ()) <$> (List.take (lim x) <$> ProbOracleComp.query
      (spec := fun _ : iS.Channel × List Bool => List Bool) (iS.channel q, iS.request q))
  have hstep : IsOraclePPTOn (Operation := iS.Channel) (encProd enc encUnit) encUnit
      (fun p => step p.1 p.2) :=
    (IsOraclePPTOn.query_take (iS.channel q) (.const (iS.request q))
      (hlim.comp (.fst enc encUnit))).map (ComputableInPolyTime.const (encOut := encUnit) ())
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth (step := step) hcnt
    (ComputableInPolyTime.const (encOut := encUnit) ()) hstep (PolyBounded.const 0)
    fun _ _ _ _ => Nat.le_add_right _ _).of_eq fun x => ?_
  rw [iterQuery, ProbOracleComp.lowerWith, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
  refine congrArg (fun f => OracleComp.iterate (count x) f ()) (funext fun _ => ?_)
  rw [← OracleComp.substitute_eq_interpret, ← ProbOracleComp.simulate,
    ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    Functor.map_map]

/-- Interactive `(κ, z)`-scaling environment: polls party `0` `κ + z.length` times, submits
`z.headD false` for party `0` and `true` for party `1`, sends `msg κ z` on the control port, polls
party `1`, and returns `true` iff party `1` outputs `some (.output true)`. -/
private def raScaleEnv {Q R : Type} (msg : ℕ → List Bool → Q) :
    Environment 2 (SFEInput Bool) (SFEOutput Bool) Q R := fun κ z => do
  let _ ← iterQuery (spec := execSpec 2 _ _ Q R) (κ + z.length) (.inl ((0 : Fin 2), .query))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R)
    (.inl ((0 : Fin 2), .input (z.headD false)))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl ((1 : Fin 2), .input true))
  let _ ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inr (msg κ z))
  let o ← ProbOracleComp.query (spec := execSpec 2 _ _ Q R) (.inl ((1 : Fin 2), .query))
  pure (decide (o = some (.output true)))

private theorem raScaleEnv_isPPT {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (ctl : WordPort Q R) {msg : ℕ → List Bool → Q}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (msg p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (raScaleEnv msg).IsPPT party ctl := by
  let iE := WordInterface.exec party ctl
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have haux : ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits := by fun_prop
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hloop := isOraclePPTOn_iterQuery iE (.inl ((0 : Fin 2), .query)) hcnt hlim
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
      fun b => party.query ((0 : Fin 2), .input b)).comp hb) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (party.query ((1 : Fin 2), .input true))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hmsg.comp (hκ.prod haux)) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (party.query ((1 : Fin 2), .query))) hlim
  have hfin : ComputableInPolyTime (fun w : List Bool =>
      decide (party.replyDecoder.decode w = some (.output true))) encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := party.reply) (encOut := encBool)
      fun o => decide (o = some (.output true))).comp party.replyDecoder.computableInPolyTime
  refine (hloop.seq (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.map hfin))))).of_eq fun _ => ?_
  simp only [raScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    map_eq_bind_pure_comp, Function.comp_def]
  rfl

private theorem raScaleEnv_hasPolyRequestCost {Q R : Type}
    (party : WordPort (Fin 2 × SFEInput Bool) (Option (SFEOutput Bool)))
    (ctl : WordPort Q R) {msg : ℕ → List Bool → Q}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (msg p.1 p.2))
      (encProd encUnary encBits) encBits) :
    HasPolyRequestCost party ctl (raScaleEnv msg) := by
  let iE := WordInterface.exec party ctl
  let c0 := (party.query ((0 : Fin 2), .query)).length + 1
  let cIn := max (party.query ((0 : Fin 2), .input false)).length
    (party.query ((0 : Fin 2), .input true)).length + 1
  let c1 := (party.query ((1 : Fin 2), .input true)).length + 1
  let cQ := (party.query ((1 : Fin 2), .query)).length + 1
  have hiter : ∀ k : ℕ, OracleComp.IsCostBounded iE.requestCost
      (iterQuery (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) Q R) k
        (.inl ((0 : Fin 2), .query))) (k * c0) := by
    intro k
    induction k with
    | zero =>
      simpa [iterQuery, OracleComp.iterate_zero] using
        OracleComp.IsCostBounded.pure (cost := iE.requestCost) () 0
    | succ k ih =>
      rw [iterQuery, OracleComp.iterate_succ_bind]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost)
          (Sum.inr (Sum.inl ((0 : Fin 2), .query))))).bind fun _ => ih).mono (by
            change c0 + k * c0 ≤ (k + 1) * c0
            rw [Nat.succ_mul, Nat.add_comm])
  have _ := hmsg
  refine ⟨fun p => (p.1 + p.2.length) * c0 +
      (cIn + (c1 + ((ctl.query (msg p.1 p.2)).length + 1 + (cQ + 0)))),
    by realize_ppt, fun κ z => (hiter (κ + z.length)).bind fun _ => ?_⟩
  refine ((OracleComp.IsCostBounded.query _).mono ?_).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  cases z.headD false
  · exact Nat.add_le_add_right (le_max_left _ _) 1
  · exact Nat.add_le_add_right (le_max_right _ _) 1

private def deliverMsg (_ : ℕ) (_ : List Bool) : NetQ := .inr (.inr (.inr .deliver))

private def bitsMsg (κ : ℕ) (z : List Bool) : List Bool := z ++ List.replicate κ true

private theorem computable_bitsMsg :
    ComputableInPolyTime (fun p : ℕ × List Bool => bitsPort.query (bitsMsg p.1 p.2))
      (encProd encUnary encBits) encBits :=
  ((ComputableInPolyTime.snd encUnary encBits).bitsAppend
    (ComputableInPolyTime.fst encUnary encBits).encoding_comp).of_enc_eq fun _ => rfl

/-! ### Unbounded-reply bit-OT protocol and non-steady adversaries -/

/-- Stateless strict-PPT protocol on the bit-OT party interface that echoes arbitrary `List Bool`
network words, providing an unbounded `NR` for `compose_inOT_isPPT` and the steadiness-free
`execCap_compose_inOT_of_cost` / `isPPT_real_exec_compose_inOT_of_cost` checks. -/
private def echoSideOT : Protocol 2 (OTInput Bool) (OTOutput Bool) (List Bool) (List Bool) :=
  fun _ _ =>
    { State := PUnit
      init := pure PUnit.unit
      handle := fun q _ => match q with
        | .inl _ => pure (none, PUnit.unit)
        | .inr w => pure (w, PUnit.unit) }

private theorem echoSideOT_isPPT : echoSideOT.IsPPT fotBoolPartyPort bitsPort := by
  let exported := WordInterface.protocol fotBoolPartyPort bitsPort
  let EArg := encHandlerCall (encPPTParam 2) (encFinite exported.Channel) encBits
  have hch : ComputableInPolyTime
      (fun x : PPTParam 2 × (exported.Channel × List Bool) × List Bool => x.2.1.1.isLeft)
      EArg encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite exported.Channel) (encOut := encBool)
      Sum.isLeft).comp (by realize_ppt [EArg, encHandlerCall])
  have hw : ComputableInPolyTime
      (fun x : PPTParam 2 × (exported.Channel × List Bool) × List Bool => x.2.1.2)
      EArg encBits := by realize_ppt [EArg, encHandlerCall]
  have hrep : ComputableInPolyTime
      (fun x : PPTParam 2 × (exported.Channel × List Bool) × List Bool =>
        (if x.2.1.1.isLeft then fotBoolPartyPort.reply none else x.2.1.2, ([] : List Bool)))
      EArg (encProd encBits encBits) :=
    (ComputableInPolyTime.ite hch (.const (fotBoolPartyPort.reply none)) hw).prod (.const [])
  exact ⟨{
    codec := fun _ _ => punitWordCodec
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hrep.isOraclePPTOn.of_eq fun ⟨_, ⟨ch, _⟩, _⟩ => by cases ch <;> rfl
    normalize := ComputableInPolyTime.const []
    growth := fun _ _ => 0
    growth_poly := PolyBounded.const 0
    preserve := fun _ _ _ _ hx => by
      dsimp only [wordHandle, echoSideOT, StateT.run] at hx
      supp_cases hx with ⟨_, _, rfl⟩
      exact le_rfl }⟩

/-- Strict-PPT adversary on `NetQ`/`NetR` issuing `s.length` raw-network queries per activation and
growing its stored bitstring by one bit. Because `NetR` is finite, it violates
`SteadyAdversaryAdmissible` via `sends` (`¬ AdversaryRequestCostBounded`), not `steady`. -/
private def stateLoopAdv :
    ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR
      (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let _ ← iterQuery (spec := netSpec NetQ NetR) s.length (.inr (.inl ()))
      pure (s, true :: s) }

private theorem stateLoopAdv_isPPT (net : WordPort NetQ NetR) :
    stateLoopAdv.IsPPT net bitsPort := by
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hcnt : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.2.2.length) EArg encUnary := by
    realize_ppt [EArg, encHandlerCall]
  have hlim : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.replyBound) EArg encUnary := by
    realize_ppt [EArg, encHandlerCall]
  have hloop := isOraclePPTOn_iterQuery (WordInterface.net net) (.inr (.inl ())) hcnt hlim
  have hmap := hloop.map_with (f := fun x _ => (x.2.2, true :: x.2.2))
    (by realize_ppt [EArg, encHandlerCall])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, stateLoopAdv, StateT.run]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [ProbOracleComp.lowerWith_pure, map_eq_bind_pure_comp, Function.comp_def,
        bind_assoc, pure_bind]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun _ _ => 1
    growth_poly := PolyBounded.const 1
    preserve := fun _ _ _ _ hy => by
      dsimp only [wordHandle, stateLoopAdv, StateT.run] at hy
      supp_cases hy [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, ⟨_, _, rfl⟩, rfl⟩
      exact le_rfl }⟩

private theorem not_costBounded_stateLoopAdv (net : WordPort NetQ NetR) :
    ¬ AdversaryRequestCostBounded net bitsPort stateLoopAdv := by
  rintro ⟨budget, _, hcost⟩
  let k := budget ⟨0, 0, ∅⟩ [] + 1
  have h := le_of_iterQuery_cost (spec := netSpec NetQ NetR) (.inr (.inl ())) (.inr (.inl ()))
    (Nat.succ_pos _) (fun _ => pure (List.replicate k true, true :: List.replicate k true)) k
    (budget ⟨0, 0, ∅⟩ []) (by
      simpa only [stateLoopAdv, StateT.run, List.length_replicate] using
        hcost ⟨0, 0, ∅⟩ [] (List.replicate k true))
  omega

private abbrev sideOuter :=
  Computational.outerNetPort sfeBoolPartyPort unitPort fotBoolPartyPort bitsPort

private abbrev SideQ := RoutedNetQ 2 (SFEInput Bool)
  (Unit ⊕ RoutedNetQ 2 (OTInput Bool) (List Bool))

private abbrev SideR := RoutedNetR (SFEOutput Bool)
  (Unit ⊕ RoutedNetR (OTOutput Bool) (List Bool))

/-- Strict-PPT, `AdversaryRequestCostBounded` adversary on `compose inOT echoSideOT` that issues one
fixed query and saves the encoded reply word in state, violating `SteadyAdversaryAdmissible.steady`
because `SideR` is infinite. -/
private def sideSaveAdv :
    ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
      (Unit ⊕ RoutedNetQ 2 (OTInput Bool) (List Bool))
      (Unit ⊕ RoutedNetR (OTOutput Bool) (List Bool)) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec SideQ SideR) (.inr (.inl ()))
      pure (s, sideOuter.reply r) }

private theorem sideSaveAdv_isPPT : sideSaveAdv.IsPPT sideOuter bitsPort := by
  let iN := WordInterface.net sideOuter
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let q0 : SideQ := .inr (.inl ())
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec SideQ SideR) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0))
      (by realize_ppt [EArg, encHandlerCall])
  have hmap := hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt [EArg, encHandlerCall])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, sideSaveAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := hbound_poly.comp
      (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => by
      dsimp only [wordHandle, sideSaveAdv, StateT.run] at hy
      supp_cases hy [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
      have hb := hbound_le p q0 u
      rw [List.take_of_length_le hu] at hb
      exact hb.trans (Nat.le_add_left _ _) }⟩

private theorem sideSaveAdv_costBounded :
    AdversaryRequestCostBounded sideOuter bitsPort sideSaveAdv :=
  ⟨fun _ _ => (sideOuter.query (.inr (.inl ()))).length + 1, .const _, fun _ _ _ =>
    ((OracleComp.IsCostBounded.query (cost := (WordInterface.net sideOuter).requestCost)
      (Sum.inr (Sum.inr (Sum.inl ())))).bind fun _ => .pure _ 0).mono (by
        simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_sideSaveAdv :
    ¬ SteadyAdversaryAdmissible sideOuter bitsPort sideSaveAdv := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (sideSaveAdv 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : SideR := .inr (.inr (.inr (List.replicate k.val true)))
  let repOf (k : Fin N) : List Bool := sideOuter.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (repOf k).length
  have hlen (k : Fin N) : ((cert.codec 0 ∅).enc (repOf k)).length ≤ L := by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (repOf k)) ∈ OracleComp.support
        (wordHandle sideSaveAdv (WordInterface.net sideOuter) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [sideSaveAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind, OracleComp.support, OracleComp.mem_supportWith_map_iff]
      refine ⟨([], repOf k), ?_, rfl⟩
      rw [OracleComp.mem_supportWith_bind_iff]
      refine ⟨rawOf k, (WordInterface.net sideOuter).mem_support_lowerWith_query
        (.inr (.inl ())) (rawOf k) cap
        (Finset.le_sup (f := fun j => (repOf j).length) (Finset.mem_univ k)), ?_⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ (k : Fin N) : Fin (L + 1) × (Fin L → Bool) :=
    let w := (cert.codec 0 ∅).enc (repOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (repOf k₁)).length =
        ((cert.codec 0 ∅).enc (repOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (repOf k₁) = (cert.codec 0 ∅).enc (repOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hraw := sideOuter.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    have hrep := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hraw))
    exact Fin.ext (by simpa only [List.length_replicate] using congrArg List.length hrep)
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

/-! ### Certificates, reply bounds, and non-standard `WordPort` presentations -/

private example {Q R : Type} (ctl : WordPort Q R) :
    (∀ raw sub, altRealNet ≠ WordPort.sum raw sub) ∧
    altPartyPort ≠ sfeBoolPartyPort ∧
    functionality.IsPPT sfeBoolPartyPort fotBoolBackPort ∧
    functionality.IsPPT altPartyPort fotBoolBackPort ∧
    inOT.IsPPT sfeBoolPartyPort unitPort fotBoolPartyPort ∧
    (compose inOT (fot Bool).toProtocol).IsPPT sfeBoolPartyPort stdRealNet ∧
    (compose inOT echoSideOT).IsPPT sfeBoolPartyPort
      (WordPort.sum unitPort (WordPort.sum fotBoolPartyPort bitsPort)) ∧
    proto.IsPPT altPartyPort altRealNet ∧
    Machine.IsReplyBounded simulator (WordInterface.net stdIdeal) (WordInterface.net stdRouted) ∧
    Machine.IsReplyBounded inOT (WordInterface.net fotBoolPartyPort)
      (WordInterface.protocol sfeBoolPartyPort unitPort) ∧
    Machine.IsReplyBounded proto WordInterface.empty
      (WordInterface.protocol altPartyPort altRealNet) ∧
    Machine.IsReplyBounded functionality.toProtocol WordInterface.empty
      (WordInterface.protocol altPartyPort fotBoolBackPort) ∧
    Computational.EmulatesOn altPartyPort ctl (execCutSource altPartyPort altRealNet ctl)
      (execCutTarget altPartyPort fotBoolBackPort ctl) proto functionality.toProtocol ∧
    Computational.ConcreteEmulates (execCutRuntimeSource altPartyPort altRealNet ctl)
      (execCutRuntimeTarget altPartyPort fotBoolBackPort ctl) proto functionality.toProtocol
      (fun _ b => b) (fun _ _ => 0) ∧
    Computational.BoundedEmulation altPartyPort ctl altRealNet fotBoolBackPort
      proto functionality.toProtocol ∧
    Computational.Realizes proto functionality altPartyPort ctl altRealNet fotBoolBackPort :=
  ⟨(fun _ _ h => by
      have hh : some true = some false :=
        congrArg (fun p : WordPort ProtocolNetQ ProtocolNetR => (p.query (.inl ())).head?) h
      exact Bool.noConfusion (Option.some.inj hh)),
    (fun h => by
      have hh : sfeBoolPartyPort.query (1, .query) = sfeBoolPartyPort.query (0, .query) :=
        congrArg (fun p => p.query (0, .query)) h
      exact absurd (congrArg Prod.fst (sfeBoolPartyPort.query.injective hh)) (by decide)),
    functionality_isPPT sfeBoolPartyPort fotBoolBackPort,
    functionality_isPPT altPartyPort fotBoolBackPort,
    inOT_isPPT sfeBoolPartyPort unitPort fotBoolPartyPort,
    compose_inOT_isPPT sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
      fotBool_isPPT.toProtocol,
    compose_inOT_isPPT sfeBoolPartyPort unitPort fotBoolPartyPort bitsPort echoSideOT_isPPT,
    compose_inOT_fot_isPPT altPartyPort altRealNet,
    simulator_isReplyBounded stdIdeal stdRouted,
    inOT_isReplyBounded sfeBoolPartyPort unitPort fotBoolPartyPort,
    compose_inOT_fot_isReplyBounded altPartyPort altRealNet,
    functionality_isReplyBounded altPartyPort fotBoolBackPort,
    execCut_emulatesOn altPartyPort altRealNet fotBoolBackPort ctl,
    execCut_concreteEmulates altPartyPort altRealNet fotBoolBackPort ctl,
    boundedEmulation_receiverAnd altPartyPort altRealNet fotBoolBackPort ctl,
    computationallyRealizes_receiverAnd altPartyPort altRealNet fotBoolBackPort ctl⟩

/-! ### `(κ, z)`-scaling positive checks and all four static corruption sets -/

-- Honest AND evaluation and unbounded query-count growth in both `κ` and `z.length`.
private example :
    exec proto dummy ∅ (raScaleEnv deliverMsg) 1 [true] = pure true ∧
    exec proto dummy ∅ (raScaleEnv deliverMsg) 1 [false] = pure false ∧
    (¬ ∃ K, ∀ κ, OracleComp.IsQueryBounded (raScaleEnv (R := NetR) deliverMsg κ []) K) ∧
    (¬ ∃ K, ∀ z, OracleComp.IsQueryBounded (raScaleEnv (R := NetR) deliverMsg 0 z) K) :=
  ⟨(by
      change pure (decide (some (SFEOutput.output true) = some (.output true))) = pure true
      simp),
    (by
      change pure (decide (some (SFEOutput.output false) = some (.output true))) = pure false
      simp),
    fun ⟨K, hK⟩ => by
      have h := le_of_iterQuery_cost (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
        (.inl ((0 : Fin 2), .query)) none le_rfl _ (K + 1) K (hK (K + 1))
      omega,
    fun ⟨K, hK⟩ => by
      have h := le_of_iterQuery_cost (spec := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR)
        (.inl ((0 : Fin 2), .query)) none le_rfl _ (K + 1) K (by
          simpa only [raScaleEnv, Nat.zero_add, List.length_replicate] using
            hK (List.replicate (K + 1) true))
      omega⟩

-- Dummy-adversary, finite-control, `RuntimeBudget`, and closed `IsPPT` checks across all four `C`.
private example
    (Ab : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) ProtocolNetQ ProtocolNetR Bool Bool)
    (Sb : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply Bool Bool)
    (Zb : Environment 2 (SFEInput Bool) (SFEOutput Bool) Bool Bool) :
    let Z := raScaleEnv deliverMsg
    ∀ C ∈ allCorrupt,
      (execCutSource sfeBoolPartyPort stdRealNet stdRouted).Eligible stdRouted dummy ∧
      (execCutSource sfeBoolPartyPort stdRealNet stdRouted).Tests
        sfeBoolPartyPort stdRouted dummy C Z ∧
      Computational.ExecCap sfeBoolPartyPort stdRealNet stdRouted proto dummy C Z ∧
      Computational.ExecCap sfeBoolPartyPort stdRealNet boolPort proto Ab C Zb ∧
      Computational.ExecCap sfeBoolPartyPort fotBoolBackPort boolPort
        functionality.toProtocol Sb C Zb ∧
      (execCutTarget sfeBoolPartyPort fotBoolBackPort stdRouted).Tests
        sfeBoolPartyPort stdRouted simulator C Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy C Z) unaryDraw κ)
        (Computational.sampled (exec functionality.toProtocol simulator C Z) unaryDraw κ)) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (execCutRuntimeSource sfeBoolPartyPort stdRealNet stdRouted).tester
            κ (budget κ) dummy C Z unaryDraw ∧
          (execCutRuntimeTarget sfeBoolPartyPort fotBoolBackPort stdRouted).tester
            κ (budget κ) (compSim simulator dummy) C Z unaryDraw ∧
          Game.advantage
            (Computational.sampled (exec proto dummy C Z) unaryDraw κ)
            (Computational.sampled (exec functionality.toProtocol (compSim simulator dummy) C Z)
              unaryDraw κ) = 0) ∧
      IsPPT encBool (fun κ z => exec functionality.toProtocol simulator C Z κ z) ∧
      IsPPT encBool (fun κ z => exec functionality.toProtocol (compSim simulator dummy) C Z κ z) ∧
      IsPPT encBool (fun κ z => exec proto dummy C Z κ z) := by
  intro Z C _
  have hD := execCutSource_eligible_dummy sfeBoolPartyPort stdRealNet
  have hZppt : Z.IsPPT sfeBoolPartyPort stdRouted :=
    raScaleEnv_isPPT sfeBoolPartyPort stdRouted (.const _)
  have hZ := execCutSource_tests_dummy sfeBoolPartyPort stdRealNet C hZppt
  have wd := execCut_dummy_witness sfeBoolPartyPort stdRealNet fotBoolBackPort
  have wc := execCut_concreteWitness sfeBoolPartyPort stdRealNet fotBoolBackPort stdRouted hD
  obtain ⟨budget, hpoly, hfloor, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZppt unaryDraw_isPPT (fun _ => 0) (.const 0)
  have hrt (κ : ℕ) : (execCutRuntimeSource sfeBoolPartyPort stdRealNet stdRouted).tester
      κ (budget κ) dummy C Z unaryDraw := ⟨hZ.2, hfloor κ, hrun κ⟩
  exact ⟨hD, hZ,
    execCap_compose_inOT_fot_of_finiteControl sfeBoolPartyPort stdRealNet stdRouted dummy C Z,
    execCap_compose_inOT_fot_of_finiteControl sfeBoolPartyPort stdRealNet boolPort Ab C Zb,
    execCap_functionality_of_finiteControl sfeBoolPartyPort fotBoolBackPort boolPort Sb C Zb,
    wd.carry C Z hZ, wd.close C Z hZ unaryDraw unaryDraw_isPPT,
    ⟨budget, hpoly, fun κ => ⟨hrt κ, wc.carry κ (budget κ) C Z unaryDraw (hrt κ),
      le_antisymm (wc.bound κ (budget κ) C Z unaryDraw (hrt κ)) zero_le⟩⟩,
    wd.isPPT_ideal_exec rfl (fun ht => ht.2) (WordPort.computable_partyIndex _)
      (functionality_isPPT sfeBoolPartyPort fotBoolBackPort).toProtocol hZ,
    isPPT_ideal_exec_execCut sfeBoolPartyPort stdRealNet stdRouted hD C hZ,
    isPPT_real_exec_execCut sfeBoolPartyPort stdRealNet stdRouted hD C hZ⟩

/-! ### Non-steady adversary witnesses (`stateLoopAdv` and `sideSaveAdv`) -/

-- `stateLoopAdv` is strict PPT yet fails `AdversaryRequestCostBounded` and
-- `SteadyAdversaryAdmissible`; `ReceiverAnd.ExecCut` still admits it on `bitsPort` across all four
-- static corruption sets (and on `altPartyPort` in the composition-transfer check below).
private example :
    let Z := raScaleEnv bitsMsg
    let Sim := compSim simulator stateLoopAdv
    ¬ AdversaryRequestCostBounded stdRouted bitsPort stateLoopAdv ∧
    ¬ SteadyAdversaryAdmissible stdRouted bitsPort stateLoopAdv ∧
    ¬ (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
        bitsPort).Eligible bitsPort stateLoopAdv ∧
    ∀ C ∈ allCorrupt,
      Computational.ExecCap sfeBoolPartyPort stdRealNet bitsPort proto stateLoopAdv C Z ∧
      Computational.ExecCap sfeBoolPartyPort fotBoolBackPort bitsPort
        functionality.toProtocol Sim C Z ∧
      (execCutTarget sfeBoolPartyPort fotBoolBackPort bitsPort).Tests
        sfeBoolPartyPort bitsPort Sim C Z ∧
      IsPPT encBool (fun κ z => exec functionality.toProtocol Sim C Z κ z) ∧
      IsPPT encBool (fun κ z => exec proto stateLoopAdv C Z κ z) ∧
      (∃ S, Computational.Close (exec proto stateLoopAdv C Z)
        (exec functionality.toProtocol S C Z)) := by
  intro Z Sim
  have hA := stateLoopAdv_isPPT stdRouted
  have hElig : (execCutSource sfeBoolPartyPort stdRealNet bitsPort).Eligible bitsPort
      stateLoopAdv := ⟨hA, trivial⟩
  have hZppt := raScaleEnv_isPPT sfeBoolPartyPort bitsPort computable_bitsMsg
  have hZcost := raScaleEnv_hasPolyRequestCost sfeBoolPartyPort bitsPort computable_bitsMsg
  have w := execCut_witness sfeBoolPartyPort stdRealNet fotBoolBackPort bitsPort hElig
  have hnotC := not_costBounded_stateLoopAdv stdRouted
  refine ⟨hnotC, fun h => hnotC h.requestCostBounded, fun h => hnotC h.2.requestCostBounded,
    fun C _ => ?_⟩
  have hcapR := execCap_compose_inOT_fot_of_cost sfeBoolPartyPort stdRealNet bitsPort hA C hZcost
  have hcapI := execCap_functionality_of_cost sfeBoolPartyPort fotBoolBackPort bitsPort
    w.eligible.1 C hZcost
  have hZ : (execCutSource sfeBoolPartyPort stdRealNet bitsPort).Tests
      sfeBoolPartyPort bitsPort stateLoopAdv C Z := ⟨hZppt, trivial, hcapR.1⟩
  obtain ⟨S, _, hcl⟩ := (computationallyRealizes_receiverAnd sfeBoolPartyPort stdRealNet
    fotBoolBackPort bitsPort).simulate stateLoopAdv hA
  exact ⟨hcapR, hcapI, w.carry C Z hZ,
    isPPT_ideal_exec_execCut sfeBoolPartyPort stdRealNet bitsPort hElig C hZ,
    isPPT_real_exec_execCut sfeBoolPartyPort stdRealNet bitsPort hElig C hZ,
    ⟨S, hcl C Z hZppt⟩⟩

-- `sideSaveAdv` is strict PPT and `AdversaryRequestCostBounded`, yet fails
-- `SteadyAdversaryAdmissible.steady` and is excluded from `composedExecCutSource`.
private example :
    sideSaveAdv.IsPPT sideOuter bitsPort ∧
    AdversaryRequestCostBounded sideOuter bitsPort sideSaveAdv ∧
    ¬ SteadyAdversaryAdmissible sideOuter bitsPort sideSaveAdv ∧
    ¬ (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort bitsPort bitsPort).Eligible
      bitsPort sideSaveAdv :=
  ⟨sideSaveAdv_isPPT, sideSaveAdv_costBounded, not_steady_sideSaveAdv,
    fun h => not_steady_sideSaveAdv h.2⟩

-- The steadiness-free `execCap_compose_inOT_of_cost` and `isPPT_real_exec_compose_inOT_of_cost`
-- accept `sideSaveAdv` on the unbounded-reply `compose inOT echoSideOT` for every `C`.
private example (C : Finset (Fin 2)) :
    let Z := raScaleEnv bitsMsg
    Computational.ExecCap sfeBoolPartyPort
        (WordPort.sum unitPort (WordPort.sum fotBoolPartyPort bitsPort)) bitsPort
        (compose inOT echoSideOT) sideSaveAdv C Z ∧
      IsPPT encBool (fun κ z => exec (compose inOT echoSideOT) sideSaveAdv C Z κ z) :=
  ⟨execCap_compose_inOT_of_cost sfeBoolPartyPort unitPort fotBoolPartyPort bitsPort bitsPort
      echoSideOT_isPPT sideSaveAdv_isPPT sideSaveAdv_costBounded C
      (raScaleEnv_hasPolyRequestCost sfeBoolPartyPort bitsPort computable_bitsMsg),
    isPPT_real_exec_compose_inOT_of_cost sfeBoolPartyPort unitPort fotBoolPartyPort bitsPort
      bitsPort echoSideOT_isPPT sideSaveAdv_isPPT sideSaveAdv_costBounded C
      (raScaleEnv_isPPT sfeBoolPartyPort bitsPort computable_bitsMsg)
      (raScaleEnv_hasPolyRequestCost sfeBoolPartyPort bitsPort computable_bitsMsg)⟩

/-! ### `Profile.execCut` bit-OT composition transfer -/

-- Unconditional composition-transfer instantiations over `(fot Bool).toProtocol` (including
-- `boundedEmulation_of_fot_of_boundedState` on `altPartyPort` applied to non-steady
-- `stateLoopAdv`).
private example :
    let srcD := composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
      stdRouted
    let Z := raScaleEnv deliverMsg
    let Zb : Environment 2 (SFEInput Bool) (SFEOutput Bool) (List Bool) (List Bool) :=
      raScaleEnv bitsMsg
    srcD.Eligible stdRouted dummy ∧
    (∀ C ∈ allCorrupt,
      (execCutTarget sfeBoolPartyPort fotBoolBackPort stdRouted).Tests sfeBoolPartyPort stdRouted
        (compSim simulator (hybridSim (dummyAdversary 2 _ _))) C Z ∧
      Negligible (fun κ => Game.advantage
        (Computational.sampled (exec proto dummy C Z) unaryDraw κ)
        (Computational.sampled (exec functionality.toProtocol
          (compSim simulator (hybridSim (dummyAdversary 2 _ _))) C Z) unaryDraw κ))) ∧
    Computational.EmulatesOn sfeBoolPartyPort bitsPort
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort bitsPort)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort bitsPort)
      proto functionality.toProtocol ∧
    Computational.BoundedEmulation altPartyPort bitsPort stdRealNet fotBoolBackPort
      proto functionality.toProtocol ∧
    (∃ S, ∀ C : Finset (Fin 2),
      IsPPT encBool (fun κ z => exec proto stateLoopAdv C Zb κ z) ∧
      IsPPT encBool (fun κ z => exec functionality.toProtocol S C Zb κ z)) := by
  intro srcD Z Zb
  let fotCut := Computational.Profile.execCut fotBoolPartyPort fotBoolBackPort
    fotBoolIdealNetPort (fot Bool).toProtocol
  have hself : Computational.Witness fotBoolPartyPort fotBoolIdealNetPort fotCut fotCut
      (fot Bool).toProtocol (fot Bool).toProtocol (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) :=
    ⟨⟨Adversary.isPPT_dummyAdversary 2 fotBoolIdealNetPort, trivial⟩,
      fun _ _ h => h, fun _ _ _ => Computational.Close.of_eval_eq fun _ _ => rfl⟩
  have hselfEm : Computational.EmulatesOn fotBoolPartyPort fotBoolIdealNetPort fotCut fotCut
      (fot Bool).toProtocol (fot Bool).toProtocol :=
    fun A hA => ⟨A, hA, fun _ _ h => h, fun _ _ _ => Computational.Close.of_eval_eq fun _ _ => rfl⟩
  have wd := execCut_dummy_witness_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort
    fotBoolBackPort fotBoolBackPort fotBool_isPPT.toProtocol hself rfl
  obtain ⟨certD⟩ := Adversary.isPPT_dummyAdversary 2 fotBoolIdealNetPort
  have hbe := boundedEmulation_of_fot_of_boundedState altPartyPort unitPort fotBoolPartyPort
    fotBoolBackPort fotBoolBackPort bitsPort fotBool_isPPT.toProtocol hself certD
    (Machine.isReplyBounded_id (n := 2) (WordInterface.net fotBoolIdealNetPort))
    (fun _ => 0) (.const 0) fun _ _ s y _ => by
      have hs : y.2 = s := @Subsingleton.elim PUnit _ y.2 s
      rw [hs]
      exact le_max_right _ _
  have hA := stateLoopAdv_isPPT (WordPort.sum altPartyPort stdRealNet)
  obtain ⟨S, _, heff⟩ := hbe.exists_efficient_exec stateLoopAdv hA
  have hZppt := raScaleEnv_isPPT sfeBoolPartyPort stdRouted (msg := deliverMsg) (.const _)
  have hZcost := raScaleEnv_hasPolyRequestCost sfeBoolPartyPort stdRouted (msg := deliverMsg)
    (.const _)
  have hBppt := raScaleEnv_isPPT altPartyPort bitsPort computable_bitsMsg
  have hBcost := raScaleEnv_hasPolyRequestCost altPartyPort bitsPort computable_bitsMsg
  exact ⟨composedExecCutSource_eligible_dummy sfeBoolPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort,
    fun C _ => ⟨wd.carry C Z ⟨hZppt, trivial, hZcost⟩,
      wd.close C Z ⟨hZppt, trivial, hZcost⟩ unaryDraw unaryDraw_isPPT⟩,
    execCut_emulatesOn_admissible_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort fotBoolBackPort bitsPort fotBool_isPPT.toProtocol hselfEm rfl,
    hbe,
    ⟨S, fun C => heff C Zb
      ⟨hBppt, execCap_compose_inOT_fot_of_cost altPartyPort stdRealNet bitsPort hA C hBcost⟩⟩⟩

-- Direct compatibility of `execCut_emulatesOn_admissible_of_fot` with any `BoundedEmulation` of
-- `fot Bool` (no extra simulator hypothesis).
private example {NQ NR Q R : Type} (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    (hπ : Computational.BoundedEmulation fotBoolPartyPort (WordPort.sum fotBoolPartyPort subNet)
      subNet fotBoolBackPort π (fot Bool).toProtocol) :
    Computational.EmulatesOn sfeBoolPartyPort ctl
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort subNet ctl)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort ctl)
      (compose inOT π) functionality.toProtocol :=
  execCut_emulatesOn_admissible_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort
    fotBoolBackPort subNet ctl hπ.real hπ.emulates rfl

-- Unconditional composition-transfer instantiations from uncapped `Profile.all` child targets
-- (passing `rfl` directly for `hpf`, and no `hpf` for `boundedEmulation_of_fot_of_boundedState`).
private example :
    Computational.Witness sfeBoolPartyPort stdRouted
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort stdRouted)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort stdRouted)
      proto functionality.toProtocol dummy (compSim simulator (hybridSim (dummyAdversary 2 _ _))) ∧
    Computational.EmulatesOn sfeBoolPartyPort bitsPort
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort bitsPort)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort bitsPort)
      proto functionality.toProtocol ∧
    Computational.BoundedEmulation altPartyPort bitsPort stdRealNet fotBoolBackPort
      proto functionality.toProtocol := by
  let fotCut := Computational.Profile.execCut fotBoolPartyPort fotBoolBackPort
    fotBoolIdealNetPort (fot Bool).toProtocol
  let fotAll : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) OTBackdoor) (RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
    Computational.Profile.all fotBoolIdealNetPort
  have hselfAll : Computational.Witness fotBoolPartyPort fotBoolIdealNetPort fotCut fotAll
      (fot Bool).toProtocol (fot Bool).toProtocol (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) :=
    ⟨⟨Adversary.isPPT_dummyAdversary 2 fotBoolIdealNetPort, trivial⟩,
      fun _ _ h => ⟨h.1, trivial⟩, fun _ _ _ => Computational.Close.of_eval_eq fun _ _ => rfl⟩
  have hselfEmAll : Computational.EmulatesOn fotBoolPartyPort fotBoolIdealNetPort fotCut fotAll
      (fot Bool).toProtocol (fot Bool).toProtocol :=
    fun A hA => ⟨A, hA, fun _ _ h => ⟨h.1, trivial⟩,
      fun _ _ _ => Computational.Close.of_eval_eq fun _ _ => rfl⟩
  obtain ⟨certD⟩ := Adversary.isPPT_dummyAdversary 2 fotBoolIdealNetPort
  exact ⟨execCut_dummy_witness_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort fotBoolBackPort fotBool_isPPT.toProtocol hselfAll rfl,
    execCut_emulatesOn_admissible_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort fotBoolBackPort bitsPort fotBool_isPPT.toProtocol hselfEmAll rfl,
    boundedEmulation_of_fot_of_boundedState altPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort fotBoolBackPort bitsPort fotBool_isPPT.toProtocol hselfAll certD
      (Machine.isReplyBounded_id (n := 2) (WordInterface.net fotBoolIdealNetPort))
      (fun _ => 0) (.const 0) fun _ _ s y _ => by
        have hs : y.2 = s := @Subsingleton.elim PUnit _ y.2 s
        rw [hs]
        exact le_max_right _ _⟩

-- Generic compatibility over arbitrary (possibly infinite-reply) `subNet` with uncapped
-- `Profile.all` child targets (including `withAdversaryCap`-source dummy witnesses in the style of
-- `pvwOTDummyWitness_of_ddh`, with no child-target `ExecCap`) and arbitrary `pf` for
-- `boundedEmulation_of_fot_of_boundedState`.
private example {NQ NR Q R : Type} (subNet : WordPort NQ NR) (ctl : WordPort Q R)
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR}
    {S : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    {pf : Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      (RoutedNetQ 2 (OTInput Bool) NQ) (RoutedNetR (OTOutput Bool) NR)}
    (hπ : π.IsPPT fotBoolPartyPort subNet)
    (hwAll : Computational.Witness fotBoolPartyPort (WordPort.sum fotBoolPartyPort subNet)
      ((Computational.Profile.all (WordPort.sum fotBoolPartyPort subNet)).withAdversaryCap
        fotBoolPartyPort (WordPort.sum fotBoolPartyPort subNet))
      (Computational.Profile.all fotBoolIdealNetPort)
      π (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (hemAll : Computational.EmulatesOn fotBoolPartyPort (WordPort.sum fotBoolPartyPort subNet)
      (Computational.Profile.execCut fotBoolPartyPort subNet
        (WordPort.sum fotBoolPartyPort subNet) π)
      (Computational.Profile.all fotBoolIdealNetPort)
      π (fot Bool).toProtocol)
    (hwAny : Computational.Witness fotBoolPartyPort (WordPort.sum fotBoolPartyPort subNet)
      (Computational.Profile.execCut fotBoolPartyPort subNet
        (WordPort.sum fotBoolPartyPort subNet) π)
      pf π (fot Bool).toProtocol (dummyAdversary 2 _ _) S)
    (certS : PPTCertificate S (WordInterface.net fotBoolIdealNetPort)
      (WordInterface.net (WordPort.sum fotBoolPartyPort subNet)))
    (hSR : Machine.IsReplyBounded S (WordInterface.net fotBoolIdealNetPort)
      (WordInterface.net (WordPort.sum fotBoolPartyPort subNet)))
    (B : PPTParam 2 → ℕ) (hB : PolyBounded (fun p => (encPPTParam 2 p).length) B)
    (hstate : ∀ (p : PPTParam 2) q s y,
      y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net fotBoolIdealNetPort)
        p.replyBound (((S p.secParam p.corrupted).handle q).run s)) →
      ((certS.codec p.secParam p.corrupted).enc y.2).length ≤
        max (B p) ((certS.codec p.secParam p.corrupted).enc s).length) :
    let outer := Computational.outerNetPort sfeBoolPartyPort unitPort fotBoolPartyPort subNet
    Computational.Witness sfeBoolPartyPort outer
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort subNet outer)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort outer)
      (compose inOT π) functionality.toProtocol
      (dummyAdversary 2 _ _) (compSim simulator (hybridSim S)) ∧
    Computational.EmulatesOn sfeBoolPartyPort ctl
      (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort subNet ctl)
      (execCutTarget sfeBoolPartyPort fotBoolBackPort ctl)
      (compose inOT π) functionality.toProtocol ∧
    Computational.BoundedEmulation sfeBoolPartyPort ctl
      (WordPort.sum unitPort (WordPort.sum fotBoolPartyPort subNet)) fotBoolBackPort
      (compose inOT π) functionality.toProtocol :=
  ⟨execCut_dummy_witness_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort subNet hπ
      (hwAll.mono id (fun _ _ hZ => ⟨hZ.1, trivial, hZ.2.1⟩) fun _ _ _ h => h) rfl,
    execCut_emulatesOn_admissible_of_fot sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
      subNet ctl hπ hemAll rfl,
    boundedEmulation_of_fot_of_boundedState sfeBoolPartyPort unitPort fotBoolPartyPort
      fotBoolBackPort subNet ctl hπ hwAny certS hSR B hB hstate⟩

-- Direct `module`-mode checks for the promoted `{n}`-generalized shared helpers (including `n = 3`,
-- non-`Option` reply type `R`, and swapped-index `altPartyPort`).
private example {n : ℕ} {In Out NQ NR R : Type} [Finite In] [Finite Out] [Finite NR]
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NQ NR)
    (rawPort : WordPort (Fin n × In) R)
    (M : ℕ → Finset (Fin n) → Machine OracleSpec.empty (protocolSpec n In Out NQ NR))
    (C : Finset (Fin n)) (Z : Environment n In Out NQ NR)
    (C3 : Finset (Fin 3)) (Z3 : Environment 3 Bool Bool (List Bool) (List Bool)) :
    Computational.AdversaryCap party net net (dummyAdversary n NQ NR) C Z ∧
    Computational.AdversaryCap (WordPort.party (n := 3) boolPort) bitsPort bitsPort
      (dummyAdversary 3 (List Bool) (List Bool)) C3 Z3 ∧
    Machine.IsReplyBounded M WordInterface.empty (WordInterface.protocol party net) ∧
    ComputableInPolyTime (fun w => (rawPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)) ∧
    ComputableInPolyTime (fun w => (altPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
  let _ : Finite (SFEInput Bool) := Finite.of_equiv _ (sfeInputEquiv Bool).symm
  ⟨Computational.adversaryCap_dummy party net C Z,
    Computational.adversaryCap_dummy (WordPort.party (n := 3) boolPort) bitsPort C3 Z3,
    Machine.isReplyBounded_protocol_of_finite M WordInterface.empty party net,
    WordPort.computable_partyIndex_of_finite rawPort,
    WordPort.computable_partyIndex_of_finite altPartyPort⟩

/-! ### `#10521` echo-doubling separation -/

private abbrev echo : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool)
    ProtocolNetQ ProtocolNetR (List Bool) (List Bool) :=
  doublingAdv _ _

-- Uncapped `Profile.all` and `computationallyRealizes_receiverAnd` accept `(echo, feedbackEnv)`
-- (and `ProtocolCap` holds on both sides), whereas `execCutTarget`, `execCutSource`,
-- `composedExecCutSource`, and `Profile.execCut` all reject `feedbackEnv` across every `C`.
private example (C : Finset (Fin 2)) :
    let src := execCutSource sfeBoolPartyPort stdRealNet bitsPort
    let csrc := composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
      bitsPort
    let tgt := execCutTarget sfeBoolPartyPort fotBoolBackPort bitsPort
    let Sim := compSim simulator echo
    src.Eligible bitsPort echo ∧ csrc.Eligible bitsPort echo ∧
    (Computational.Profile.all stdRouted).Tests sfeBoolPartyPort bitsPort echo C feedbackEnv ∧
    (Computational.Profile.all stdIdeal).Tests sfeBoolPartyPort bitsPort Sim C feedbackEnv ∧
    (∃ S, Computational.Close (exec proto echo C feedbackEnv)
      (exec functionality.toProtocol S C feedbackEnv)) ∧
    Computational.ProtocolCap sfeBoolPartyPort stdRealNet proto echo C feedbackEnv ∧
    Computational.ProtocolCap sfeBoolPartyPort fotBoolBackPort functionality.toProtocol
      Sim C feedbackEnv ∧
    ¬ tgt.Tests sfeBoolPartyPort bitsPort Sim C feedbackEnv ∧
    ¬ src.Tests sfeBoolPartyPort bitsPort echo C feedbackEnv ∧
    ¬ csrc.Tests sfeBoolPartyPort bitsPort echo C feedbackEnv ∧
    ¬ (Computational.Profile.execCut sfeBoolPartyPort stdRealNet bitsPort proto).Tests
      sfeBoolPartyPort bitsPort echo C feedbackEnv ∧
    ¬ Nonempty (Computational.Witness sfeBoolPartyPort bitsPort
      (Computational.Profile.all stdRouted) tgt proto functionality.toProtocol echo Sim) := by
  intro src csrc tgt Sim
  have hE := doublingAdv_isPPT stdRouted
  have hfb : (feedbackEnv : Environment 2 (SFEInput Bool) (SFEOutput Bool) _ _).IsPPT
      sfeBoolPartyPort bitsPort := feedbackEnv_isPPT
  have hrejR : ¬ Computational.AdversaryCap sfeBoolPartyPort stdRouted bitsPort echo C
      feedbackEnv := not_adversaryCap_feedbackEnv C fun _ _ _ => ⟨PUnit.unit, rfl⟩
  have hrejI : ¬ tgt.Tests sfeBoolPartyPort bitsPort Sim C feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv (S := Sim) C (fun _ _ ⟨_, s₂⟩ => ⟨(PUnit.unit, s₂), by
      simp only [Sim, compSim, Machine.comp, StateT.run, Machine.runFrom]
      rfl⟩) h.2.1
  obtain ⟨S, _, hcl⟩ := (computationallyRealizes_receiverAnd sfeBoolPartyPort stdRealNet
    fotBoolBackPort bitsPort).simulate echo hE
  exact ⟨⟨hE, trivial⟩, ⟨hE, doublingAdv_steady stdRouted⟩, ⟨hfb, trivial⟩, ⟨hfb, trivial⟩,
    ⟨S, hcl C feedbackEnv hfb⟩,
    protocolCap_compose_inOT_fot sfeBoolPartyPort stdRealNet echo C feedbackEnv,
    protocolCap_functionality sfeBoolPartyPort fotBoolBackPort Sim C feedbackEnv,
    hrejI, fun h => hrejR h.2.2,
    fun h => hrejR (execCap_compose_inOT_fot_of_cost sfeBoolPartyPort stdRealNet bitsPort
      hE C h.2.2).1,
    fun h => hrejR h.2.1,
    fun ⟨w⟩ => hrejI (w.carry C feedbackEnv ⟨hfb, trivial⟩)⟩

-- Paired with the `HasPolyRequestCost` scaling environment `raScaleEnv bitsMsg`, the same `echo`
-- adversary IS admitted by `execCutSource`, `composedExecCutSource`, and `execCutTarget`.
private example :
    let Z := raScaleEnv bitsMsg
    let csrc := composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort
      bitsPort
    let tgt := execCutTarget sfeBoolPartyPort fotBoolBackPort bitsPort
    ∀ C ∈ allCorrupt,
      csrc.Tests sfeBoolPartyPort bitsPort echo C Z ∧
      tgt.Tests sfeBoolPartyPort bitsPort (compSim simulator echo) C Z ∧
      IsPPT encBool (fun κ z => exec proto echo C Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec functionality.toProtocol (compSim simulator echo) C Z κ z) := by
  intro Z csrc tgt C _
  have hE := doublingAdv_isPPT stdRouted
  have hZppt := raScaleEnv_isPPT sfeBoolPartyPort bitsPort computable_bitsMsg
  have hZcost := raScaleEnv_hasPolyRequestCost sfeBoolPartyPort bitsPort computable_bitsMsg
  have hZ : (execCutSource sfeBoolPartyPort stdRealNet bitsPort).Tests
      sfeBoolPartyPort bitsPort echo C Z :=
    ⟨hZppt, trivial, (execCap_compose_inOT_fot_of_cost sfeBoolPartyPort stdRealNet bitsPort
      hE C hZcost).1⟩
  have w := execCut_witness sfeBoolPartyPort stdRealNet fotBoolBackPort bitsPort ⟨hE, trivial⟩
  exact ⟨⟨hZppt, trivial, hZcost⟩, w.carry C Z hZ,
    isPPT_real_exec_execCut sfeBoolPartyPort stdRealNet bitsPort ⟨hE, trivial⟩ C hZ,
    isPPT_ideal_exec_execCut sfeBoolPartyPort stdRealNet bitsPort ⟨hE, trivial⟩ C hZ⟩

/-! ### Unmasked-receiver non-vacuity refutations (`inOTNoRecvMask` at `C = {0}`) -/

private theorem noRecvMaskSepEnv_isPPT :
    noRecvMaskSepEnv.IsPPT sfeBoolPartyPort stdRouted := by
  let iE := WordInterface.exec sfeBoolPartyPort stdRouted
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (stdRouted.query (.inr (.inr (.inl (0, .send ⟨true, false⟩)))))) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (sfeBoolPartyPort.query (1, .input false))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (stdRouted.query (.inr (.inr (.inr .deliver))))) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (.const (sfeBoolPartyPort.query (1, .query))) hlim
  have hfin : ComputableInPolyTime (fun w : List Bool =>
      decide (sfeBoolPartyPort.replyDecoder.decode w = some (.output true))) encBits encBool :=
    (ComputableInPolyTime.of_finite (encIn := sfeBoolPartyPort.reply) (encOut := encBool)
      fun o => decide (o = some (.output true))).comp
      sfeBoolPartyPort.replyDecoder.computableInPolyTime
  refine (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.map hfin)))).of_eq fun _ => ?_
  simp only [noRecvMaskSepEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    map_eq_bind_pure_comp, Function.comp_def]
  rfl

-- Omitting receiver `1`'s local mask breaks `EmulatesOn` (under both `execCutSource` and
-- `composedExecCutSource`), `BoundedEmulation`, and `Computational.Realizes` at `C = {0}`.
private example :
    let bad := compose inOTNoRecvMask (fot Bool).toProtocol
    let tgt := execCutTarget sfeBoolPartyPort fotBoolBackPort stdRouted
    ¬ Computational.EmulatesOn sfeBoolPartyPort stdRouted
        (execCutSource sfeBoolPartyPort stdRealNet stdRouted) tgt bad functionality.toProtocol ∧
    ¬ Computational.EmulatesOn sfeBoolPartyPort stdRouted
        (composedExecCutSource sfeBoolPartyPort unitPort fotBoolPartyPort fotBoolBackPort stdRouted)
        tgt bad functionality.toProtocol ∧
    ¬ Computational.BoundedEmulation sfeBoolPartyPort stdRouted stdRealNet fotBoolBackPort
        bad functionality.toProtocol ∧
    ¬ Computational.Realizes bad functionality sfeBoolPartyPort stdRouted stdRealNet
        fotBoolBackPort := by
  intro bad tgt
  have hD := execCutSource_eligible_dummy sfeBoolPartyPort stdRealNet
  have hZ := noRecvMaskSepEnv_isPPT
  have hZt := execCutSource_tests_dummy sfeBoolPartyPort stdRealNet {0} hZ
  have hZcost : HasPolyRequestCost sfeBoolPartyPort stdRouted noRecvMaskSepEnv :=
    ⟨fun _ => _, .const _, fun _ _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩
  have hbadCap : Computational.ProtocolCap sfeBoolPartyPort stdRealNet bad dummy {0}
      noRecvMaskSepEnv :=
    Computational.ReplyCap.of_global _ {0}
      (Machine.isReplyBounded_protocol_of_finite _ _ sfeBoolPartyPort stdRouted)
  have hrefute (S : ExecAdversary 2 (SFEInput Bool) (SFEOutput Bool) OTBackdoor OTBackdoorReply
      NetQ NetR) : ¬ Computational.Close (exec bad dummy {0} noRecvMaskSepEnv)
        (exec functionality.toProtocol S {0} noRecvMaskSepEnv) :=
    not_close_of_eval eval_exec_noRecvMaskSepEnv_real (eval_exec_noRecvMaskSepEnv_ideal S)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h dummy hD
    exact hrefute S (w.close {0} noRecvMaskSepEnv hZt)
  · obtain ⟨S, w⟩ := h dummy
      (composedExecCutSource_eligible_dummy sfeBoolPartyPort unitPort fotBoolPartyPort
        fotBoolBackPort)
    exact hrefute S (w.close {0} noRecvMaskSepEnv ⟨hZ, trivial, hZcost⟩)
  · obtain ⟨S, w⟩ := h.emulates dummy hD
    exact hrefute S (w.close {0} noRecvMaskSepEnv ⟨hZ, hZt.2.2, hbadCap⟩)
  · obtain ⟨S, _, hcl⟩ := h.simulate dummy hD.1
    exact hrefute S (hcl {0} noRecvMaskSepEnv hZ)

end CslibFrontierTests.Crypto.ReceiverAndExecCutTests

/-!
## Uniform circuit-family `n`-party malicious GMW over Dolev–Strong and bit OT

Strict `module`-mode client tests for `MaliciousGMWCircuitFamilyOfDolevStrongBitOT`, exercising all
33 public declarations across positive multi-party circuit families, computability, port round-trips
and dual-slot expansion, `n = 0` and `n = 1` exactness, `∅` and `Finset.univ` bounds, all eight
`n = 3` corruption sets (including non-downward-closed `{1}`), uncharged private coins, threshold
rejection (`|Cset| > t` with `Cset ≠ Finset.univ`), a non-steady reply-storing adversary with a
`(κ, z)`-scaling environment (and profile incomparability at `{1}`), the `#10521` echo-doubling
separation, and a premature-output broken-protocol refutation.
-/

namespace CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyOfDolevStrongBitOTTests

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.DolevStrong Cslib.Probability Turing.MultiTapeTM
open FSFECircuitFamilyTests (bitwiseAndOrFamily computable_bitwiseAndOrFamily_code
  growingNotFamily computable_growingNotFamily_code computable_succ_unary)
open MaliciousGMW2OfBitOTTests (unaryDraw unaryDraw_isPPT not_close_of_eval)
open MaliciousGMW2OfBitOTExecCutTests (bitsPort)
open MaliciousGMW2CircuitFamilyOfHCom2Tests (scaleEnv scaleEnv_isPPT scaleEnv_hasPolyRequestCost
  earlyPoll earlyPoll_tests eval_run_earlyPoll exec_andOrSFE_earlyPoll doublingAdv doublingAdv_isPPT
  doublingAdv_steady feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv)
open ReceiverAndExecCutTests (iterQuery le_of_iterQuery_cost isOraclePPTOn_iterQuery bitsMsg
  computable_bitsMsg)
open scoped NNReal

private abbrev width (κ : ℕ) : ℕ := κ + 1

private abbrev NetQ (n : ℕ) : Type := Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ n
private abbrev NetR (n : ℕ) : Type := Unit ⊕ AuthGMWOfDolevStrongBitOTRealR n
private abbrev RealQ (n : ℕ) : Type := RoutedNetQ n (SFEInput (List Bool)) (NetQ n)
private abbrev RealR (n : ℕ) : Type := RoutedNetR (SFEOutput (List Bool)) (NetR n)

private abbrev slot1 (n : ℕ) : Fin (pairCount n + 2) := (0 : Fin (pairCount n + 1)).succ

/-- 3-party 2-gate Boolean circuit computing `(x₀ ∧ x₁) ∧ x₂` for every party. -/
private def and3Circuit : Circuit Boolean.signature (3 * 1) (3 * 1) where
  size := 2
  program :=
    let p1 : Program Boolean.signature (3 * 1) 1 :=
      Program.empty.gate ⟨.and, fun j => if j = 0 then .input 0 else .input 1⟩
    p1.gate ⟨.and, fun j => if j = 0 then .gate 0 else .input 2⟩
  outputs _ := .gate 1

-- Computability witnesses: protocol, simulator, and call-indexed source are not `noncomputable`.
private def proto31 :=
  maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 1 width width (growingNotFamily 3)
private def sim31 :=
  maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 1 width width (growingNotFamily 3)
private def callSrc31 :=
  maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 bitsPort

/-- Round-advance query to outer slot `0`'s `DolevStrong.fMultiSyncSigWord` instance. -/
private def outerDSQuery {n : ℕ} (i : Fin n) : RealQ n :=
  .inr (.inr (.inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))))

/-- Round-advance query to slot `1`'s inner slot `0` `DolevStrong.fMultiSyncSigWord` instance. -/
private def innerDSQuery {n : ℕ} (i : Fin n) : RealQ n :=
  .inr (.inr (.inr (.sub (slot1 n) (.inr (.sub 0 (.inr (.inr (.inr (⟨0, i⟩, .advanceRound)))))))))

/-- Receiver choice to a party-swapped `fot Bool` leaf inside slot `1`'s first pairwise
`hCom2BitOTWordProtocol` session. -/
private def comBitOTQuery : RealQ 3 :=
  .inr (.inr (.inr (.sub (slot1 3) (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ
    (.inr (.sub 1 (.inr (.sub 0 (.inr (.sub 0 (.inl (1, .choose true)))))))))))))

/-- Receiver choice to a `fot Bool` leaf inside the first pairwise `hComMulWordProtocolOfBitOT`
dynamic string-OT slot. -/
private def mulBitOTQuery : RealQ 3 :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ
    (.inr (.sub 1 (.inr (.sub ⟨⟨0, 1, 2, 3⟩, 0, 0⟩ (.inr (.sub 0 (.inl (1, .choose true)))))))))))

/-- Receiver choice to a `fot Bool` leaf inside the first pairwise `hComMulWordProtocolOfBitOT`
committed-AND slot. -/
private def andBitOTQuery : RealQ 3 :=
  .inr (.inr (.inr (.sub (⟨0, by decide⟩ : Fin (pairCount 3)).succ.succ
    (.inr (.sub 0 (.inr (.inr (.inr (.sub 0 (.inr (.sub 0
      (.inr (.sub 0 (.inl (1, .choose false)))))))))))))))

/-! ### Port round-trips, dual-slot separation, and positive multi-party certificates -/

-- Routed port round-trips at `n = 1` and `n = 3`, distinct encodings for the two separate
-- Dolev–Strong slots and `fot Bool` leaves, and sanity check on the computable bindings.
private example :
    let p1 := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 1
    let p3 := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let r3 : RealR 3 := .inl (some (.output [true, false]))
    p1.queryDecoder.decode (p1.query (outerDSQuery 0)) = outerDSQuery 0 ∧
      p1.queryDecoder.decode (p1.query (innerDSQuery 0)) = innerDSQuery 0 ∧
      p1.query (outerDSQuery 0) ≠ p1.query (innerDSQuery 0) ∧
      p3.queryDecoder.decode (p3.query comBitOTQuery) = comBitOTQuery ∧
      p3.queryDecoder.decode (p3.query mulBitOTQuery) = mulBitOTQuery ∧
      p3.queryDecoder.decode (p3.query andBitOTQuery) = andBitOTQuery ∧
      p3.replyDecoder.decode (p3.reply r3) = r3 ∧
      p3.query (outerDSQuery 0) ≠ p3.query (innerDSQuery 0) ∧
      callSrc31.adversary =
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible
          bitsPort := by
  refine ⟨Decoder.decode_enc _ _, Decoder.decode_enc _ _, fun h => ?_,
    Decoder.decode_enc _ _, Decoder.decode_enc _ _, Decoder.decode_enc _ _,
    Decoder.decode_enc _ _, fun h => ?_, rfl⟩
  · have heq := (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 1).query.injective h
    simp only [outerDSQuery, innerDSQuery, slot1, Sum.inr.injEq] at heq
    cases heq
  · have heq := (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3).query.injective h
    simp only [outerDSQuery, innerDSQuery, slot1, Sum.inr.injEq] at heq
    cases heq

private theorem family_certs (n t : ℕ) [NeZero n] {wIn wOut : ℕ → ℕ}
    (C : (κ : ℕ) → Circuit Boolean.signature (n * wIn κ) (n * wOut κ))
    (hwIn : ComputableInPolyTime wIn encUnary encUnary)
    (hC : ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode)
    {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT n t wIn wOut C
    let F := (fsfeCircuitFamily n wIn wOut C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t wIn wOut C
    P.IsPPT (sfeFamilyPartyPort n)
        (WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
          (authGMWOfDolevStrongBitOTRealNetPort n)) ∧
      Sim.IsPPT (sfeFamilyIdealNetPort n) port ∧
      (compSim Sim (dummyAdversary n _ _)).IsPPT (sfeFamilyIdealNetPort n) port ∧
      Computational.ConcreteEmulates
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource n t ctl)
        (maliciousGMWCircuitFamilyCallTarget n ctl) P F (fun _ q => q)
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource n t ctl)
        (maliciousGMWCircuitFamilyTarget n AdvQ AdvR) P F ∧
      Computational.EmulatesOn (sfeFamilyPartyPort n) ctl
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource n t ctl)
        (maliciousGMWCircuitFamilyExecCutTarget n wIn wOut C ctl) P F ∧
      Negligible (fun κ =>
        maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n wIn wOut C κ (κ + 1)) :=
  have hD := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy n t
  ⟨maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_isPPT n t C hwIn hC,
    maliciousGMWCircuitFamilySimOfDolevStrongBitOT_isPPT n t C hwIn hC,
    isPPT_compSim_maliciousGMWCircuitFamilySimOfDolevStrongBitOT n t C hwIn hC hD.2,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteEmulates_of_syncBarrier_of_card_le
      n t C hwIn hC ctl,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_of_syncBarrier_of_card_le
      n t C hwIn hC ctl,
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_emulatesOn_execCut_of_syncBarrier_of_card_le
      n t C hwIn hC ctl,
    negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr n C
      (polynomiallyBounded_gmwCircuitFamilyCap n hwIn hC) (by fun_prop)⟩

-- Positive instances on `growingNotFamily` across `(1, 0), (2, 0), (2, 1), (3, 1), (3, 2)`.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (family_certs 1 0 (growingNotFamily 1) computable_succ_unary
    (computable_growingNotFamily_code 1) ctl) <|
  And.intro (family_certs 2 0 (growingNotFamily 2) computable_succ_unary
    (computable_growingNotFamily_code 2) ctl) <|
  And.intro (family_certs 2 1 (growingNotFamily 2) computable_succ_unary
    (computable_growingNotFamily_code 2) ctl) <|
  And.intro (family_certs 3 1 (growingNotFamily 3) computable_succ_unary
    (computable_growingNotFamily_code 3) ctl)
    (family_certs 3 2 (growingNotFamily 3) computable_succ_unary
      (computable_growingNotFamily_code 3) ctl)

-- Positive instances on 2-party growing AND/OR, 3-party AND, and 3-party zero-output families.
private example {AdvQ AdvR : Type} (ctl : WordPort AdvQ AdvR) :=
  And.intro (family_certs 2 1 bitwiseAndOrFamily computable_succ_unary
    computable_bitwiseAndOrFamily_code ctl) <|
  And.intro (family_certs 3 1 (fun _ => and3Circuit) (.const 1) (.const and3Circuit.code) ctl) <|
  And.intro (family_certs 3 2 (fun _ => and3Circuit) (.const 1) (.const and3Circuit.code) ctl)
    (family_certs 3 1 (wIn := width) (wOut := fun _ => 0)
      (fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩) computable_succ_unary
      ((ComputableInPolyTime.const (([], []) : Cslib.Complexity.CircuitCode)).of_enc_eq
        fun _ => rfl) ctl)

/-! ### Dual-slot expansion, `n = 0` and `n = 1` exactness, and error ordering -/

-- `n = 0` boundary: zero error, exact simulation, dual-slot expansion, negligibility under
-- exponential `wOut`, and emptiness of total party and slot-`0` backdoor word ports.
private example {AdvQ AdvR : Type} (t κ q : ℕ) (z : List Bool) (Cset : Finset (Fin 0))
    (A : ExecAdversary 0 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 0) (NetR 0) AdvQ AdvR)
    (Z : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 0) (RealR 0)) :
    let wIn : ℕ → ℕ := fun _ => 0
    let wOut : ℕ → ℕ := fun k => 2 ^ k
    let C : (k : ℕ) → Circuit Boolean.signature (0 * wIn k) (0 * wOut k) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 0 t wIn wOut C
    let F := (fsfeCircuitFamily 0 wIn wOut C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 0 t wIn wOut C
    maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 0 wIn wOut C κ q = 0 ∧
      (exec P (dummyAdversary 0 _ _) Cset ZD κ z).eval = (exec F Sim Cset ZD κ z).eval ∧
      (exec P A Cset Z κ z).eval = (exec F (compSim Sim A) Cset Z κ z).eval ∧
      Negligible (fun k =>
        maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 0 wIn wOut C k (k + 1)) ∧
      IsEmpty (WordPort (Fin 0 × SFEInput (List Bool)) (Option (SFEOutput (List Bool)))) ∧
      IsEmpty (WordPort (AuthGMWOfDolevStrongBitOTSubBackQ 0 0) (DSFullNetR 0 (List Bool))) := by
  intro wIn wOut C P F Sim
  have hp0 : pairCount 0 = 0 := by decide
  exact ⟨by
      simp [maliciousGMWCircuitFamilyOfDolevStrongBitOTErr, authGMWOfBCBitOTErr,
        authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr, hp0],
    eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one (Nat.zero_le 1) t
      wIn wOut C Cset ZD κ z,
    eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_eq_of_le_one (Nat.zero_le 1) t
      wIn wOut C A Cset Z κ z,
    negligible_maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 0 C
      ((PolynomiallyBounded.const 2).mono_of_le fun _ => by
        simp [gmwCircuitFamilyCap, gmwCapVal_eq, gmwOutBase_eq, C]) (by fun_prop),
    ⟨fun p => (p.queryDecoder.decode []).1.elim0⟩,
    ⟨fun p => (multiDSFullNetQEquiv 0 (p.queryDecoder.decode [])).1.sender.elim0⟩⟩

-- `n = 1` exactness for an arbitrary (possibly non-uniform) circuit family and any `t`, plus
-- dual-slot expansion at `n = 0`, `n = 1`, and above-threshold `(n = 3, t = 1, Cset = {0, 1})`.
private example {AdvQ AdvR : Type} (t κ : ℕ) (z : List Bool) (wIn wOut : ℕ → ℕ)
    (C₁ : (k : ℕ) → Circuit Boolean.signature (1 * wIn k) (1 * wOut k))
    (Cset₁ : Finset (Fin 1))
    (A₁ : ExecAdversary 1 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 1) (NetR 1) AdvQ AdvR)
    (Z₁ : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD₁ : Environment 1 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 1) (RealR 1))
    (Z₀ : Environment 0 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 0) (RealR 0))
    (A₃ : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 3) (NetR 3) AdvQ AdvR)
    (Z₃ : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR) :=
  And.intro (eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_eq_of_le_one le_rfl t
    wIn wOut C₁ Cset₁ ZD₁ κ z) <|
  And.intro (eval_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_eq_of_le_one le_rfl t
    wIn wOut C₁ A₁ Cset₁ Z₁ κ z) <|
  And.intro (eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose 0 0 width
    width (growingNotFamily 0) (dummyAdversary 0 _ _) ∅ Z₀ κ z) <|
  And.intro (eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose 1 t wIn wOut
    C₁ A₁ Cset₁ Z₁ κ z)
    (eval_exec_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_eq_compose 3 1 width width
      (growingNotFamily 3) A₃ {0, 1} Z₃ κ z)

private theorem cap_growingNot (n κ : ℕ) :
    gmwCircuitFamilyCap n width width (growingNotFamily n) κ = 6 * (n * (κ + 1)) + 2 := by
  rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase, Circuit.length_code_fst]
  simp only [Circuit.code, List.length_ofFn, growingNotFamily, width]
  omega

private theorem err_growingNot3_120 :
    let cap := gmwCircuitFamilyCap 3 width width (growingNotFamily 3)
    let eu : ℝ≥0 := (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120)
    let base := authGMWOfBitOTBaseErr 3 cap 120
    let tot := maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 3 width width
      (growingNotFamily 3) 120 4
    0 < eu ∧ eu < base ∧ base < tot ∧ tot < 1 := by
  have hp3 : pairCount 3 = 3 := by decide
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 2180) :
      0 < (pairCount 3 : ℝ≥0) *
          ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120) ∧
        (pairCount 3 : ℝ≥0) *
          ((mulExtCap (authGMWPairCap cap) 120 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 120) <
            authGMWOfBitOTBaseErr 3 cap 120 ∧
        authGMWOfBitOTBaseErr 3 cap 120 <
          authGMWOfBCBitOTErr 3 cap 120 (ucAbsorbBound 4 (cap 120 + 3 * (121 + 1))) ∧
        authGMWOfBCBitOTErr 3 cap 120 (ucAbsorbBound 4 (cap 120 + 3 * (121 + 1))) < 1 := by
    simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp3, hcap]
    norm_num
  exact hnum _ (by simpa using cap_growingNot 3 120)

private theorem err_andOr2_120_lt_one :
    maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 2 width width bitwiseAndOrFamily 120 0 < 1 := by
  have hp2 : pairCount 2 = 1 := by decide
  have hcap2 : gmwCircuitFamilyCap 2 width width bitwiseAndOrFamily 120 = 1454 := by
    rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
      Circuit.length_code_fst]
    simp only [Circuit.code, List.length_ofFn, bitwiseAndOrFamily, width]
  have hnum (cap : ℕ → ℕ) (hcap : cap 120 = 1454) :
      authGMWOfBCBitOTErr 2 cap 120 (ucAbsorbBound 0 (cap 120 + 2 * (121 + 1))) < 1 := by
    simp only [authGMWOfBCBitOTErr, authGMWOfBitOTBaseErr, authGMWBitOTComErr,
      authGMWOfHCom2OTBaseErr, hComMulOfHCom2Err, authGMWWordErr, hComMulBitOTOTErr, hComMulOTErr,
      hComMulOTCalls, hComMulBitOTSlotSimBudget, ucAbsorbBound, authGMWBCHybridBudget,
      authGMWHybridBudget, authGMWMultiCap, mpGMWMultiStride, authGMWPairCap, mpGMWPairStride,
      mulExtCap, mulSlotStride, mulOTLen, mulCheckReps, hp2, hcap]
    norm_num
  exact hnum _ hcap2

-- At `n = 1` the uniform bound is strictly positive (so `eq_of_le_one` is strictly sharper), and
-- at `n = 3` an exponential-width family (`wIn κ = 2 ^ κ`) makes the error non-negligible.
private example (q : ℕ) :
    let cap1 := gmwCircuitFamilyCap 1 width width (growingNotFamily 1)
    let wExp : ℕ → ℕ := fun k => 2 ^ k
    let Cexp : (k : ℕ) → Circuit Boolean.signature (3 * wExp k) (3 * 0) :=
      fun _ => ⟨.empty, fun u => absurd u.isLt (by simp)⟩
    maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 1 width width (growingNotFamily 1) 120 q =
        authGMWOfBitOTBaseErr 1 cap1 120 ∧
      0 < authGMWOfBitOTBaseErr 1 cap1 120 ∧
      ¬ Negligible (fun k =>
        maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 3 wExp (fun _ => 0) Cexp k 0) := by
  intro cap1 wExp Cexp
  have hp1 : pairCount 1 = 0 := by decide
  have hc1 : cap1 120 = 728 := by simpa [cap1] using cap_growingNot 1 120
  refine ⟨by simp [maliciousGMWCircuitFamilyOfDolevStrongBitOTErr, authGMWOfBCBitOTErr,
      cap1, hp1], ?_, fun hneg => ?_⟩
  · simp only [authGMWOfBitOTBaseErr, authGMWBitOTComErr, authGMWOfHCom2OTBaseErr, authGMWWordErr,
      authGMWMultiCap, mpGMWMultiStride, hp1, hc1]
    norm_num
  · refine not_negligible_const (c := 15) (by norm_num) (negligible_of_le hneg fun k => ?_)
    have hcapk : 2 ^ k ≤ gmwCircuitFamilyCap 3 wExp (fun _ => 0) Cexp k := by
      rw [gmwCircuitFamilyCap_eq_code, gmwCodeCap, gmwCodeOutBase, gmwGateBase,
        Circuit.length_code_fst]
      simp only [Circuit.code, List.length_ofFn, wExp, Cexp]
      omega
    have hpow : (2 : ℝ≥0) ^ k * (2 : ℝ≥0)⁻¹ ^ (k + 1) = (2 : ℝ≥0)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hfac : (30 : ℝ≥0) ≤ ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) := by
      exact_mod_cast (by omega : 30 ≤ 3 * (3 - 1) * (k + 5))
    have hle : (15 : ℝ≥0) ≤ authGMWWordErr 3 (gmwCircuitFamilyCap 3 wExp (fun _ => 0) Cexp) k := by
      calc (15 : ℝ≥0) = (2 : ℝ≥0) ^ k * 30 * (2 : ℝ≥0)⁻¹ ^ (k + 1) := by
              rw [mul_right_comm, hpow]
              norm_num
        _ ≤ (gmwCircuitFamilyCap 3 wExp (fun _ => 0) Cexp k : ℝ≥0) *
              ((3 * (3 - 1) * (k + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (k + 1) :=
              mul_le_mul' (mul_le_mul' (by exact_mod_cast hcapk) hfac) le_rfl
        _ = _ := rfl
    exact hle.trans ((le_add_of_nonneg_left zero_le).trans
      ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)))

/-! ### Interactive 3-party probes, all eight corruption sets, and threshold rejection -/

private theorem computable_sfeIn (n : ℕ) [NeZero n] {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} {κ : α → ℕ} (hb : ComputableInPolyTime b enc encBool)
    (hκ : ComputableInPolyTime κ enc encUnary) (i : Fin n) :
    ComputableInPolyTime (fun a => (sfeFamilyPartyPort n).query
      (i, .input (b a :: List.replicate (κ a) true))) enc encBits := by
  have hval : ComputableInPolyTime (fun a => b a :: List.replicate (κ a) true) enc encBits :=
    (hb.encoding_comp.bitsAppend hκ.encoding_comp).of_enc_eq fun _ => rfl
  have h : ComputableInPolyTime (fun a => SFEInput.input (b a :: List.replicate (κ a) true)) enc
      sfeFamilyInputPort.query :=
    ((ComputableInPolyTime.optionSome encBits).comp hval).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.const i).prod h).encoding_comp

/-- 4-call 3-party interactive environment submitting a `(κ + 1)`-bit input for party `0`, probing
both separate `DolevStrong.fMultiSyncSigWord` slots and a `fot Bool` leaf, and returning `z`'s head
bit. -/
private def dsPollEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (RealQ 3) (RealR 3) := fun κ z => do
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RealQ 3) (RealR 3))
    (.inl ((0 : Fin 3), .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RealQ 3) (RealR 3))
    (.inr (outerDSQuery 0))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RealQ 3) (RealR 3))
    (.inr (innerDSQuery 0))
  let _ ← ProbOracleComp.query (spec := execSpec 3 _ _ (RealQ 3) (RealR 3))
    (.inr mulBitOTQuery)
  pure (z.headD false)

private theorem dsPollEnv_isExtQueryBounded (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (dsPollEnv κ z) 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem dsPollEnv_isPPT :
    dsPollEnv.IsPPT (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3) := by
  let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
  let iE := WordInterface.exec (sfeFamilyPartyPort 3) port
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeIn 3 hb hκ 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (outerDSQuery 0))) hlim
  have hq₃ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query (innerDSQuery 0))) hlim
  have hq₄ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (.const (port.query mulBitOTQuery)) hlim
  refine (hq₁.seq (hq₂.seq (hq₃.seq (hq₄.seq hb.isOraclePPTOn)))).of_eq fun _ => ?_
  simp only [dsPollEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    bind_map_left]
  rfl

private theorem dsPollEnv_hasPolyCost :
    HasPolyRequestCost (sfeFamilyPartyPort 3)
      (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3) dsPollEnv := by
  let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
  have _ := computable_sfeIn 3 (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) (.fst _ _) 0
  exact ⟨fun p => ((sfeFamilyPartyPort 3).query
        ((0 : Fin 3), .input (p.2.headD false :: List.replicate p.1 true))).length + 1 +
      ((port.query (outerDSQuery 0)).length + 1 +
      ((port.query (innerDSQuery 0)).length + 1 +
      ((port.query mulBitOTQuery).length + 1 + 0))), by realize_ppt,
    fun _ _ => (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- Interactive closeout at `(n = 3, t)` for any threshold-admissible `Cset`, instantiated below at
-- `(3, 1, {1})` (non-downward-closed), `(3, 1, Finset.univ)`, and `(3, 2, Cset)` for all `Cset`.
private theorem closeout3 (t : ℕ) (Cset : Finset (Fin 3))
    (hCt : Cset.card ≤ t ∨ Cset = Finset.univ) :
    let C := growingNotFamily 3
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 t width width C
    let F := (fsfeCircuitFamily 3 width width C).toProtocol
    let Sim := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 t width width C
    let D := dummyAdversary 3 (RealQ 3) (RealR 3)
    let advD (κ : ℕ) := Game.advantage (Computational.sampled (exec P D Cset dsPollEnv) unaryDraw κ)
      (Computational.sampled (exec F Sim Cset dsPollEnv) unaryDraw κ)
    let advC (κ : ℕ) := Game.advantage (Computational.sampled (exec P D Cset dsPollEnv) unaryDraw κ)
      (Computational.sampled (exec F (compSim Sim D) Cset dsPollEnv) unaryDraw κ)
    advD 120 < 1 ∧ advC 120 < 1 ∧ Negligible advD ∧ Negligible advC ∧
      (maliciousGMWCircuitFamilyTarget 3 (RealQ 3) (RealR 3)).Tests (sfeFamilyPartyPort 3) port Sim
        Cset dsPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 width width C port).Tests (sfeFamilyPartyPort 3)
        port Sim Cset dsPollEnv ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 width width C port).Tests (sfeFamilyPartyPort 3)
        port (compSim Sim D) Cset dsPollEnv := by
  intro C port
  dsimp only [RealQ, RealR, NetQ, NetR]
  let D := dummyAdversary 3
    (RoutedNetQ 3 (SFEInput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealQ 3))
    (RoutedNetR (SFEOutput (List Bool)) (Unit ⊕ AuthGMWOfDolevStrongBitOTRealR 3))
  have hw : ComputableInPolyTime width encUnary encUnary := computable_succ_unary
  have hC := computable_growingNotFamily_code 3
  have hD := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy 3 t
  have hq (κ : ℕ) (z : List Bool) :
      ProbOracleComp.IsQueryBounded (absorbAdversary Cset D dsPollEnv κ z) 4 := by
    rw [absorbAdversary_dummy]
    exact dsPollEnv_isExtQueryBounded κ z
  have wDC :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_concreteWitness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC
  have wC :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_concreteWitness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC port hD
  have wD :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_witness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC
  have wA :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC port hD
  have wED :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC
  have wEA :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
      (wIn := width) (wOut := width) 3 t C hw hC port ⟨hD.1, hD.2⟩
  have hsrc : (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 t port).Tests
      (sfeFamilyPartyPort 3) port D Cset dsPollEnv :=
    ⟨dsPollEnv_isPPT, hCt, .inr ⟨Polynomial.C 4, fun κ z => by
      rw [Polynomial.eval_C]
      exact hq κ z⟩⟩
  have hec : (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 t port).Tests
      (sfeFamilyPartyPort 3) port D Cset dsPollEnv :=
    ⟨dsPollEnv_isPPT, dsPollEnv_hasPolyCost, hCt⟩
  obtain ⟨_, _, _, hlt1⟩ := err_growingNot3_120
  exact ⟨(wDC.bound 120 4 Cset dsPollEnv unaryDraw ⟨hCt, .inr fun z _ => hq 120 z⟩).trans_lt hlt1,
    (wC.bound 120 4 Cset dsPollEnv unaryDraw ⟨hCt, .inr fun z _ => hq 120 z⟩).trans_lt hlt1,
    wED.close Cset dsPollEnv hec unaryDraw unaryDraw_isPPT,
    wA.close Cset dsPollEnv hsrc unaryDraw unaryDraw_isPPT,
    wD.carry Cset dsPollEnv hsrc, wED.carry Cset dsPollEnv hec, wEA.carry Cset dsPollEnv hec⟩

private example (Cset : Finset (Fin 3)) :=
  And.intro (closeout3 1 {1} (.inl (by decide))) <|
  And.intro (closeout3 1 Finset.univ (.inr rfl))
    (closeout3 2 Cset (card_le_pred_or_eq_univ Cset))

-- Pointwise bounds across `∅` and `Finset.univ` (at `t = 0`, no threshold premise), plus all eight
-- `n = 3` corruption sets (downward-closed vs. non-downward-closed, with `q = 0` rejection on the
-- latter), and pointwise `< 1` advantage on `dsPollEnv` using the computable `proto31` and `sim31`.
private example {AdvQ AdvR : Type} (κ q : ℕ) (z : List Bool) (draw : Computational.Sampler)
    (A : ExecAdversary 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ 3) (NetR 3) AdvQ AdvR)
    (Z : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) AdvQ AdvR)
    (ZD : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 3) (RealR 3)) :
    let C := growingNotFamily 3
    let cap := gmwCircuitFamilyCap 3 width width C
    let F := (fsfeCircuitFamily 3 width width C).toProtocol
    let P0 := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 0 width width C
    let S0 := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 0 width width C
    let P2 := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 3 2 width width C
    let S2 := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 3 2 width width C
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let eu : ℝ≥0 := (pairCount 3 : ℝ≥0) *
      ((mulExtCap (authGMWPairCap cap) κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)
    (∀ Cset ∈ ([∅, Finset.univ] : List (Finset (Fin 3))),
      advantage P0 F (dummyAdversary 3 _ _) S0 Cset ZD κ z ≤ eu ∧
        advantage P0 F A (compSim S0 A) Cset Z κ z ≤ eu) ∧
    (∀ Cset ∈ ([∅, {0}, {0, 1}, Finset.univ] : List (Finset (Fin 3))),
      advantage P2 F (dummyAdversary 3 _ _) S2 Cset ZD κ z ≤ authGMWOfBitOTBaseErr 3 cap κ ∧
        advantage P2 F A (compSim S2 A) Cset Z κ z ≤ authGMWOfBitOTBaseErr 3 cap κ ∧
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 2 port).tester κ 0
          (dummyAdversary 3 _ _) Cset dsPollEnv draw) ∧
    (∀ Cset ∈ ([{1}, {2}, {0, 2}, {1, 2}] : List (Finset (Fin 3))),
      (ProbOracleComp.IsQueryBounded (absorbAdversary Cset A Z κ z) q →
        advantage P2 F A (compSim S2 A) Cset Z κ z ≤
          maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 3 width width C κ q) ∧
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 2 port).tester κ 0
          (dummyAdversary 3 _ _) Cset dsPollEnv draw) ∧
    advantage proto31 F (dummyAdversary 3 _ _) sim31 {1} dsPollEnv 120 z < 1 := by
  intro C cap F P0 S0 P2 S2 port eu
  refine ⟨fun Cset hmem => ?_, fun Cset hmem => ?_, fun Cset hmem => ?_, ?_⟩
  · have hC : Cset = ∅ ∨ Cset = Finset.univ := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hmem
    exact ⟨advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_empty_or_univ
        3 0 width width C hC ZD κ z,
      advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_empty_or_univ
        3 0 width width C A hC Z κ z⟩
  · have hdown : ∀ i j : Fin 3, i < j → j ∈ Cset → i ∈ Cset := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
    have hCt := card_le_pred_or_eq_univ Cset
    exact ⟨advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le_of_exact
        3 2 width width C hCt hdown ZD κ z,
      advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le_of_exact
        3 2 width width C A hCt hdown Z κ z,
      ⟨hCt, .inl hdown⟩⟩
  · refine ⟨advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_compSim_le
      3 2 width width C A (card_le_pred_or_eq_univ Cset) Z κ q z, ?_⟩
    rintro ⟨_, hdown | hq⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> exact absurd hdown (by decide)
    · obtain ⟨z', hz'⟩ := (draw κ).eval.support_nonempty
      have h0 := hq z' hz'
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by simp)
  · obtain ⟨_, _, _, hlt1⟩ := err_growingNot3_120
    exact (advantage_maliciousGMWCircuitFamilyOfDolevStrongBitOT_dummy_le 3 1 width width C
      (.inl (by decide)) dsPollEnv 120 4 z (dsPollEnv_isExtQueryBounded 120 z)).trans_lt hlt1

-- Private coins are uncharged: a 1-coin, 0-external-call environment passes `ThresholdCallSource`
-- at `q = 0` on non-downward-closed `Cset = {1}`, while failing `OracleComp.IsQueryBounded _ 0`.
private example (κ : ℕ) (draw : Computational.Sampler) :
    let coinEnv : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (RealQ 3) (RealR 3) := fun _ _ =>
      PFunctor.FreeM.liftBind (Sum.inl 1) fun b => pure (b.val == 0)
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 port).tester κ 0
        (dummyAdversary 3 _ _) {1} coinEnv draw ∧
      ¬ OracleComp.IsQueryBounded (coinEnv κ []) 0 := by
  intro coinEnv port
  refine ⟨⟨.inl (by decide), .inr fun z _ => ?_⟩, fun h => ?_⟩
  · rw [absorbAdversary_dummy]
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨by simp, fun _ => .pure _ 0⟩
  · exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h).1 (by simp)

-- Threshold rejection: `|Cset| > t` with `Cset ≠ Finset.univ` is rejected by all three source
-- profiles at `(3, 1, {0, 1})`, `(3, 1, {1, 2})`, and `(2, 0, {1})`, while `∅` and `Finset.univ`
-- remain accepted even at `t = 0`.
private example (κ q : ℕ) (draw : Computational.Sampler) :
    let p3 := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let p2 := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 2
    let D3 := dummyAdversary 3 (RealQ 3) (RealR 3)
    let D2 := dummyAdversary 2 (RealQ 2) (RealR 2)
    (∀ Cset ∈ ([{0, 1}, {1, 2}] : List (Finset (Fin 3))),
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 p3).Tests
          (sfeFamilyPartyPort 3) p3 D3 Cset dsPollEnv ∧
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 3 1 p3).tester κ q
          D3 Cset dsPollEnv draw ∧
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 p3).Tests
          (sfeFamilyPartyPort 3) p3 D3 Cset dsPollEnv) ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 2 0 p2).Tests
        (sfeFamilyPartyPort 2) p2 D2 {1} earlyPoll ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 2 0 p2).tester κ q
        D2 {1} earlyPoll draw ∧
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 2 0 p2).Tests
        (sfeFamilyPartyPort 2) p2 D2 {1} earlyPoll ∧
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 0 p3).Tests
        (sfeFamilyPartyPort 3) p3 D3 ∅ dsPollEnv ∧
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 0 p3).Tests
        (sfeFamilyPartyPort 3) p3 D3 Finset.univ dsPollEnv := by
  intro p3 p2 D3 D2
  have hbad2 : ¬ (({1} : Finset (Fin 2)).card ≤ 0 ∨ ({1} : Finset (Fin 2)) = Finset.univ) := by
    decide
  refine ⟨fun Cset hmem => ?_, fun h => hbad2 h.2.1, fun h => hbad2 h.1, fun h => hbad2 h.2.2,
    ⟨dsPollEnv_isPPT, dsPollEnv_hasPolyCost, .inl (by decide)⟩,
    ⟨dsPollEnv_isPPT, dsPollEnv_hasPolyCost, .inr rfl⟩⟩
  have hbad3 : ¬ (Cset.card ≤ 1 ∨ Cset = Finset.univ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> decide
  exact ⟨fun h => hbad3 h.2.1, fun h => hbad3 h.1, fun h => hbad3 h.2.2⟩

/-! ### `(κ, z)`-scaling environment, profile incomparability, and non-steady adversary -/

/-- Interactive `(κ, z)`-scaling environment: polls party `0` `κ + z.length` times, submits a
`(κ + 1)`-bit input for party `0`, sends `msg κ z` on the control port, and outputs `z.headD false`.
-/
private def kzScaleEnv (n : ℕ) [NeZero n] {Q R : Type} (msg : ℕ → List Bool → Q) :
    Environment n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R := fun κ z => do
  let _ ← iterQuery (spec := execSpec n _ _ Q R) (κ + z.length) (.inl ((0 : Fin n), .query))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R)
    (.inl ((0 : Fin n), .input (z.headD false :: List.replicate κ true)))
  let _ ← ProbOracleComp.query (spec := execSpec n _ _ Q R) (.inr (msg κ z))
  pure (z.headD false)

private theorem kzScaleEnv_isPPT (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    {msg : ℕ → List Bool → Q}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (msg p.1 p.2))
      (encProd encUnary encBits) encBits) :
    (kzScaleEnv n msg).IsPPT (sfeFamilyPartyPort n) ctl := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  have hκ : ComputableInPolyTime (fun e : EnvParam => e.secParam) encEnvParam encUnary := by
    fun_prop
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    fun_prop
  have haux : ComputableInPolyTime (fun e : EnvParam => e.aux) encEnvParam encBits := by fun_prop
  have hcnt : ComputableInPolyTime (fun e : EnvParam => e.secParam + e.aux.length)
      encEnvParam encUnary := by realize_ppt
  have hb : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false) encEnvParam encBool := by
    realize_ppt
  have hloop := isOraclePPTOn_iterQuery iE (.inl ((0 : Fin n), .query)) hcnt hlim
  have hq₁ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inl ())
    (computable_sfeIn n hb hκ 0) hlim
  have hq₂ := IsOraclePPTOn.query_take (Operation := iE.Channel) (.inr ())
    (hmsg.comp (hκ.prod haux)) hlim
  refine (hloop.seq (hq₁.seq (hq₂.seq hb.isOraclePPTOn))).of_eq fun _ => ?_
  simp only [kzScaleEnv, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery,
    bind_map_left]
  rfl

private theorem kzScaleEnv_hasPolyCost (n : ℕ) [NeZero n] {Q R : Type} (ctl : WordPort Q R)
    {msg : ℕ → List Bool → Q}
    (hmsg : ComputableInPolyTime (fun p : ℕ × List Bool => ctl.query (msg p.1 p.2))
      (encProd encUnary encBits) encBits) :
    HasPolyRequestCost (sfeFamilyPartyPort n) ctl (kzScaleEnv n msg) := by
  let iE := WordInterface.exec (sfeFamilyPartyPort n) ctl
  let c0 := ((sfeFamilyPartyPort n).query ((0 : Fin n), .query)).length + 1
  have hiter : ∀ k : ℕ, OracleComp.IsCostBounded iE.requestCost
      (iterQuery (spec := execSpec n (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) k
        (.inl ((0 : Fin n), .query))) (k * c0) := by
    intro k
    induction k with
    | zero =>
      simpa [iterQuery, OracleComp.iterate_zero] using
        OracleComp.IsCostBounded.pure (cost := iE.requestCost) () 0
    | succ k ih =>
      rw [iterQuery, OracleComp.iterate_succ_bind]
      exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query (cost := iE.requestCost)
          (Sum.inr (Sum.inl ((0 : Fin n), .query))))).bind fun _ => ih).mono (by
            change c0 + k * c0 ≤ (k + 1) * c0
            rw [Nat.succ_mul, Nat.add_comm])
  have _ := computable_sfeIn n (enc := encProd encUnary encBits)
    (b := fun p : ℕ × List Bool => p.2.headD false) (by realize_ppt) (.fst _ _) 0
  have _ := hmsg
  exact ⟨fun p => (p.1 + p.2.length) * c0 +
      (((sfeFamilyPartyPort n).query
        ((0 : Fin n), .input (p.2.headD false :: List.replicate p.1 true))).length + 1 +
      ((ctl.query (msg p.1 p.2)).length + 1 + 0)), by realize_ppt,
    fun κ z => (hiter (κ + z.length)).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0⟩

-- At `(n = 3, t = 1, Cset = {1})`, `ExecCutThresholdSource` accepts `kzScaleEnv` (yielding target
-- `ExecCap` and `Close`), while `ThresholdSource` rejects it because its call count grows with
-- `z.length`.
private example :
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 3
    let D := dummyAdversary 3 (RealQ 3) (RealR 3)
    let Z : Environment 3 _ _ (RealQ 3) (RealR 3) := kzScaleEnv 3 fun _ _ => outerDSQuery 0
    (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 port).Tests
        (sfeFamilyPartyPort 3) port D {1} Z ∧
      (maliciousGMWCircuitFamilyExecCutTarget 3 width width (growingNotFamily 3) port).Tests
        (sfeFamilyPartyPort 3) port sim31 {1} Z ∧
      Computational.Close (exec proto31 D {1} Z)
        (exec (fsfeCircuitFamily 3 width width (growingNotFamily 3)).toProtocol sim31 {1} Z) ∧
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 port).Tests
        (sfeFamilyPartyPort 3) port D {1} Z := by
  intro port D Z
  have hmsg : ComputableInPolyTime (fun _ : ℕ × List Bool => port.query (outerDSQuery 0))
      (encProd encUnary encBits) encBits := .const _
  have hZ : (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 port).Tests
      (sfeFamilyPartyPort 3) port D {1} Z :=
    ⟨kzScaleEnv_isPPT 3 port hmsg, kzScaleEnv_hasPolyCost 3 port hmsg, .inl (by decide)⟩
  have w :=
    maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_dummy_witness_of_syncBarrier_of_card_le
      3 1 (growingNotFamily 3) computable_succ_unary (computable_growingNotFamily_code 3)
  refine ⟨hZ, w.carry {1} Z hZ, w.close {1} Z hZ, ?_⟩
  rintro ⟨_, _, hdown | ⟨pZ, hpZ⟩⟩
  · exact absurd hdown (by decide)
  · have hq := hpZ 0 (List.replicate (pZ.eval 0 + 1) true)
    rw [absorbAdversary_dummy] at hq
    have hle := le_of_iterQuery_cost
      (spec := execSpec 3 (SFEInput (List Bool)) (SFEOutput (List Bool)) (RealQ 3) (RealR 3))
      (.inl ((0 : Fin 3), .query)) none le_rfl _ (pZ.eval 0 + 1) (pZ.eval 0)
      (by simpa only [Z, kzScaleEnv, List.length_replicate, Nat.zero_add] using hq)
    omega

/-- Strict-PPT, `AdversaryRequestCostBounded` adversary issuing one fixed query `.inr (.inl ())` and
storing the encoded reply in its state. Fails `SteadyAdversaryAdmissible` because `RealR n` contains
arbitrarily long `.inl (some (.output _))` replies. -/
private noncomputable def saveReplyAdv (n : ℕ) [NeZero n] :
    ExecAdversary n (SFEInput (List Bool)) (SFEOutput (List Bool))
      (NetQ n) (NetR n) (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec (RealQ n) (RealR n)) (.inr (.inl ()))
      pure (s, (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n).reply r) }

private theorem saveReplyAdv_isPPT (n : ℕ) [NeZero n] :
    (saveReplyAdv n).IsPPT (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n) bitsPort := by
  let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam n) (encFinite Unit) encBits
  let q0 : RealQ n := .inr (.inl ())
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := n)
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec (RealQ n) (RealR n)) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0))
      (by realize_ppt [EArg, encHandlerCall])
  have hmap := hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt [EArg, encHandlerCall])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, saveReplyAdv, StateT.run, iN, net]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := hbound_poly.comp
      (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => by
      dsimp only [wordHandle, saveReplyAdv, StateT.run] at hy
      supp_cases hy [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
      have hb := hbound_le p q0 u
      rw [List.take_of_length_le hu] at hb
      exact hb.trans (Nat.le_add_left _ _) }⟩

private theorem saveReplyAdv_costBounded (n : ℕ) [NeZero n] :
    AdversaryRequestCostBounded (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)
      bitsPort (saveReplyAdv n) :=
  ⟨fun _ _ =>
      ((maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n).query (.inr (.inl ()))).length +
        1,
    .const _, fun _ _ _ =>
      ((OracleComp.IsCostBounded.query
        (cost := (WordInterface.net
          (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)).requestCost)
        (Sum.inr (Sum.inr (Sum.inl ())))).bind fun _ => .pure _ 0).mono (by
          simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_saveReplyAdv (n : ℕ) [NeZero n] :
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n)
      bitsPort (saveReplyAdv n) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let net := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort n
  let s0 : (saveReplyAdv n 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : RealR n := .inl (some (.output (List.replicate k.val true)))
  let repOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (repOf k).length
  have hlen (k : Fin N) : ((cert.codec 0 ∅).enc (repOf k)).length ≤ L := by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (repOf k)) ∈ OracleComp.support
        (wordHandle (saveReplyAdv n) (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [saveReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind, OracleComp.support, OracleComp.mem_supportWith_map_iff]
      refine ⟨([], repOf k), ?_, rfl⟩
      rw [OracleComp.mem_supportWith_bind_iff]
      refine ⟨rawOf k, (WordInterface.net net).mem_support_lowerWith_query
        (.inr (.inl ())) (rawOf k) cap
        (Finset.le_sup (f := fun j => (repOf j).length) (Finset.mem_univ k)), ?_⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ (k : Fin N) : Fin (L + 1) × (Fin L → Bool) :=
    let w := (cert.codec 0 ∅).enc (repOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (repOf k₁)).length =
        ((cert.codec 0 ∅).enc (repOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (repOf k₁) = (cert.codec 0 ∅).enc (repOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hraw := net.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    have hrep := SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hraw))
    exact Fin.ext (by simpa only [List.length_replicate] using congrArg List.length hrep)
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

-- Non-steady `saveReplyAdv 3` is rejected by both source profiles at `(3, 1)`, yet satisfies
-- real-side `ExecCap` and both closed strict-PPT output laws on `kzScaleEnv` for every `Cset`
-- (including non-downward-closed `{1}` and above-threshold `{0, 1}`), plus `ExecCap` on an
-- arbitrary (not-assumed-PPT) zero-query environment.
private example (Cset : Finset (Fin 3)) (f : ℕ → List Bool → Bool) :
    let Z : Environment 3 _ _ (List Bool) (List Bool) := kzScaleEnv 3 bitsMsg
    let Zpure : Environment 3 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (List Bool) (List Bool) := fun κ z => pure (f κ z)
    let netPort := WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWOfDolevStrongBitOTRealNetPort 3)
    ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 3 1 bitsPort).Eligible
        bitsPort (saveReplyAdv 3) ∧
      ¬ (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 3 1 bitsPort).Eligible
        bitsPort (saveReplyAdv 3) ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto31
        (saveReplyAdv 3) Cset Z ∧
      Computational.ExecCap (sfeFamilyPartyPort 3) netPort bitsPort proto31
        (saveReplyAdv 3) Cset Zpure ∧
      IsPPT encBool (fun κ z => exec proto31 (saveReplyAdv 3) Cset Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfeCircuitFamily 3 width width (growingNotFamily 3)).toProtocol
          (compSim sim31 (saveReplyAdv 3)) Cset Z κ z) := by
  intro Z Zpure netPort
  have hw := computable_succ_unary
  have hC := computable_growingNotFamily_code 3
  have hA := saveReplyAdv_isPPT 3
  have hAc := saveReplyAdv_costBounded 3
  have hZ := kzScaleEnv_isPPT 3 bitsPort computable_bitsMsg
  have hZc := kzScaleEnv_hasPolyCost 3 bitsPort computable_bitsMsg
  have hZpc : HasPolyRequestCost (sfeFamilyPartyPort 3) bitsPort Zpure :=
    ⟨fun _ => 0, .const 0, fun _ _ => .pure _ 0⟩
  exact ⟨fun h => not_steady_saveReplyAdv 3 h.2, fun h => not_steady_saveReplyAdv 3 h.2,
    execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_of_cost 3 1 _ hw hC hA hAc Cset hZc,
    execCap_maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT_of_cost 3 1 _ hw hC hA hAc Cset
      hZpc,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost 3 1 _ hw hC hA hAc Cset
      hZ hZc,
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost 3 1 _ hw hC hA hAc Cset
      hZ hZc⟩

-- Same non-steady and threshold-free check at `(n = 1, t = 0)` and above-threshold `(2, 0, {1})`
-- on the growing AND/OR family.
private example (Cset₁ : Finset (Fin 1)) :
    let Z1 : Environment 1 _ _ (List Bool) (List Bool) := kzScaleEnv 1 bitsMsg
    let Z2 : Environment 2 _ _ (List Bool) (List Bool) := kzScaleEnv 2 bitsMsg
    let P1 := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 1 0 width width
      (growingNotFamily 1)
    let P2 := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 2 0 width width bitwiseAndOrFamily
    let S2 := maliciousGMWCircuitFamilySimOfDolevStrongBitOT 2 0 width width bitwiseAndOrFamily
    ¬ SteadyAdversaryAdmissible (maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 1)
        bitsPort (saveReplyAdv 1) ∧
      IsPPT encBool (fun κ z => exec P1 (saveReplyAdv 1) Cset₁ Z1 κ z) ∧
      IsPPT encBool (fun κ z => exec P2 (saveReplyAdv 2) {1} Z2 κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfeCircuitFamily 2 width width bitwiseAndOrFamily).toProtocol
          (compSim S2 (saveReplyAdv 2)) {1} Z2 κ z) :=
  ⟨not_steady_saveReplyAdv 1,
    isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost 1 0 _ computable_succ_unary
      (computable_growingNotFamily_code 1) (saveReplyAdv_isPPT 1) (saveReplyAdv_costBounded 1)
      Cset₁ (kzScaleEnv_isPPT 1 bitsPort computable_bitsMsg)
      (kzScaleEnv_hasPolyCost 1 bitsPort computable_bitsMsg),
    isPPT_real_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost 2 0 _ computable_succ_unary
      computable_bitwiseAndOrFamily_code (saveReplyAdv_isPPT 2) (saveReplyAdv_costBounded 2)
      {1} (kzScaleEnv_isPPT 2 bitsPort computable_bitsMsg)
      (kzScaleEnv_hasPolyCost 2 bitsPort computable_bitsMsg),
    isPPT_ideal_exec_maliciousGMWCircuitFamilyOfDolevStrongBitOT_of_cost 2 0 _ computable_succ_unary
      computable_bitwiseAndOrFamily_code (saveReplyAdv_isPPT 2) (saveReplyAdv_costBounded 2)
      {1} (kzScaleEnv_isPPT 2 bitsPort computable_bitsMsg)
      (kzScaleEnv_hasPolyCost 2 bitsPort computable_bitsMsg)⟩

/-! ### `#10521` echo-doubling separation and broken-protocol refutation -/

private theorem feedbackIter_isQueryBounded (k : ℕ) (w : List Bool) :
    OracleComp.IsQueryBounded (OracleComp.iterate k (fun u =>
      ProbOracleComp.query
        (spec := execSpec 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (List Bool) (List Bool)) (.inr u)) w) k := by
  induction k generalizing w with
  | zero =>
    simpa [OracleComp.iterate_zero] using OracleComp.IsCostBounded.pure w 0
  | succ k ih =>
    rw [OracleComp.iterate_succ_bind, Nat.add_comm k 1]
    exact (OracleComp.IsCostBounded.query _).bind fun u => ih u

-- `#10521` separation at `(n = 2, t = 1)` for every `Cset` (including non-downward-closed `{1}`):
-- `doublingAdv` with `feedbackEnv` is accepted by the uncapped source and target, rejected by the
-- `Profile.execCut` target and source (and admits no witness from uncapped source to capped
-- target), while `doublingAdv` with `scaleEnv` passes the capped source and target.
private example (Cset : Finset (Fin 2)) :
    let echo : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
        (NetQ 2) (NetR 2) (List Bool) (List Bool) := doublingAdv (NetQ 2) (NetR 2)
    let P := maliciousGMWCircuitFamilyProtocolOfDolevStrongBitOT 2 1 width width bitwiseAndOrFamily
    let F := (fsfeCircuitFamily 2 width width bitwiseAndOrFamily).toProtocol
    let S := compSim
      (maliciousGMWCircuitFamilySimOfDolevStrongBitOT 2 1 width width bitwiseAndOrFamily) echo
    let src := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 2 1 bitsPort
    let csrc := maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 2 1 bitsPort
    let ctgt := maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily bitsPort
    let Zs : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) (List Bool) (List Bool) :=
      scaleEnv fun κ => List.replicate κ true
    src.Tests (sfeFamilyPartyPort 2) bitsPort echo Cset feedbackEnv ∧
      (maliciousGMWCircuitFamilyTarget 2 (List Bool) (List Bool)).Tests (sfeFamilyPartyPort 2)
        bitsPort S Cset feedbackEnv ∧
      ¬ ctgt.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv ∧
      ¬ csrc.Tests (sfeFamilyPartyPort 2) bitsPort echo Cset feedbackEnv ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 2) bitsPort src ctgt P F echo S) ∧
      ctgt.Tests (sfeFamilyPartyPort 2) bitsPort S Cset Zs ∧
      Negligible (fun κ => Game.advantage (Computational.sampled (exec P echo Cset Zs) unaryDraw κ)
        (Computational.sampled (exec F S Cset Zs) unaryDraw κ)) := by
  intro echo P F S src csrc ctgt Zs
  have hw : ComputableInPolyTime width encUnary encUnary := computable_succ_unary
  have hC := computable_bitwiseAndOrFamily_code
  have hCt : Cset.card ≤ 1 ∨ Cset = Finset.univ := card_le_pred_or_eq_univ Cset
  let rport := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 2
  have hE : src.Eligible bitsPort echo := ⟨doublingAdv_isPPT rport, doublingAdv_steady rport⟩
  have hEC : csrc.Eligible bitsPort echo := ⟨hE.1, hE.2⟩
  have hfb : src.Tests (sfeFamilyPartyPort 2) bitsPort echo Cset feedbackEnv := by
    refine ⟨feedbackEnv_isPPT, hCt, .inr ⟨2 * Polynomial.X + 3, fun κ z => ?_⟩⟩
    have hAb : (echo κ Cset).IsBounded 0 := ⟨.pure _ 0, fun _ _ => .pure _ 0⟩
    have hq : OracleComp.IsQueryBounded
        (feedbackEnv (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) κ z) (κ + 1) :=
      (feedbackIter_isQueryBounded (κ + 1) [true]).bind fun _ => .pure _ 0
    have hlink : OracleComp.IsQueryBounded (absorbAdversary Cset echo feedbackEnv κ z)
        ((2 * Polynomial.X + 3 : Polynomial ℕ).eval κ) :=
      (Machine.isQueryBounded_link (Machine.isBounded_liftRight _ hAb) hq).mono (by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        omega)
    exact OracleComp.IsCostBounded.of_le hlink fun op => by cases op <;> simp
  have wU := maliciousGMWCircuitFamilyOfDolevStrongBitOT_witness_of_syncBarrier_of_card_le
    (wIn := width) (wOut := width) 2 1 bitwiseAndOrFamily hw hC bitsPort hE
  have wC := maliciousGMWCircuitFamilyOfDolevStrongBitOT_execCut_witness_of_syncBarrier_of_card_le
    (wIn := width) (wOut := width) 2 1 bitwiseAndOrFamily hw hC bitsPort hEC
  have hrej : ¬ ctgt.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv := fun h =>
    not_adversaryCap_feedbackEnv (S := S) Cset (fun _ _ s => ⟨s, by
      simp only [S, compSim, Machine.comp, echo, doublingAdv, StateT.run, Machine.runFrom_pure,
        map_pure]
      rfl⟩) h.2.1
  have hmsg : ComputableInPolyTime (fun κ => bitsPort.query (List.replicate κ true)) encUnary
      encBits := ComputableInPolyTime.of_eq (f := fun κ => encUnary κ) fun _ => rfl
  have hZs : csrc.Tests (sfeFamilyPartyPort 2) bitsPort echo Cset Zs :=
    ⟨scaleEnv_isPPT hmsg, scaleEnv_hasPolyRequestCost hmsg, hCt⟩
  dsimp only [P, F, S, ctgt] at hrej ⊢
  exact ⟨hfb, wU.carry Cset feedbackEnv hfb, hrej, fun h => hrej (wC.carry Cset feedbackEnv h),
    fun ⟨w⟩ => hrej (w.carry Cset feedbackEnv hfb), wC.carry Cset Zs hZs,
    wC.close Cset Zs hZs unaryDraw unaryDraw_isPPT⟩

/-- Broken protocol returning `some (.output [true])` on every party query before any input. -/
private def eagerProto : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
    (NetQ 2) (NetR 2) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output [true]))
      | .inr _ => pure (.inl ()) }

-- Premature-output `eagerProto` fails all three emulation theorems (`ConcreteEmulates`, uncapped
-- `EmulatesOn`, and `Profile.execCut` `EmulatesOn`) for every threshold `t` (including `t = 0`).
private example (t : ℕ) :
    let port := maliciousGMWCircuitFamilyOfDolevStrongBitOTRealNetPort 2
    let F := (fsfeCircuitFamily 2 width width bitwiseAndOrFamily).toProtocol
    ¬ Computational.ConcreteEmulates
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdCallSource 2 t port)
        (maliciousGMWCircuitFamilyCallTarget 2 port) eagerProto F (fun _ q => q)
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTErr 2 width width bitwiseAndOrFamily) ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource 2 t port)
        (maliciousGMWCircuitFamilyTarget 2 (RealQ 2) (RealR 2)) eagerProto F ∧
      ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) port
        (maliciousGMWCircuitFamilyOfDolevStrongBitOTExecCutThresholdSource 2 t port)
        (maliciousGMWCircuitFamilyExecCutTarget 2 width width bitwiseAndOrFamily port)
        eagerProto F := by
  intro port F
  let D := dummyAdversary 2 (RealQ 2) (RealR 2)
  have hD := maliciousGMWCircuitFamilyOfDolevStrongBitOTThresholdSource_eligible_dummy 2 t
  have ht := earlyPoll_tests port
  have hCt : (∅ : Finset (Fin 2)).card ≤ t ∨ (∅ : Finset (Fin 2)) = Finset.univ :=
    .inl (by simp)
  have hdown : ∀ i j : Fin 2, i < j → j ∈ (∅ : Finset (Fin 2)) → i ∈ (∅ : Finset (Fin 2)) := by
    decide
  have heager (κ : ℕ) (z : List Bool) :
      (exec eagerProto D ∅ earlyPoll κ z).eval = PMF.pure true :=
    eval_run_earlyPoll (execMachine eagerProto D κ ∅) κ z true (PMF.map_id _).symm
      fun s => ⟨_, s, rfl, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h D hD
    have hle := w.bound 120 0 ∅ earlyPoll unaryDraw ⟨hCt, .inl hdown⟩
    have hadv : Game.advantage
        (Computational.sampled (exec eagerProto D ∅ earlyPoll) unaryDraw 120)
        (Computational.sampled (exec F S ∅ earlyPoll) unaryDraw 120) = 1 := by
      simp [-exec_dummyAdversary, Computational.sampled, unaryDraw, heager,
        exec_andOrSFE_earlyPoll, F, Game.advantage_pure_false, Game.succProbability]
    exact not_lt_of_ge (hadv.symm.le.trans hle) err_andOr2_120_lt_one
  · obtain ⟨S, w⟩ := h D hD
    exact not_close_of_eval heager (exec_andOrSFE_earlyPoll S)
      (w.close ∅ earlyPoll ⟨ht.1, hCt, .inl hdown⟩)
  · obtain ⟨S, w⟩ := h D hD
    exact not_close_of_eval heager (exec_andOrSFE_earlyPoll S)
      (w.close ∅ earlyPoll ⟨ht.1, ht.2, hCt⟩)

end CslibFrontierTests.Crypto.MaliciousGMWCircuitFamilyOfDolevStrongBitOTTests

/-!
## Two-party polynomial-time `fsfePolyTime` lifts (`PolyTimeSFETwoParty`, #1212, #5285, #10521)

Direct tests for `exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier`,
`exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier`,
`maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier`, and
`isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost`: scaling-width and boundary-width
positive instantiations, exact zero-error `OfHComAnd` equality on `∅` and `{0, 1}`, concrete
`RuntimeBudget` and execution-capped call-indexed witnesses (including a strict `< 1` bound for
`andCircuit` at `κ = 80`), non-steady reply-storing adversaries accepted by the closed strict-PPT
output laws across all three hybrids, `#10521` echo-doubling `Profile.execCut` separations,
call-budget rejection at `Cset = {1}`, and premature-output broken-protocol refutations.
-/

namespace CslibFrontierTests.Crypto.UCPolyTimeSFETwoParty

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GMW2PC (andCircuit)
open Cslib.Probability Turing.MultiTapeTM
open FSFECircuitFamilyTests (computable_succ_unary)
open MaliciousGMW2OfBitOTTests (unaryDraw unaryDraw_isPPT not_close_of_eval)
open MaliciousGMW2OfBitOTExecCutTests (bitsPort)
open MaliciousGMW2CircuitFamilyOfHCom2Tests (scaleEnv scaleEnv_isPPT scaleEnv_hasPolyRequestCost
  computable_partyInput earlyPoll earlyPoll_tests eval_run_earlyPoll doublingAdv doublingAdv_isPPT
  doublingAdv_steady feedbackEnv feedbackEnv_isPPT not_adversaryCap_feedbackEnv)
open ReceiverAndExecCutTests (bitsMsg computable_bitsMsg)
open MaliciousGMWCircuitFamilyOfDolevStrongBitOTTests (kzScaleEnv kzScaleEnv_isPPT
  kzScaleEnv_hasPolyCost feedbackIter_isQueryBounded)
open scoped NNReal

private abbrev ptWidth (κ : ℕ) : ℕ := κ + 1

/-- Swaps the two parties' `(κ + 1)`-bit input blocks, scaling both input and output widths. -/
private def ptSwap : ℕ × List Bool → List Bool :=
  fun p => p.2.drop (p.1 + 1) ++ p.2.take (p.1 + 1)

private theorem ptSwap_polyTime :
    ComputableInPolyTime ptSwap (encProd encUnary encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 + 1)
      (encProd encUnary encBits) encUnary :=
    computable_succ_unary.comp (.fst encUnary encBits)
  have hx := ComputableInPolyTime.snd encUnary encBits
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsDropWithInput hx hk)
    (ComputableInPolyTime.bitsTakeWithInput hx hk)

/-- Two-party 1-bit conjunction replicated to both parties, matching `GMW2PC.andCircuit`. -/
private def ptAnd : ℕ × List Bool → List Bool :=
  fun p => [p.2.getD 0 false && p.2.getD 1 false, p.2.getD 0 false && p.2.getD 1 false]

private theorem ptAnd_eval (κ : ℕ) (x : Fin (2 * 1) → Bool) (j : Fin (2 * 1)) :
    andCircuit.eval Boolean.interpretation x j = (ptAnd (κ, List.ofFn x)).getD j.val false := by
  dsimp only [ptAnd]
  revert x j
  decide

private theorem ptAnd_bitOTErr_bounds :
    0 < maliciousGMW2CircuitFamilyOfBitOTErr (fun _ => 1) (fun _ => 1) (fun _ => andCircuit) 80 4 ∧
      maliciousGMW2CircuitFamilyOfBitOTErr (fun _ => 1) (fun _ => 1) (fun _ => andCircuit) 80 4 <
        1 := by
  have hcap : gmwCircuitFamilyCap 2 (fun _ => 1) (fun _ => 1) (fun _ => andCircuit) 80 = 11 :=
    MaliciousGMW2OfBitOTTests.gmwCap_andCircuit
  norm_num [maliciousGMW2CircuitFamilyOfBitOTErr, authGMW2OfBitOTTotalErr, authGMW2OfBitOTErr,
    authGMW2OfBitOTOTErr, hComMulOfBitOTErr, hComMulBitOTOTErr, hComMulBitOTSlotSimBudget,
    hComMulOfHCom2Err, hComMulOTErr, hComMulOTCalls, ucAbsorbBound, authGMW2MulCap, mulExtCap,
    mulSlotStride, mulCheckReps, mulOTLen, hcap]

/-- Growing `(κ + 1)`-bit party-`1` input routed through any two-party real-network port. -/
private def ptRoutedMsg {NQ : Type} (κ : ℕ) : RoutedNetQ 2 (SFEInput (List Bool)) NQ :=
  .inl ((1 : Fin 2), .input (true :: List.replicate κ true))

private theorem computable_ptRoutedMsg {NQ NR : Type} (comp : WordPort NQ NR) :
    ComputableInPolyTime
      (fun κ => (WordPort.sum (sfeFamilyPartyPort 2) comp).query (ptRoutedMsg κ))
      encUnary encBits :=
  (ComputableInPolyTime.bitsCons (.const false)
    (computable_partyInput (.const true) .id' 1)).of_enc_eq fun _ => rfl

/-- Polymorphic strict-PPT, `AdversaryRequestCostBounded` adversary issuing one fixed routed query
`q0` and storing the encoded reply in its state; fails `SteadyAdversaryAdmissible` because
`RoutedNetR (SFEOutput (List Bool)) NR` carries arbitrarily long `.inl (some (.output _))` replies.
-/
private noncomputable def ptSaveReplyAdv {NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR))
    (q0 : RoutedNetQ 2 (SFEInput (List Bool)) NQ) :
    ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      NQ NR (List Bool) (List Bool) := fun _ _ =>
  { State := List Bool
    init := pure []
    handle := fun _ s => do
      let r ← ProbOracleComp.query (spec := netSpec _ _) q0
      pure (s, net.reply r) }

private theorem ptSaveReplyAdv_isPPT {NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR))
    (q0 : RoutedNetQ 2 (SFEInput (List Bool)) NQ) :
    (ptSaveReplyAdv net q0).IsPPT net bitsPort := by
  let iN := WordInterface.net net
  let EArg := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  obtain ⟨bound, hbound_poly, hbound_le⟩ := iN.exists_polyBounded_reply_take (n := 2)
  have hq : IsOraclePPTOn (Operation := iN.Channel) EArg encBits fun x =>
      iN.reply q0 <$> ProbOracleComp.lowerWith iN x.1.replyBound
        (ProbOracleComp.query (spec := netSpec _ _) q0) :=
    iN.isOraclePPTOn_lowerWith_query (.const (iN.channel q0)) (.const (iN.request q0))
      (by realize_ppt [EArg, encHandlerCall])
  have hmap := hq.map_with (f := fun x w => (x.2.2, w)) (by realize_ppt [EArg, encHandlerCall])
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder Decoder.bits
    init := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
    handle := hmap.of_eq fun _ => by
      dsimp only [wordHandle, ptSaveReplyAdv, StateT.run, iN]
      rw [ProbOracleComp.lowerWith_bind]
      simp only [Functor.map_map, ProbOracleComp.lowerWith_pure]
      rfl
    normalize := WordCodec.computable_normalize_ofDecoder Decoder.bits
    growth := fun p _ => bound p
    growth_poly := hbound_poly.comp
      (ComputableInPolyTime.fst (encPPTParam 2) encBits).polyBounded_length
    preserve := fun p _ _ _ hy => by
      dsimp only [wordHandle, ptSaveReplyAdv, StateT.run] at hy
      supp_cases hy [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := iN.exists_word_of_mem_support_lowerWith_query p.replyBound q0 hr
      have hb := hbound_le p q0 u
      rw [List.take_of_length_le hu] at hb
      exact hb.trans (Nat.le_add_left _ _) }⟩

private theorem ptSaveReplyAdv_costBounded {NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR))
    (q0 : RoutedNetQ 2 (SFEInput (List Bool)) NQ) :
    AdversaryRequestCostBounded net bitsPort (ptSaveReplyAdv net q0) :=
  ⟨fun _ _ => (net.query q0).length + 1, .const _, fun _ _ _ =>
    ((OracleComp.IsCostBounded.query (cost := (WordInterface.net net).requestCost)
      (Sum.inr q0)).bind fun _ => .pure _ 0).mono (by
        simp [WordInterface.net, WordInterface.requestCost])⟩

private theorem not_steady_ptSaveReplyAdv {NQ NR : Type}
    (net : WordPort (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR))
    (q0 : RoutedNetQ 2 (SFEInput (List Bool)) NQ) :
    ¬ SteadyAdversaryAdmissible net bitsPort (ptSaveReplyAdv net q0) := by
  rintro ⟨⟨cert, hsteady⟩, _⟩
  let s0 : (ptSaveReplyAdv net q0 0 ∅).State := ([] : List Bool)
  let L := ((cert.codec 0 ∅).enc s0).length + cert.growth ⟨0, 0, ∅⟩ []
  let N := (L + 1) * 2 ^ L + 1
  let rawOf (k : Fin N) : RoutedNetR (SFEOutput (List Bool)) NR :=
    .inl (some (.output (List.replicate k.val true)))
  let repOf (k : Fin N) : List Bool := net.reply (rawOf k)
  let cap := (Finset.univ : Finset (Fin N)).sup fun k => (repOf k).length
  have hlen (k : Fin N) : ((cert.codec 0 ∅).enc (repOf k)).length ≤ L := by
    have hmem : (encBits [], (cert.codec 0 ∅).enc (repOf k)) ∈ OracleComp.support
        (wordHandle (ptSaveReplyAdv net q0) (WordInterface.net net) (WordInterface.net bitsPort)
          cert.codec ⟨0, cap, ∅⟩ ((), []) ((cert.codec 0 ∅).enc s0)) := by
      rw [wordHandle, WordCodec.decode_enc]
      dsimp only [ptSaveReplyAdv, StateT.run, s0]
      rw [ProbOracleComp.lowerWith_bind, OracleComp.support, OracleComp.mem_supportWith_map_iff]
      refine ⟨([], repOf k), ?_, rfl⟩
      rw [OracleComp.mem_supportWith_bind_iff]
      refine ⟨rawOf k, (WordInterface.net net).mem_support_lowerWith_query q0 (rawOf k) cap
        (Finset.le_sup (f := fun j => (repOf j).length) (Finset.mem_univ k)), ?_⟩
      rw [ProbOracleComp.lowerWith_pure]
      exact Set.mem_singleton _
    exact (cert.preserve ⟨0, cap, ∅⟩ ((), []) s0 _ hmem).trans
      (Nat.add_le_add_left (hsteady ⟨0, 0, ∅⟩ cap []) _)
  let φ (k : Fin N) : Fin (L + 1) × (Fin L → Bool) :=
    let w := (cert.codec 0 ∅).enc (repOf k)
    (⟨w.length, Nat.lt_succ_of_le (hlen k)⟩, fun i => w.getD i false)
  have hφ : Function.Injective φ := fun k₁ k₂ h => by
    have hlenEq : ((cert.codec 0 ∅).enc (repOf k₁)).length =
        ((cert.codec 0 ∅).enc (repOf k₂)).length := congrArg (Fin.val ∘ Prod.fst) h
    have hw : (cert.codec 0 ∅).enc (repOf k₁) = (cert.codec 0 ∅).enc (repOf k₂) :=
      List.ext_getElem hlenEq fun i hi _ => by
        have hbit := congrFun (congrArg Prod.snd h) ⟨i, hi.trans_le (hlen k₁)⟩
        dsimp only [φ] at hbit
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlenEq ▸ hi)] at hbit
        simpa only [Option.getD_some] using hbit
    have hraw := net.reply.injective ((cert.codec 0 ∅).enc.injective hw)
    have hrep := SFEOutput.output.inj (Option.some.inj (Sum.inl.inj hraw))
    exact Fin.ext (by simpa only [List.length_replicate] using congrArg List.length hrep)
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, N] at hcard
  omega

private theorem not_execCut_compSim_doubling {NQ NR : Type}
    (ideal : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2))
    (D : Adversary 2 (RoutedNetQ 2 (SFEInput (List Bool)) NQ)
      (RoutedNetR (SFEOutput (List Bool)) NR)
      (GMWCircuitFamilyIdealQ 2) (GMWCircuitFamilyIdealR 2))
    (Cset : Finset (Fin 2)) :
    ¬ (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort ideal).Tests
        (sfeFamilyPartyPort 2) bitsPort (compSim D (doublingAdv NQ NR)) Cset feedbackEnv :=
  fun h => not_adversaryCap_feedbackEnv (S := compSim D (doublingAdv NQ NR)) Cset
    (fun _ _ s => ⟨s, by
      simp only [compSim, Machine.comp, doublingAdv, StateT.run, Machine.runFrom_pure, map_pure]
      rfl⟩) h.2.1

/-- Broken protocol returning `some (.output [true])` on every party query before any input. -/
private def ptEager {NQ NR : Type} :
    Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) NQ (Unit ⊕ NR) := fun _ _ =>
  { State := Unit
    init := pure ()
    handle := fun
      | .inl _ => pure (some (.output [true]))
      | .inr _ => pure (.inl ()) }

private theorem exec_fsfePolyTime_earlyPoll {wIn wOut : ℕ → ℕ} {F : ℕ × List Bool → List Bool}
    {Q R : Type}
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2) Q R) (κ : ℕ) (z : List Bool) :
    (exec (fsfePolyTime 2 wIn wOut F).toProtocol S ∅ earlyPoll κ z).eval = PMF.pure false := by
  let M := execMachine (fsfePolyTime 2 wIn wOut F).toProtocol S κ ∅
  let s₀ : SFEFamilyState 2 := { secParam := κ }
  let mk (sA : (S κ ∅).State) : M.State := (sA, s₀)
  have hinit : M.init.eval = (S κ ∅).init.eval.map mk := by
    change ((S κ ∅).init >>= fun sA => pure (mk sA)).eval = _
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  refine eval_run_earlyPoll M κ z false hinit fun sA => ⟨none, mk sA, ?_, rfl⟩
  have hs : (M.handle (.inl ((0 : Fin 2), .query))).run (mk sA) = pure (none, mk sA) := by
    rw [execMachine_handle_inl_of_notMem _ S κ ∅ (by decide) .query (mk sA)]
    change (fun p : Option (SFEOutput (List Bool)) × SFEFamilyState 2 =>
      (p.1, (sA, p.2))) <$> ProbOracleComp.sample (pure (none, s₀)) = _
    rw [ProbOracleComp.sample_pure, map_pure]
    rfl
  rw [hs, Machine.closeEval_pure]

/-! ### Positive instantiations and width boundaries -/

-- 1. `OfHCom2` scaling-width (`κ + 1 → κ + 1`) instantiation on `ptSwap` across all four static
-- corruption sets: uniformity, real `IsPPT`, negligible error, both `EmulatesOn` forms, direct
-- `dummyAdversary` `Profile.execCut` witness (`ExecCap`, `Close`, `isPPT_ideal_exec`), designated
-- `compSim` `Profile.execCut` witness, `RuntimeBudget`-indexed `ConcreteWitness`, and closed laws.
private example {Q R : Type} (ctl : WordPort Q R) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHCom2 ptWidth ptWidth C
      let D := maliciousGMW2CircuitFamilyDummySimOfHCom2 ptWidth ptWidth C
      let ideal := (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
      let net := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
      let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetQ)
          (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHCom2NetR) :=
        scaleEnv ptRoutedMsg
      let Zb : Environment 2 _ _ (List Bool) (List Bool) := scaleEnv fun κ => List.replicate κ true
      let echo := doublingAdv MaliciousGMW2CircuitFamilyOfHCom2NetQ
        MaliciousGMW2CircuitFamilyOfHCom2NetR
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHCom2CompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHCom2Err ptWidth ptWidth C) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMW2CircuitFamilyOfHCom2Source ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π ideal ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal)
        π ideal ∧
      ∀ Cset : Finset (Fin 2),
        Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal D Cset Z ∧
        Computational.Close (exec π (dummyAdversary 2 _ _) Cset Z) (exec ideal D Cset Z) ∧
        IsPPT encBool (fun κ z => exec ideal D Cset Z κ z) ∧
        IsPPT encBool (fun κ z => exec π (dummyAdversary 2 _ _) Cset Z κ z) ∧
        Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort ideal
          (compSim D echo) Cset Zb ∧
        ∀ κ, Game.advantage (Computational.sampled (exec π echo Cset Zb) unaryDraw κ)
            (Computational.sampled (exec ideal (compSim D echo) Cset Zb) unaryDraw κ) ≤
          maliciousGMW2CircuitFamilyOfHCom2Err ptWidth ptWidth C κ := by
  obtain ⟨C, hcode, hπ, hneg, hdummy, hctl⟩ :=
    exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  let net := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
  have hF := fsfePolyTime_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp computable_succ_unary)
    computable_succ_unary ptSwap_polyTime
  have hmsg := computable_ptRoutedMsg maliciousGMW2CircuitFamilyOfHCom2CompNetPort
  have hbmsg : ComputableInPolyTime (fun κ => bitsPort.query (List.replicate κ true))
      encUnary encBits := ComputableInPolyTime.of_eq (f := fun κ => encUnary κ) fun _ => rfl
  have hd := maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy
  obtain ⟨huncap, hexec, -, -⟩ := hctl ctl
  obtain ⟨-, -, -, hclosed⟩ := hctl net
  obtain ⟨-, -, hwB, -⟩ := hctl bitsPort
  obtain ⟨wE, cwE⟩ := hwB _ ⟨doublingAdv_isPPT net, doublingAdv_steady net⟩
  obtain ⟨budget, -, hfloor, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (scaleEnv_isPPT hbmsg) unaryDraw_isPPT (fun _ => 0) (.const 0)
  refine ⟨C, hcode, hπ, hneg, huncap, hexec, fun Cset => ?_⟩
  have hZ : (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource net).Tests (sfeFamilyPartyPort 2) net
      (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg) :=
    ⟨scaleEnv_isPPT hmsg, scaleEnv_hasPolyRequestCost hmsg⟩
  exact ⟨(hdummy.carry Cset _ hZ).2, hdummy.close Cset _ hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hZ,
    (hclosed _ hd.1 hd.2.requestCostBounded Cset _ hZ.1 hZ.2).1,
    (wE.carry Cset _ ⟨scaleEnv_isPPT hbmsg, scaleEnv_hasPolyRequestCost hbmsg⟩).2,
    fun κ => cwE.bound κ (budget κ) Cset _ unaryDraw ⟨trivial, hfloor κ, hrun κ⟩⟩

-- 2. `OfHComAnd` scaling-width (`κ + 1 → κ + 1`) instantiation on `ptSwap`: exact zero-error
-- equality on `∅` and `{0, 1}` for arbitrary (possibly unbounded) `A, Z`, plus all witnesses,
-- `EmulatesOn` forms, `RuntimeBudget`-indexed `ConcreteWitness`, and closed ideal `IsPPT` law.
private example {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfHComAndNetQ MaliciousGMW2CircuitFamilyOfHComAndNetR Q R)
    (Zu : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool)) Q R) :
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      let π := maliciousGMW2CircuitFamilyProtocolOfHComAnd ptWidth ptWidth C
      let D := maliciousGMW2CircuitFamilyDummySimOfHComAnd ptWidth ptWidth C
      let ideal := (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
      let net := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
      let Z : Environment 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
          (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetQ)
          (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfHComAndNetR) :=
        scaleEnv ptRoutedMsg
      let Zb : Environment 2 _ _ (List Bool) (List Bool) := scaleEnv fun κ => List.replicate κ true
      let echo := doublingAdv MaliciousGMW2CircuitFamilyOfHComAndNetQ
        MaliciousGMW2CircuitFamilyOfHComAndNetR
      ComputableInPolyTime (fun κ => (C κ).code) encUnary Boolean.encCode ∧
      π.IsPPT (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfHComAndCompNetPort ∧
      Negligible (maliciousGMW2CircuitFamilyOfHComAndErr ptWidth ptWidth C) ∧
      (∀ κ z, (exec π A ∅ Zu κ z).eval = (exec ideal (compSim D A) ∅ Zu κ z).eval ∧
        (exec π A {0, 1} Zu κ z).eval = (exec ideal (compSim D A) {0, 1} Zu κ z).eval) ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMW2CircuitFamilyOfHComAndSource ctl)
        (maliciousGMWCircuitFamilyTarget 2 Q R) π ideal ∧
      Computational.EmulatesOn (sfeFamilyPartyPort 2) ctl
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource ctl)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) ctl ideal)
        π ideal ∧
      ∀ Cset : Finset (Fin 2),
        Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal D Cset Z ∧
        Computational.Close (exec π (dummyAdversary 2 _ _) Cset Z) (exec ideal D Cset Z) ∧
        IsPPT encBool (fun κ z => exec ideal D Cset Z κ z) ∧
        Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort ideal
          (compSim D echo) Cset Zb ∧
        ∀ κ, Game.advantage (Computational.sampled (exec π echo Cset Zb) unaryDraw κ)
            (Computational.sampled (exec ideal (compSim D echo) Cset Zb) unaryDraw κ) ≤
          maliciousGMW2CircuitFamilyOfHComAndErr ptWidth ptWidth C κ := by
  obtain ⟨C, hcode, hπ, hneg, heq, hdummy, hctl⟩ :=
    exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  let net := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
  have hF := fsfePolyTime_isPPT 2 (ComputableInPolyTime.unary_to_binary.comp computable_succ_unary)
    computable_succ_unary ptSwap_polyTime
  have hmsg := computable_ptRoutedMsg maliciousGMW2CircuitFamilyOfHComAndCompNetPort
  have hbmsg : ComputableInPolyTime (fun κ => bitsPort.query (List.replicate κ true))
      encUnary encBits := ComputableInPolyTime.of_eq (f := fun κ => encUnary κ) fun _ => rfl
  obtain ⟨huncap, hexec, -, -⟩ := hctl ctl
  obtain ⟨-, -, hwB, -⟩ := hctl bitsPort
  obtain ⟨wE, cwE⟩ := hwB _ ⟨doublingAdv_isPPT net, doublingAdv_steady net⟩
  obtain ⟨budget, -, hfloor, hrun⟩ := Computational.exists_polyRuntimeSchedule
    (scaleEnv_isPPT hbmsg) unaryDraw_isPPT (fun _ => 0) (.const 0)
  refine ⟨C, hcode, hπ, hneg,
    fun κ z => ⟨heq A (by decide) Zu κ z, heq A (by decide) Zu κ z⟩,
    huncap, hexec, fun Cset => ?_⟩
  have hZ : (maliciousGMW2CircuitFamilyOfHComAndExecCutSource net).Tests (sfeFamilyPartyPort 2) net
      (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg) :=
    ⟨scaleEnv_isPPT hmsg, scaleEnv_hasPolyRequestCost hmsg⟩
  exact ⟨(hdummy.carry Cset _ hZ).2, hdummy.close Cset _ hZ,
    hdummy.isPPT_ideal_exec rfl (fun h => h.2)
      (WordPort.computable_partyIndex sfeFamilyInputPort) hF.toProtocol hZ,
    (wE.carry Cset _ ⟨scaleEnv_isPPT hbmsg, scaleEnv_hasPolyRequestCost hbmsg⟩).2,
    fun κ => cwE.bound κ (budget κ) Cset _ unaryDraw ⟨trivial, hfloor κ, hrun κ⟩⟩

-- 3. Asymmetric-width (`κ + 1 → 1`, with implicit `false` padding for party `1`) and zero-width
-- (`0 → 0`) boundary instantiations for `OfHCom2` and `OfHComAnd`.
private example :
    let notHead : ℕ × List Bool → List Bool := fun p => [!p.2.headD false]
    polyTimeSFEEval 2 1 (fun u => notHead (0, u)) (fun _ => [false]) 0 = [true] ∧
    polyTimeSFEEval 2 1 (fun u => notHead (0, u)) (fun _ => [false]) 1 = [false] ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * 1),
      ∀ Cset : Finset (Fin 2),
        Computational.Close
          (exec (maliciousGMW2CircuitFamilyProtocolOfHCom2 ptWidth (fun _ => 1) C)
            (dummyAdversary 2 _ _) Cset earlyPoll)
          (exec (fsfePolyTime 2 ptWidth (fun _ => 1) notHead).toProtocol
            (maliciousGMW2CircuitFamilyDummySimOfHCom2 ptWidth (fun _ => 1) C) Cset earlyPoll)) ∧
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * 0) (2 * 0),
      ∀ Cset : Finset (Fin 2),
        Computational.Close
          (exec (maliciousGMW2CircuitFamilyProtocolOfHComAnd (fun _ => 0) (fun _ => 0) C)
            (dummyAdversary 2 _ _) Cset earlyPoll)
          (exec (fsfePolyTime 2 (fun _ => 0) (fun _ => 0) (fun _ => [])).toProtocol
            (maliciousGMW2CircuitFamilyDummySimOfHComAnd (fun _ => 0) (fun _ => 0) C)
            Cset earlyPoll)) := by
  intro notHead
  have hnh : ComputableInPolyTime notHead (encProd encUnary encBits) encBits := by
    dsimp only [notHead]
    realize_ppt
  obtain ⟨C₁, -, -, -, hd₁, -⟩ :=
    exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary (.const 1) hnh
  obtain ⟨C₂, -, -, -, -, hd₂, -⟩ :=
    exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier
      (.const 0) (.const 0) (.const [])
  exact ⟨rfl, rfl,
    ⟨C₁, fun Cset => hd₁.close Cset earlyPoll
      (earlyPoll_tests maliciousGMW2CircuitFamilyOfHCom2RealNetPort)⟩,
    ⟨C₂, fun Cset => hd₂.close Cset earlyPoll
      (earlyPoll_tests maliciousGMW2CircuitFamilyOfHComAndRealNetPort)⟩⟩

-- 4. `OfBitOT` execution-capped call-indexed `ConcreteWitness` into `Profile.execCut` of
-- `fsfePolyTime`: (a) compiled scaling-width `ptSwap` at every `Cset` (including `Cset = {1}` at
-- call index `q = 4` on `scaleEnv`, and `Cset = {0}` at `q = 0`), and (b) explicit `andCircuit`
-- computing `ptAnd` at `κ = 80, q = 4`, achieving strictly positive error and sampled advantage
-- strictly `< 1` while carrying `ExecCap`.
private example :
    (∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      (∀ (Cset : Finset (Fin 2)) (κ : ℕ),
        Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2)
          maliciousGMW2CircuitFamilyOfBitOTRealNetPort
          (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
          (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT ptWidth ptWidth C)
            (dummyAdversary 2 _ _)) Cset (scaleEnv ptRoutedMsg) ∧
        Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2CircuitFamilyProtocolOfBitOT ptWidth ptWidth C)
                (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg)) unaryDraw κ)
            (Computational.sampled
              (exec (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
                (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT ptWidth ptWidth C)
                  (dummyAdversary 2 _ _)) Cset (scaleEnv ptRoutedMsg)) unaryDraw κ) ≤
          maliciousGMW2CircuitFamilyOfBitOTErr ptWidth ptWidth C κ 4) ∧
      ∀ κ : ℕ,
        Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2CircuitFamilyProtocolOfBitOT ptWidth ptWidth C)
                (dummyAdversary 2 _ _) {0} (scaleEnv ptRoutedMsg)) unaryDraw κ)
            (Computational.sampled
              (exec (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
                (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT ptWidth ptWidth C)
                  (dummyAdversary 2 _ _)) {0} (scaleEnv ptRoutedMsg)) unaryDraw κ) ≤
          maliciousGMW2CircuitFamilyOfBitOTErr ptWidth ptWidth C κ 0) ∧
    0 < maliciousGMW2CircuitFamilyOfBitOTErr (fun _ => 1) (fun _ => 1)
        (fun _ => andCircuit) 80 4 ∧
    ∀ Cset : Finset (Fin 2),
      Computational.ExecCap (sfeFamilyPartyPort 2) (sfeBackPort 2)
        maliciousGMW2CircuitFamilyOfBitOTRealNetPort
        (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) ptAnd).toProtocol
        (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun _ => 1) (fun _ => 1)
          (fun _ => andCircuit)) (dummyAdversary 2 _ _)) Cset (scaleEnv ptRoutedMsg) ∧
      Game.advantage
        (Computational.sampled
          (exec (maliciousGMW2CircuitFamilyProtocolOfBitOT (fun _ => 1) (fun _ => 1)
            (fun _ => andCircuit)) (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg))
          unaryDraw 80)
        (Computational.sampled
          (exec (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) ptAnd).toProtocol
            (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun _ => 1) (fun _ => 1)
              (fun _ => andCircuit)) (dummyAdversary 2 _ _)) Cset (scaleEnv ptRoutedMsg))
          unaryDraw 80) < 1 := by
  have hmsg := computable_ptRoutedMsg maliciousGMW2CircuitFamilyOfBitOTCompNetPort
  have hZ : ∀ Cset,
      (maliciousGMW2CircuitFamilyOfBitOTExecCutSource
        maliciousGMW2CircuitFamilyOfBitOTRealNetPort).Tests
        (sfeFamilyPartyPort 2) maliciousGMW2CircuitFamilyOfBitOTRealNetPort
        (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg) :=
    fun _ => ⟨scaleEnv_isPPT hmsg, scaleEnv_hasPolyRequestCost hmsg⟩
  have ht : ∀ (Cset : Finset (Fin 2)) (κ : ℕ),
      (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource
        maliciousGMW2CircuitFamilyOfBitOTRealNetPort).tester κ 4
        (dummyAdversary 2 _ _) Cset (scaleEnv ptRoutedMsg) unaryDraw := by
    intro Cset κ
    refine ⟨hZ Cset, .inr fun z _ => ?_⟩
    rw [absorbAdversary_dummy]
    exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  have hd := maliciousGMW2CircuitFamilyOfBitOTSource_eligible_dummy
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2
    computable_succ_unary computable_succ_unary ptSwap_polyTime
  have cw := maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier
    (wIn := ptWidth) (wOut := ptWidth) (F := ptSwap)
    C computable_succ_unary hcode hC maliciousGMW2CircuitFamilyOfBitOTRealNetPort hd
  have cwAnd := maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier
    (wIn := fun _ => 1) (wOut := fun _ => 1) (F := ptAnd)
    (fun _ => andCircuit) (.const 1) (.const andCircuit.code) ptAnd_eval
    maliciousGMW2CircuitFamilyOfBitOTRealNetPort hd
  refine ⟨⟨C, fun Cset κ =>
      ⟨(cw.carry κ 4 Cset (scaleEnv ptRoutedMsg) unaryDraw (ht Cset κ)).2,
        cw.bound κ 4 Cset (scaleEnv ptRoutedMsg) unaryDraw (ht Cset κ)⟩,
      fun κ => cw.bound κ 0 {0} (scaleEnv ptRoutedMsg) unaryDraw
        ⟨hZ {0}, .inl (.inl (by decide))⟩⟩,
    ptAnd_bitOTErr_bounds.1, fun Cset =>
      ⟨(cwAnd.carry 80 4 Cset (scaleEnv ptRoutedMsg) unaryDraw (ht Cset 80)).2,
        (cwAnd.bound 80 4 Cset (scaleEnv ptRoutedMsg) unaryDraw (ht Cset 80)).trans_lt
          ptAnd_bitOTErr_bounds.2⟩⟩

/-! ### Non-steady reply-storing adversary (`ptSaveReplyAdv`) across all three hybrids -/

-- 5. `OfHCom2`: `ptSaveReplyAdv` is rejected by both source profiles, yet accepted by both closed
-- strict-PPT real and ideal `fsfePolyTime` output laws on `(κ, z)`-scaling `kzScaleEnv`.
private example (Cset : Finset (Fin 2)) :
    let net := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
    let A := ptSaveReplyAdv net (.inr (.inl ()))
    let Z : Environment 2 _ _ (List Bool) (List Bool) := kzScaleEnv 2 bitsMsg
    ¬ (maliciousGMW2CircuitFamilyOfHCom2Source bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource bitsPort).Eligible bitsPort A ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      IsPPT encBool (fun κ z =>
        exec (maliciousGMW2CircuitFamilyProtocolOfHCom2 ptWidth ptWidth C) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
          (compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 ptWidth ptWidth C) A)
          Cset Z κ z) := by
  intro net A Z
  have hns := not_steady_ptSaveReplyAdv net (.inr (.inl ()))
  obtain ⟨C, -, -, -, -, hctl⟩ :=
    exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  obtain ⟨-, -, -, hclosed⟩ := hctl bitsPort
  exact ⟨fun h => hns h.2, fun h => hns h.2, C,
    hclosed A (ptSaveReplyAdv_isPPT net _) (ptSaveReplyAdv_costBounded net _) Cset Z
      (kzScaleEnv_isPPT 2 bitsPort computable_bitsMsg)
      (kzScaleEnv_hasPolyCost 2 bitsPort computable_bitsMsg)⟩

-- 6. `OfHComAnd`: `ptSaveReplyAdv` is rejected by both source profiles, yet accepted by both closed
-- strict-PPT real and ideal `fsfePolyTime` output laws on `(κ, z)`-scaling `kzScaleEnv`.
private example (Cset : Finset (Fin 2)) :
    let net := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
    let A := ptSaveReplyAdv net (.inr (.inl ()))
    let Z : Environment 2 _ _ (List Bool) (List Bool) := kzScaleEnv 2 bitsMsg
    ¬ (maliciousGMW2CircuitFamilyOfHComAndSource bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Eligible bitsPort A ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      IsPPT encBool (fun κ z =>
        exec (maliciousGMW2CircuitFamilyProtocolOfHComAnd ptWidth ptWidth C) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
          (compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd ptWidth ptWidth C) A)
          Cset Z κ z) := by
  intro net A Z
  have hns := not_steady_ptSaveReplyAdv net (.inr (.inl ()))
  obtain ⟨C, -, -, -, -, -, hctl⟩ :=
    exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  obtain ⟨-, -, -, hclosed⟩ := hctl bitsPort
  exact ⟨fun h => hns h.2, fun h => hns h.2, C,
    hclosed A (ptSaveReplyAdv_isPPT net _) (ptSaveReplyAdv_costBounded net _) Cset Z
      (kzScaleEnv_isPPT 2 bitsPort computable_bitsMsg)
      (kzScaleEnv_hasPolyCost 2 bitsPort computable_bitsMsg)⟩

-- 7. `OfBitOT`: `ptSaveReplyAdv` is rejected by `OfBitOTSource`, `OfBitOTExecCutSource`, and
-- `OfBitOTExecCutCallSource`, yet accepted by the steadiness-free real-side law and
-- `isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost` on `kzScaleEnv` for every `Cset`.
private example (Cset : Finset (Fin 2)) :
    let net := maliciousGMW2CircuitFamilyOfBitOTRealNetPort
    let A := ptSaveReplyAdv net (.inr (.inl ()))
    let Z : Environment 2 _ _ (List Bool) (List Bool) := kzScaleEnv 2 bitsMsg
    ¬ (maliciousGMW2CircuitFamilyOfBitOTSource bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMW2CircuitFamilyOfBitOTExecCutSource bitsPort).Eligible bitsPort A ∧
    ¬ (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource bitsPort).adversary A ∧
    ∃ C : (κ : ℕ) → Circuit Boolean.signature (2 * ptWidth κ) (2 * ptWidth κ),
      IsPPT encBool (fun κ z =>
        exec (maliciousGMW2CircuitFamilyProtocolOfBitOT ptWidth ptWidth C) A Cset Z κ z) ∧
      IsPPT encBool (fun κ z =>
        exec (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
          (compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT ptWidth ptWidth C) A)
          Cset Z κ z) := by
  intro net A Z
  have hns := not_steady_ptSaveReplyAdv net (.inr (.inl ()))
  have hA := ptSaveReplyAdv_isPPT net (.inr (.inl ()))
  have hAc := ptSaveReplyAdv_costBounded net (.inr (.inl ()))
  have hZ := kzScaleEnv_isPPT 2 bitsPort computable_bitsMsg
  have hZc := kzScaleEnv_hasPolyCost 2 bitsPort computable_bitsMsg
  obtain ⟨C, hcode, hC, -⟩ := exists_circuitFamily_eval_exec_eq_fsfePolyTime 2
    computable_succ_unary computable_succ_unary ptSwap_polyTime
  exact ⟨fun h => hns h.2, fun h => hns h.2, fun h => hns h.2, C,
    isPPT_real_exec_maliciousGMW2CircuitFamilyOfBitOT_execCut
      C computable_succ_unary hcode hA hAc Cset hZ hZc,
    isPPT_ideal_exec_maliciousGMW2OfBitOT_fsfePolyTime_of_cost
      C computable_succ_unary hcode hC hA hAc Cset hZ hZc⟩

/-! ### `#10521` echo-doubling `Profile.execCut` separations and call-budget boundary -/

-- 8. `OfHCom2` and `OfHComAnd`: `doublingAdv` with `feedbackEnv` passes the uncapped source
-- (giving a simulator with `Close` against `fsfePolyTime`), yet fails `ExecCutSource`, fails
-- `Profile.execCut` of `fsfePolyTime` for `compSim D echo`, and admits no witness from the uncapped
-- source into `Profile.execCut`.
private example (Cset : Finset (Fin 2)) :
    let ideal := (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort ideal
    let e₁ := doublingAdv MaliciousGMW2CircuitFamilyOfHCom2NetQ
      MaliciousGMW2CircuitFamilyOfHCom2NetR
    let e₂ := doublingAdv MaliciousGMW2CircuitFamilyOfHComAndNetQ
      MaliciousGMW2CircuitFamilyOfHComAndNetR
    let s₁ := maliciousGMW2CircuitFamilyOfHCom2Source bitsPort
    let s₂ := maliciousGMW2CircuitFamilyOfHComAndSource bitsPort
    (∃ C, let π := maliciousGMW2CircuitFamilyProtocolOfHCom2 ptWidth ptWidth C
      let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHCom2 ptWidth ptWidth C) e₁
      (∃ S', Computational.Close (exec π e₁ Cset feedbackEnv) (exec ideal S' Cset feedbackEnv)) ∧
      ¬ (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource bitsPort).Tests
          (sfeFamilyPartyPort 2) bitsPort e₁ Cset feedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 2) bitsPort s₁ tgt π ideal e₁ S)) ∧
    (∃ C, let π := maliciousGMW2CircuitFamilyProtocolOfHComAnd ptWidth ptWidth C
      let S := compSim (maliciousGMW2CircuitFamilyDummySimOfHComAnd ptWidth ptWidth C) e₂
      (∃ S', Computational.Close (exec π e₂ Cset feedbackEnv) (exec ideal S' Cset feedbackEnv)) ∧
      ¬ (maliciousGMW2CircuitFamilyOfHComAndExecCutSource bitsPort).Tests
          (sfeFamilyPartyPort 2) bitsPort e₂ Cset feedbackEnv ∧
      ¬ tgt.Tests (sfeFamilyPartyPort 2) bitsPort S Cset feedbackEnv ∧
      ¬ Nonempty (Computational.Witness (sfeFamilyPartyPort 2) bitsPort s₂ tgt π ideal e₂ S)) := by
  intro ideal tgt e₁ e₂ s₁ s₂
  have he₁ : s₁.Eligible bitsPort e₁ :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  have he₂ : s₂.Eligible bitsPort e₂ :=
    ⟨doublingAdv_isPPT _, doublingAdv_steady _⟩
  obtain ⟨C₁, -, -, -, -, hc₁⟩ :=
    exists_maliciousGMW2OfHCom2_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  obtain ⟨C₂, -, -, -, -, -, hc₂⟩ :=
    exists_maliciousGMW2OfHComAnd_emulatesOn_fsfePolyTime_of_syncBarrier
      computable_succ_unary computable_succ_unary ptSwap_polyTime
  obtain ⟨hu₁, -, hw₁, -⟩ := hc₁ bitsPort
  obtain ⟨hu₂, -, hw₂, -⟩ := hc₂ bitsPort
  obtain ⟨S₁', wu₁⟩ := hu₁ e₁ he₁
  obtain ⟨S₂', wu₂⟩ := hu₂ e₂ he₂
  have hr₁ := not_execCut_compSim_doubling ideal
    (maliciousGMW2CircuitFamilyDummySimOfHCom2 ptWidth ptWidth C₁) Cset
  have hr₂ := not_execCut_compSim_doubling ideal
    (maliciousGMW2CircuitFamilyDummySimOfHComAnd ptWidth ptWidth C₂) Cset
  exact ⟨⟨C₁, ⟨S₁', wu₁.close Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩⟩,
      fun h => hr₁ ((hw₁ e₁ he₁).1.carry Cset feedbackEnv h), hr₁,
      fun ⟨w⟩ => hr₁ (w.carry Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩)⟩,
    ⟨C₂, ⟨S₂', wu₂.close Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩⟩,
      fun h => hr₂ ((hw₂ e₂ he₂).1.carry Cset feedbackEnv h), hr₂,
      fun ⟨w⟩ => hr₂ (w.carry Cset feedbackEnv ⟨feedbackEnv_isPPT, trivial⟩)⟩⟩

-- 9. `OfBitOT`: `doublingAdv` with `feedbackEnv` passes the uncapped `CallSource` at every `Cset`
-- (including `Cset = {1}` at call budget `2 * κ + 3`), yet is rejected by `ExecCutCallSource` and
-- by the `Profile.execCut` call-indexed target of `fsfePolyTime`; additionally, at `Cset = {1}`,
-- `earlyPoll` is rejected at call budget `0` and accepted at call budget `1`.
private example (Cset : Finset (Fin 2)) (κ : ℕ) :
    let ideal := (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) ptAnd).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) bitsPort ideal
    let ctgt : Computational.ConcreteProfile 2 _ _ _ _ (List Bool) (List Bool) ℕ :=
      { adversary := tgt.Eligible bitsPort
        tester := fun _ _ S C Z _ => tgt.Tests (sfeFamilyPartyPort 2) bitsPort S C Z }
    let echo := doublingAdv MaliciousGMW2CircuitFamilyOfBitOTNetQ
      MaliciousGMW2CircuitFamilyOfBitOTNetR
    let π := maliciousGMW2CircuitFamilyProtocolOfBitOT (fun _ => 1) (fun _ => 1)
      (fun _ => andCircuit)
    let S := compSim (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun _ => 1) (fun _ => 1)
      (fun _ => andCircuit)) echo
    let net := maliciousGMW2CircuitFamilyOfBitOTRealNetPort
    let dum := dummyAdversary 2
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR)
    (maliciousGMW2CircuitFamilyOfBitOTCallSource bitsPort).tester κ (2 * κ + 3)
        echo Cset feedbackEnv unaryDraw ∧
    ¬ (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource bitsPort).tester κ (2 * κ + 3)
        echo Cset feedbackEnv unaryDraw ∧
    ¬ Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTCallSource bitsPort) ctgt
        π ideal echo S (fun _ q => q)
        (maliciousGMW2CircuitFamilyOfBitOTErr (fun _ => 1) (fun _ => 1) (fun _ => andCircuit)) ∧
    ¬ (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource net).tester κ 0
        dum {1} earlyPoll unaryDraw ∧
    (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource net).tester κ 1
        dum {1} earlyPoll unaryDraw := by
  intro ideal tgt ctgt echo π S net dum
  have hE : (maliciousGMW2CircuitFamilyOfBitOTExecCutSource bitsPort).Eligible bitsPort echo :=
    ⟨doublingAdv_isPPT net, doublingAdv_steady net⟩
  have hcall : (maliciousGMW2CircuitFamilyOfBitOTCallSource bitsPort).tester κ (2 * κ + 3)
      echo Cset feedbackEnv unaryDraw := .inr fun z _ => by
    have hAb : (echo κ Cset).IsBounded 0 := ⟨.pure _ 0, fun _ _ => .pure _ 0⟩
    have hq : OracleComp.IsQueryBounded
        (feedbackEnv (In := SFEInput (List Bool)) (Out := SFEOutput (List Bool)) κ z) (κ + 1) :=
      (feedbackIter_isQueryBounded (κ + 1) [true]).bind fun _ => .pure _ 0
    have hlink : OracleComp.IsQueryBounded (absorbAdversary Cset echo feedbackEnv κ z)
        (2 * κ + 3) :=
      (Machine.isQueryBounded_link (Machine.isBounded_liftRight _ hAb) hq).mono (by omega)
    exact OracleComp.IsCostBounded.of_le hlink fun op => by cases op <;> simp
  have hrej := not_execCut_compSim_doubling ideal
    (maliciousGMW2CircuitFamilyDummySimOfBitOT (fun _ => 1) (fun _ => 1) (fun _ => andCircuit)) Cset
  have cw := maliciousGMW2OfBitOT_execCut_concreteWitness_fsfePolyTime_of_syncBarrier
    (fun _ => andCircuit) (.const 1) (.const andCircuit.code) ptAnd_eval bitsPort hE
  refine ⟨hcall, fun h => hrej (cw.carry κ (2 * κ + 3) Cset feedbackEnv unaryDraw h),
    fun w => hrej (w.carry κ (2 * κ + 3) Cset feedbackEnv unaryDraw hcall), ?_, ?_⟩
  · rintro ⟨_, hE' | hq0⟩
    · exact absurd hE' (by decide)
    · have h0 := hq0 (encUnary κ) (by simp [unaryDraw])
      rw [absorbAdversary_dummy] at h0
      exact absurd (OracleComp.IsCostBounded.liftBind_iff.mp h0).1 (by decide)
  · refine ⟨earlyPoll_tests net, .inr fun z _ => ?_⟩
    rw [absorbAdversary_dummy]
    exact (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-! ### Premature-output broken-protocol refutations against `fsfePolyTime` -/

-- 10. `ptEager` fails both uncapped and `Profile.execCut` `EmulatesOn` of `fsfePolyTime` for both
-- `OfHCom2` and `OfHComAnd`.
private example :
    let ideal := (fsfePolyTime 2 ptWidth ptWidth ptSwap).toProtocol
    let n₁ := maliciousGMW2CircuitFamilyOfHCom2RealNetPort
    let n₂ := maliciousGMW2CircuitFamilyOfHComAndRealNetPort
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) n₁
        (maliciousGMW2CircuitFamilyOfHCom2Source n₁)
        (maliciousGMWCircuitFamilyTarget 2 _ _) ptEager ideal ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) n₁
        (maliciousGMW2CircuitFamilyOfHCom2ExecCutSource n₁)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) n₁ ideal)
        ptEager ideal ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) n₂
        (maliciousGMW2CircuitFamilyOfHComAndSource n₂)
        (maliciousGMWCircuitFamilyTarget 2 _ _) ptEager ideal ∧
    ¬ Computational.EmulatesOn (sfeFamilyPartyPort 2) n₂
        (maliciousGMW2CircuitFamilyOfHComAndExecCutSource n₂)
        (Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) n₂ ideal)
        ptEager ideal := by
  intro ideal n₁ n₂
  have heager {NQ NR : Type} (κ : ℕ) (z : List Bool) :
      (exec (ptEager (NQ := NQ) (NR := NR)) (dummyAdversary 2 _ _) ∅ earlyPoll κ z).eval =
        PMF.pure true :=
    eval_run_earlyPoll (execMachine ptEager (dummyAdversary 2 _ _) κ ∅) κ z true
      (PMF.map_id _).symm fun s => ⟨_, s, rfl, rfl⟩
  have ht₁ := earlyPoll_tests n₁
  have ht₂ := earlyPoll_tests n₂
  have hd₁ := maliciousGMW2CircuitFamilyOfHCom2Source_eligible_dummy
  have hd₂ := maliciousGMW2CircuitFamilyOfHComAndSource_eligible_dummy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, w⟩ := h _ hd₁
    exact not_close_of_eval heager (exec_fsfePolyTime_earlyPoll S) (w.close ∅ _ ⟨ht₁.1, trivial⟩)
  · obtain ⟨S, w⟩ := h _ hd₁
    exact not_close_of_eval heager (exec_fsfePolyTime_earlyPoll S) (w.close ∅ _ ht₁)
  · obtain ⟨S, w⟩ := h _ hd₂
    exact not_close_of_eval heager (exec_fsfePolyTime_earlyPoll S) (w.close ∅ _ ⟨ht₂.1, trivial⟩)
  · obtain ⟨S, w⟩ := h _ hd₂
    exact not_close_of_eval heager (exec_fsfePolyTime_earlyPoll S) (w.close ∅ _ ht₂)

-- 11. `ptEager` fails the `OfBitOT` execution-capped call-indexed `ConcreteWitness` against
-- `fsfePolyTime` for every simulator `S` (using `κ = 80, q = 4, Cset = ∅`, where `err < 1`).
private example
    (S : ExecAdversary 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      (SFEBackdoor 2) (SFEBackdoorReply 2)
      (RoutedNetQ 2 (SFEInput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetQ)
      (RoutedNetR (SFEOutput (List Bool)) MaliciousGMW2CircuitFamilyOfBitOTNetR)) :
    let net := maliciousGMW2CircuitFamilyOfBitOTRealNetPort
    let ideal := (fsfePolyTime 2 (fun _ => 1) (fun _ => 1) ptAnd).toProtocol
    let tgt := Computational.Profile.execCut (sfeFamilyPartyPort 2) (sfeBackPort 2) net ideal
    ¬ Computational.ConcreteWitness (maliciousGMW2CircuitFamilyOfBitOTExecCutCallSource net)
        { adversary := tgt.Eligible net
          tester := fun _ _ S' C Z _ => tgt.Tests (sfeFamilyPartyPort 2) net S' C Z }
        ptEager ideal (dummyAdversary 2 _ _) S (fun _ q => q)
        (maliciousGMW2CircuitFamilyOfBitOTErr (fun _ => 1) (fun _ => 1) (fun _ => andCircuit)) := by
  intro net ideal tgt
  let bad : Protocol 2 (SFEInput (List Bool)) (SFEOutput (List Bool))
      MaliciousGMW2CircuitFamilyOfBitOTNetQ MaliciousGMW2CircuitFamilyOfBitOTNetR := ptEager
  have heager (κ : ℕ) (z : List Bool) :
      (exec bad (dummyAdversary 2 _ _) ∅ earlyPoll κ z).eval = PMF.pure true :=
    eval_run_earlyPoll (execMachine bad (dummyAdversary 2 _ _) κ ∅) κ z true
      (PMF.map_id _).symm fun s => ⟨_, s, rfl, rfl⟩
  refine Computational.ConcreteWitness.not_of_lt 80 4 ∅ earlyPoll unaryDraw
    ⟨earlyPoll_tests net, .inl (.inr (by decide))⟩ ?_
  have hadv : Game.advantage
      (Computational.sampled (exec bad (dummyAdversary 2 _ _) ∅ earlyPoll) unaryDraw 80)
      (Computational.sampled (exec ideal S ∅ earlyPoll) unaryDraw 80) = 1 := by
    simp [-exec_dummyAdversary, Computational.sampled, unaryDraw, heager,
      exec_fsfePolyTime_earlyPoll, ideal, Game.advantage_pure_false, Game.succProbability]
  exact lt_of_lt_of_eq ptAnd_bitOTErr_bounds.2 hadv.symm

end CslibFrontierTests.Crypto.UCPolyTimeSFETwoParty
