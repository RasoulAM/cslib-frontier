/-
Copyright (c) 2026 Abdulrahman Diaa, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Topology
public import CslibFrontier.Foundations.Data.BitString.RippleCarry
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Tactic.FinIndex

/-!
# Ripple-carry addition circuits

The Kolesnikov–Schneider adder [KolesnikovSchneider2008] has an initial false carry and
five gates per bit, with one nonlinear gate per bit. It computes addition modulo `2 ^ k`.
Its designated sum wires are distinct and terminal.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString

private def fullAdderStageProg : Program (fullSignature 2 Bool) 3 5 :=
  let xorOp : (fullSignature 2 Bool).Op := .fn fun v => xor (v 0) (v 1)
  let andOp : (fullSignature 2 Bool).Op := .fn fun v => v 0 && v 1
  ((((Program.empty.gate ⟨xorOp, ![.input 0, .input 2]⟩).gate
      ⟨xorOp, ![.input 1, .input 2]⟩).gate
      ⟨xorOp, ![.gate 0, .input 1]⟩).gate
      ⟨andOp, ![.gate 0, .gate 1]⟩).gate
      ⟨xorOp, ![.input 2, .gate 3]⟩

private theorem trace_fullAdderStageProg_sum (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 2) =
      fullAdderSum (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 2) =
        fullAdderSum a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem trace_fullAdderStageProg_carry (x : Fin 3 → Bool) :
    fullAdderStageProg.trace (fullInterpretation (k := 2)) x (.gate 4) =
      fullAdderCarry (x 0) (x 1) (x 2) := by
  have h : ∀ a b c : Bool,
      fullAdderStageProg.trace (fullInterpretation (k := 2)) ![a, b, c] (.gate 4) =
        fullAdderCarry a b c := by decide
  have hx : x = ![x 0, x 1, x 2] := funext fun i => by fin_cases i <;> rfl
  conv_lhs => rw [hx]
  exact h (x 0) (x 1) (x 2)

private theorem fullAdderStageProg_lines_ne_sum (g : Fin 5)
    (s : Fin ((fullSignature 2 Bool).Arity (fullAdderStageProg.lines g).op)) :
    (fullAdderStageProg.lines g).wires s ≠ .gate 2 := by
  fin_cases g <;> fin_cases s <;> decide

private theorem nonlinearCost_fullAdderStageProg :
    fullAdderStageProg.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 1 := by
  simp only [fullAdderStageProg, Program.cost_gate, Program.cost_empty, nonlinearCost_fullBinaryXor,
    nonlinearCost_fullBinaryAnd]

private def rippleStagesProg (k : ℕ) :
    (m : ℕ) → m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1) :=
  Nat.rec (motive := fun m => m ≤ k → Program (fullSignature 2 Bool) (k + k) (5 * m + 1))
    (fun _ => Program.empty.gate ⟨.con false, Fin.elim0⟩)
    (fun m ih hm =>
      (ih (Nat.le_of_succ_le hm)).append
        ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
          .gate (Fin.last (5 * m))]
        fullAdderStageProg)

private theorem rippleStagesProg_succ (k m : ℕ) (hm : m + 1 ≤ k) :
    rippleStagesProg k (m + 1) hm =
      (rippleStagesProg k m (Nat.le_of_succ_le hm)).append
        ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
          .gate (Fin.last (5 * m))]
        fullAdderStageProg := rfl

/-- Explicit `k`-bit Kolesnikov–Schneider ripple-carry adder circuit over `fullSignature 2 Bool`:
takes `Fin.append a b` (`a, b : BitString k`), uses `5 * k + 1` gates (exact nonlinear cost `k`),
and outputs the `k` sum bits on dedicated terminal gates `5 * j + 3`. -/
def rippleAddCircuit (k : ℕ) : Circuit (fullSignature 2 Bool) (k + k) k where
  size := 5 * k + 1
  program := rippleStagesProg k k le_rfl
  outputs j := .gate ⟨5 * j.val + 3, by omega⟩

/-- `rippleAddCircuit k` has `5 * k + 1` gates (`1` initial `false` carry gate plus `k` 5-gate
full-adder stages). -/
theorem size_rippleAddCircuit (k : ℕ) : (rippleAddCircuit k).size = 5 * k + 1 := by rfl

private theorem trace_rippleStagesProg_carry {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate (Fin.last (5 * m))) =
        rippleCarry a b m
  | 0, _ => rfl
  | m + 1, hm => by
    have hlast : (Wire.gate (Fin.last (5 * (m + 1))) : Wire (k + k) (5 * (m + 1) + 1)) =
        Program.appendedWire (g₂ := 5)
          ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
            .gate (Fin.last (5 * m))]
          (.gate 4) := rfl
    rw [rippleStagesProg_succ, hlast, Program.trace_append_appendedWire,
      trace_fullAdderStageProg_carry]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
      trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), rippleCarry,
      dite_eq_left (Nat.lt_of_succ_le hm)]

private theorem trace_rippleStagesProg_sum {k : ℕ} (a b : BitString k) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m),
      (rippleStagesProg k m hm).trace (fullInterpretation (k := 2)) (Fin.append a b)
          (.gate ⟨5 * j.val + 3, by omega⟩) =
        rippleAdd a b j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj => by
    by_cases hjm : j.val = m
    · have hsum : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          Program.appendedWire (g₂ := 5)
            ![.input (Fin.castAdd k ⟨m, hm⟩), .input (Fin.natAdd k ⟨m, hm⟩),
              .gate (Fin.last (5 * m))]
            (.gate 2) := by
        congr 1
        ext
        simp only [Fin.val_natAdd, Fin.val_two]
        omega
      rw [rippleStagesProg_succ, hsum, Program.trace_append_appendedWire,
        trace_fullAdderStageProg_sum]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Program.trace_input, Fin.append_left, Fin.append_right,
        trace_rippleStagesProg_carry a b m (Nat.le_of_succ_le hm), ← hjm, Fin.eta, rippleAdd]
    · have hlt : j.val < m := by omega
      have hcast : (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * (m + 1) + 1)) =
          (Wire.gate ⟨5 * j.val + 3, by omega⟩ : Wire (k + k) (5 * m + 1)).castAdd 5 := rfl
      rw [rippleStagesProg_succ, hcast, Program.trace_append_castAdd]
      exact trace_rippleStagesProg_sum a b m (Nat.le_of_succ_le hm) j hlt

/-- Functional correctness of `rippleAddCircuit k`: evaluating it on `Fin.append a b` computes
`BitString.rippleAdd a b`. -/
theorem eval_rippleAddCircuit {k : ℕ} (a b : BitString k) :
    (rippleAddCircuit k).eval (fullInterpretation (k := 2)) (Fin.append a b) = rippleAdd a b := by
  funext j
  exact trace_rippleStagesProg_sum a b k le_rfl j j.isLt

/-- Modular arithmetic correctness of `rippleAddCircuit k` over `ZMod (2 ^ k)`. -/
theorem equivZModPow2_eval_rippleAddCircuit {k : ℕ} (a b : ZMod (2 ^ k)) :
    BitString.equivZModPow2 k
        ((rippleAddCircuit k).eval (fullInterpretation (k := 2))
          (Fin.append ((BitString.equivZModPow2 k).symm a)
            ((BitString.equivZModPow2 k).symm b))) =
      a + b := by
  rw [eval_rippleAddCircuit, equivZModPow2_rippleAdd, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The `k` output wires of `rippleAddCircuit k` are pairwise distinct. -/
theorem injective_outputs_rippleAddCircuit (k : ℕ) :
    Function.Injective (rippleAddCircuit k).outputs := by
  intro i j hij
  simp only [rippleAddCircuit, Wire.gate.injEq, Fin.mk.injEq] at hij
  exact Fin.ext (by omega)

private theorem lines_wires_ne_sum_rippleStagesProg {k : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin k) (hj : j.val < m) (g : Fin (5 * m + 1))
      (s : Fin ((fullSignature 2 Bool).Arity ((rippleStagesProg k m hm).lines g).op)),
      ((rippleStagesProg k m hm).lines g).wires s ≠ .gate ⟨5 * j.val + 3, by omega⟩
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | m + 1, hm, j, hj, g, s => by
    revert s
    refine Fin.addCases (m := 5 * m + 1) (n := 5) (fun g₁ => ?_) (fun g₂ => ?_) g
    · rw [rippleStagesProg_succ, Program.lines_append_castAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : ((rippleStagesProg k m (Nat.le_of_succ_le hm)).lines g₁).wires s with
      | input _ =>
        rw [hw] at h
        cases h
      | gate w =>
        rw [hw] at h
        change Wire.gate (Fin.castAdd 5 w) = _ at h
        simp only [Wire.gate.injEq, Fin.ext_iff, Fin.val_castAdd] at h
        have hlt : j.val < m := by
          have := w.isLt
          omega
        refine lines_wires_ne_sum_rippleStagesProg m (Nat.le_of_succ_le hm) j hlt g₁ s ?_
        rw [hw]
        exact congrArg Wire.gate (Fin.ext h)
    · rw [rippleStagesProg_succ, Program.lines_append_natAdd]
      intro s h
      simp only [Line.mapWires] at s h
      dsimp only [Function.comp_apply] at h
      cases hw : (fullAdderStageProg.lines g₂).wires s with
      | input idx =>
        rw [hw] at h
        simp only [Program.appendedWire_input] at h
        fin_cases idx
        · cases h
        · cases h
        · change Wire.gate (Fin.castAdd 5 (Fin.last (5 * m))) = _ at h
          have hfin := Wire.gate.inj h
          fin_index
      | gate w =>
        rw [hw] at h
        simp only [Program.appendedWire_gate, Wire.gate.injEq, Fin.ext_iff, Fin.val_natAdd] at h
        have hw2 : w = 2 := Fin.ext (by omega)
        exact fullAdderStageProg_lines_ne_sum g₂ s (hw.trans (congrArg Wire.gate hw2))

/-- Every output wire of `rippleAddCircuit k` is terminal (never read as an input to any gate). -/
theorem terminal_outputs_rippleAddCircuit (k : ℕ) (g : Fin (rippleAddCircuit k).size)
    (s : Fin ((rippleAddCircuit k).topology.arity g)) (o : Fin k) :
    (rippleAddCircuit k).topology.wires g s ≠ (rippleAddCircuit k).outputs o :=
  lines_wires_ne_sum_rippleStagesProg k le_rfl o o.isLt g s

private theorem nonlinearCost_rippleStagesProg (k : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (rippleStagesProg k m hm).cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = m
  | 0, _ => by
    change (Program.empty (σ := fullSignature 2 Bool) (inputCount := k + k) |>.gate
        ⟨.con false, Fin.elim0⟩).cost
      (Boolean.nonlinearCost (fullInterpretation (k := 2))) = 0
    rw [Program.cost_gate, Program.cost_empty, nonlinearCost_full_con]
  | m + 1, hm => by
    rw [rippleStagesProg_succ, Program.cost_append,
      nonlinearCost_rippleStagesProg k m (Nat.le_of_succ_le hm), nonlinearCost_fullAdderStageProg]

/-- `rippleAddCircuit k` has exact nonlinear (non-affine) gate cost `k`: `k` binary AND gates and
`4 * k + 1` affine gates (binary XOR and constant `false`). -/
theorem nonlinearCost_rippleAddCircuit (k : ℕ) :
    (rippleAddCircuit k).program.cost (Boolean.nonlinearCost (fullInterpretation (k := 2))) = k :=
  nonlinearCost_rippleStagesProg k k le_rfl

end Cslib.Circuits.Boolean
