/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Garbling.Switch.Asymptotic
import CslibFrontier.Tactic.PolyTime

/-! # Garbled switch systems: checked instances

A five-gate switch system over `ℤ_4` that outputs `x` when the control input `c` is `0` and `0`
when `c` is `1`: a constant wire `z = 0`, the complement `c' = 1 - c`, a switch from `x` to `w`
controlled by `c`, a switch from `z` to `w'` controlled by `c'`, and a join `w = w'`. Propagation
solves it on every input with a control bit, it is well formed, and labels in `ℤ_4` with the low
bit as colour garble it correctly on concrete hash, offset and input labels. `ctrlDistinguisher`
witnesses that `realGame` leaks the secret control bit `c` with advantage `1` for every hash while
`simGame` given `mux.controls (muxσ x c)` reproduces the leak with advantage `0`. Asymptotic checks
verify `admissibleSwitch`, `controls`, a concrete `TwoStage.IsPPT` word adversary (`muxAdv`), and
nonvacuity of `ArithmeticCCR` (`not_arithmeticCCR_constEmpty`). -/

set_option linter.privateModule false

namespace CslibFrontierTests.GarblingSwitch

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.Switch

private def mux : SwitchSystem 2 1 4 (ZMod 4) where
  gates :=
    [.affine [] 0 0,
     .affine [(.inl 1, -1)] 1 2,
     .switch (.inl 0) 1 (.inl 1),
     .switch (.inr 0) 3 (.inr 2),
     .join (.inr 1) (.inr 3)]
  output _ := .inr 1

private def muxσ (x c : ZMod 4) : Fin 2 ⊕ Fin 4 → ZMod 4 :=
  ![x, c] |> Sum.elim <| ![0, if c = 0 then x else 0, 1 - c, if c = 0 then x else 0]

private theorem mux_wellFormed : mux.WellFormed := by
  simp [mux, SwitchSystem.WellFormed, SwitchSystem.WellFormedFrom, SwitchGate.WellPlaced,
    SwitchGate.define]

private theorem mux_satisfies (x : ZMod 4) {c : ZMod 4} (hc : c = 0 ∨ c = 1) :
    mux.Satisfies ![x, c] (muxσ x c) := by
  refine ⟨fun i => by fin_cases i <;> rfl, ?_⟩
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  rcases hc with rfl | rfl <;> simp [mux, muxσ, SwitchGate.Holds, SwitchGate.termSum, h10]

-- Propagation finds the output on both control values.
example : mux.solve ![3, 0] (mux.output 0) = some 3 := by decide
example : mux.solve ![3, 1] (mux.output 0) = some 0 := by decide

private def col4 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private instance : Nonempty {Δ : ZMod 4 // col4 Δ = 1} := ⟨⟨1, by decide⟩⟩

private def toyH (k : ZMod 4) (t : ℕ) : ZMod 4 := 3 * k + t

-- The garbled system decodes to `x` on control `0` and to `0` on control `1`, by computation.
example : (garbleWith mux toyH col4 3 ![1, 2]).run mux toyH col4 ![1, 0] 0 = some 1 := by
  decide
example : (garbleWith mux toyH col4 3 ![1, 2]).run mux toyH col4 ![1, 1] 0 = some 0 := by
  decide

-- The general correctness theorem applies to every hash, offset of colour `1` and input labels.
example (H : ZMod 4 → ℕ → ZMod 4) (Δ : ZMod 4) (hΔ : col4 Δ = 1) (K : Fin 2 → ZMod 4) :
    (garbleWith mux H col4 Δ K).run mux H col4 ![1, 0] 0 = some 1 := by
  have h := Garbled.run_garbleWith mux_wellFormed (mux_satisfies 1 (.inl rfl)) H col4 hΔ K 0
    (v := 1) (by decide) (.inr rfl)
  simpa [show (1 : ZMod 4) ≠ 0 by decide] using h

-- The per-instance control-bit reduction identity applies to the multiplexer: for every
-- distinguisher, the advantage against `simGame` given `mux.controls (muxσ x c)` equals the
-- arithmetic CCR advantage of a reduction that never repeats a tweak.
example (x c : ZMod 4) (hc : c = 0 ∨ c = 1) (D : SwitchView (ZMod 4) 2 → ProbComp Bool) :
    Game.advantage (realGame mux toyH col4 ![x, c] D)
        (simGame mux toyH col4 (mux.controls (muxσ x c)) D) =
      CCR.Arithmetic.advantage toyH col4 (reduction mux toyH col4 (muxσ x c) D) ∧
    CCR.Arithmetic.IsTweakUnique (reduction mux toyH col4 (muxσ x c) D) :=
  ⟨advantage_realGame_simGame_of_controls mux_wellFormed (mux_satisfies x hc) toyH col4 D,
    isTweakUnique_reduction mux toyH col4 (muxσ x c) D⟩

-- The simulator sees one control bit per gate; only the third gate is open when `c = 1`.
example (x : ZMod 4) : mux.controls (muxσ x 1) = [false, false, true, false, false] := by
  simp [SwitchSystem.controls, mux, muxσ, SwitchGate.isOpen, show (1 : ZMod 4) ≠ 0 by decide]

/-! ### Boundary witness: `realGame` leaks the control bit with advantage 1 for every hash -/

private def ctrlDistinguisher : SwitchView (ZMod 4) 2 → ProbComp Bool := fun V =>
  match V.material[2]? with
  | some (Material.colour p) => pure (decide (col4 (V.input 1) + p ≠ 0))
  | _ => pure false

private theorem garbleGates_mux_two (H : ZMod 4 → ℕ → ZMod 4) (Δ : ZMod 4)
    (K : Fin 2 → ZMod 4) :
    (garbleGates H col4 Δ 0 mux.gates (Sum.elim K 0)).1[2]? =
      some (Material.colour (col4 (K 1))) := by
  simp only [mux, garbleGates, garbleGate, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 2),
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 0),
    Sum.elim_inl]

private theorem realGame_mux_ctrlDistinguisher_zero (H : ZMod 4 → ℕ → ZMod 4) (x : ZMod 4) :
    Switch.realGame mux H col4 ![x, 0] ctrlDistinguisher = PMF.pure false := by
  simp only [Switch.realGame, Switch.garble, bind_assoc, pure_bind, ctrlDistinguisher,
    Garbled.encode, Switch.garbleWith, wireLabel, garbleGates_mux_two,
    Matrix.cons_val_one, Matrix.cons_val_zero, zero_smul, add_zero, CharTwo.add_self_eq_zero,
    ne_eq, not_true_eq_false, decide_false, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_const]

private theorem realGame_mux_ctrlDistinguisher_one (H : ZMod 4 → ℕ → ZMod 4) (x : ZMod 4) :
    Switch.realGame mux H col4 ![x, 1] ctrlDistinguisher = PMF.pure true := by
  have hcol : ∀ (Δ : {Δ : ZMod 4 // col4 Δ = 1}) (k : ZMod 4),
      col4 (k + Δ.val) + col4 k = 1 := fun Δ k => by
    rw [map_add, Δ.property, add_comm (col4 k) 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [Switch.realGame, Switch.garble, bind_assoc, pure_bind, ctrlDistinguisher,
    Garbled.encode, Switch.garbleWith, wireLabel, garbleGates_mux_two,
    Matrix.cons_val_one, Matrix.cons_val_zero, one_smul, hcol, ne_eq, one_ne_zero,
    not_false_eq_true, decide_true, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_const]

private theorem simGame_mux_ctrlDistinguisher_zero (H : ZMod 4 → ℕ → ZMod 4) (x : ZMod 4) :
    Switch.simGame mux H col4 (mux.controls (muxσ x 0)) ctrlDistinguisher = PMF.pure false := by
  have hctrl : mux.controls (muxσ x 0) = [false, false, false, true, false] := by
    simp [SwitchSystem.controls, mux, muxσ, SwitchGate.isOpen, show (1 : ZMod 4) ≠ 0 by decide]
  rw [hctrl]
  simp only [Switch.simGame, Switch.simulate, mux, simGates, simGate, bind_assoc, pure_bind,
    ctrlDistinguisher, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 2),
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 0),
    Sum.elim_inl, CharTwo.add_self_eq_zero, ne_eq, not_true_eq_false, decide_false,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]

private theorem simGame_mux_ctrlDistinguisher_one (H : ZMod 4 → ℕ → ZMod 4) (x : ZMod 4) :
    Switch.simGame mux H col4 (mux.controls (muxσ x 1)) ctrlDistinguisher = PMF.pure true := by
  have hctrl : mux.controls (muxσ x 1) = [false, false, true, false, false] := by
    simp [SwitchSystem.controls, mux, muxσ, SwitchGate.isOpen, show (1 : ZMod 4) ≠ 0 by decide]
  have hcol : ∀ k : ZMod 4, col4 k + (col4 k + 1) = 1 := fun k => by
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [hctrl]
  simp only [Switch.simGame, Switch.simulate, mux, simGates, simGate, bind_assoc, pure_bind,
    ctrlDistinguisher, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 2),
    Function.update_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 4) ≠ Sum.inr 0),
    Sum.elim_inl, hcol, ne_eq, one_ne_zero, not_false_eq_true, decide_true,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]

private theorem ctrlDistinguisher_leaks_control_bit (H : ZMod 4 → ℕ → ZMod 4) (x : ZMod 4) :
    Game.advantage (Switch.realGame mux H col4 ![x, 0] ctrlDistinguisher)
        (Switch.realGame mux H col4 ![x, 1] ctrlDistinguisher) = 1 ∧
    Game.advantage (Switch.realGame mux H col4 ![x, 0] ctrlDistinguisher)
        (Switch.simGame mux H col4 (mux.controls (muxσ x 0)) ctrlDistinguisher) = 0 ∧
    Game.advantage (Switch.realGame mux H col4 ![x, 1] ctrlDistinguisher)
        (Switch.simGame mux H col4 (mux.controls (muxσ x 1)) ctrlDistinguisher) = 0 := by
  rw [realGame_mux_ctrlDistinguisher_zero, realGame_mux_ctrlDistinguisher_one,
    simGame_mux_ctrlDistinguisher_zero, simGame_mux_ctrlDistinguisher_one,
    Game.advantage_self, Game.advantage_self, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Compiled `@[csimp]` wire-vector backend regression and axiom checks -/

private def rev2 : SwitchSystem 1 1 2 (ZMod 4) where
  gates := [.affine [(.inr 0, 1)] 1 1, .affine [(.inl 0, 1)] 1 0]
  output _ := .inr 1

-- Kernel-checked regression tests exercising all six `@[csimp]` implementations directly on
-- forward-ordered and reverse-ordered multi-sweep circuits.
example :
    SwitchSystem.solveImpl mux ![3, 0] (mux.output 0) = some 3 ∧
      SwitchSystem.solveImpl mux ![3, 1] (mux.output 0) = some 0 ∧
      SwitchSystem.sweepImpl rev2 (SwitchSystem.initState ![2]) (rev2.output 0) = none ∧
      SwitchSystem.solveImpl rev2 ![2] (rev2.output 0) = some 0 ∧
      SwitchSystem.sweepGatesImpl mux.gates (SwitchSystem.initState ![3, 0]) (.inr 1) = some 3 := by
  rw [← SwitchSystem.solve_eq_solveImpl, ← SwitchSystem.sweep_eq_sweepImpl,
    ← SwitchSystem.sweepGates_eq_sweepGatesImpl]
  decide

example :
    let G := garbleWith mux toyH col4 3 ![1, 2]
    let x0 : Fin 2 → ZMod 4 := ![1, 0]
    Garbled.runImpl G mux toyH col4 x0 0 = some 1 ∧
      Garbled.runImpl G mux toyH col4 ![1, 1] 0 = some 0 ∧
      evaluateVecImpl mux toyH col4 G.material (G.encode x0) (mux.output 0) =
        some (wireLabel (R := ZMod 4) 3 (zeroLabels mux toyH col4 3 ![1, 2] (mux.output 0)) 1) ∧
      evalGatesImpl toyH col4 0 mux.gates G.material
          (Sum.elim (fun i => some (G.encode x0 i)) fun _ => none) (.inr 0) =
        some (zeroLabels mux toyH col4 3 ![1, 2] (.inr 0)) := by
  intro G x0
  rw [← Garbled.run_eq_runImpl, ← evaluate_eq_evaluateVecImpl, ← evalGates_eq_evalGatesImpl]
  decide

-- Closure-sharing wrappers unfold by `rfl` only to `wireVecGet` over the unexposed `@[noinline]`
-- `Vector` backends.
example (st : Fin 2 ⊕ Fin 4 → Option (ZMod 4)) (x : Fin 2 → ZMod 4)
    (G : Garbled (ZMod 4) 2 1) (X : Fin 2 → ZMod 4) :
    SwitchSystem.sweepGatesImpl mux.gates st =
        (fun w => SwitchSystem.wireVecGet (SwitchSystem.sweepGatesVec mux.gates st) w) ∧
      SwitchSystem.sweepImpl mux st =
        (fun w => SwitchSystem.wireVecGet (SwitchSystem.sweepGatesVec mux.gates st) w) ∧
      SwitchSystem.solveImpl mux x =
        (fun w => SwitchSystem.wireVecGet (SwitchSystem.solveVec mux x) w) ∧
      evalGatesImpl toyH col4 0 mux.gates G.material st =
        (fun w => SwitchSystem.wireVecGet (evalGatesVec toyH col4 0 mux.gates G.material st) w) ∧
      evaluateVecImpl mux toyH col4 G.material X =
        (fun w => SwitchSystem.wireVecGet (evaluateVec mux toyH col4 G.material X) w) ∧
      Garbled.runImpl G mux toyH col4 x =
        (fun o =>
          (SwitchSystem.wireVecGet (evaluateVec mux toyH col4 G.material (G.encode x))
              (mux.output o)).map fun Y => col4 Y + G.decoding o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
info: 'Cslib.Crypto.Garbling.SwitchSystem.sweepGates_eq_sweepGatesImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SwitchSystem.sweepGates_eq_sweepGatesImpl

/--
info: 'Cslib.Crypto.Garbling.SwitchSystem.sweep_eq_sweepImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SwitchSystem.sweep_eq_sweepImpl

/--
info: 'Cslib.Crypto.Garbling.SwitchSystem.solve_eq_solveImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SwitchSystem.solve_eq_solveImpl

/--
info: 'Cslib.Crypto.Garbling.Switch.evalGates_eq_evalGatesImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Switch.evalGates_eq_evalGatesImpl

/--
info: 'Cslib.Crypto.Garbling.Switch.evaluate_eq_evaluateVecImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Switch.evaluate_eq_evaluateVecImpl

/--
info: 'Cslib.Crypto.Garbling.Switch.Garbled.run_eq_runImpl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Switch.Garbled.run_eq_runImpl

/-! ### Asymptotic PPT reductions, simulation security, and `ArithmeticCCR` nonvacuity -/

section AsymptoticTests

open Cslib.Probability Turing.MultiTapeTM

private def constEmptyHash : List Bool → List Bool → List Bool := fun _ _ => []

private def muxChallenge (x c : ℕ) : SwitchChallenge where
  numInputs := 2
  numOutputs := 1
  numInternal := 4
  gates :=
    [WordSwitchGate.affine [] 0 0,
     WordSwitchGate.affine [(.inl 1, 3)] 1 2,
     WordSwitchGate.switch (.inl 0) 1 (.inl 1),
     WordSwitchGate.switch (.inr 0) 3 (.inr 2),
     WordSwitchGate.join (.inr 1) (.inr 3)]
  outputs := [.inr 1]
  input := [x, c]
  internal := [0, if c = 0 then x else 0, (1 + 3 * c) % 4, if c = 0 then x else 0]

example : admissibleSwitch 1 (muxChallenge 3 0) = true := by decide
example : admissibleSwitch 1 (muxChallenge 3 1) = true := by decide
example : (muxChallenge 3 0).controls 1 = [false, false, false, true, false] := by decide
example : (muxChallenge 3 1).controls 1 = [false, false, true, false, false] := by decide

private def muxAdv : ℕ → SwitchAdversary Unit := fun _ =>
  ⟨fun () => pure (muxChallenge 3 0, ()),
   fun () view => pure (((view.getD ⟨[], []⟩).input.getD 1 []).getD 0 false)⟩

private theorem muxAdv_isPPT :
    TwoStage.IsPPT encUnit encSwitchChallenge (encSilentOption encWordSwitchView)
      encBool encUnit muxAdv where
  choose := (ComputableInPolyTime.const (encIn := encProd encUnary encUnit)
    (encOut := encProd encSwitchChallenge encUnit) (muxChallenge 3 0, ())).isPPTOn
  guess := by
    let encIn := encProd encUnary (encProd encUnit (encSilentOption encWordSwitchView))
    have hview : ComputableInPolyTime
        (fun p : ℕ × Unit × Option WordSwitchView => p.2.2.getD ⟨[], []⟩)
        encIn encWordSwitchView := by
      fun_prop
    have hinp : ComputableInPolyTime
        (fun p : ℕ × Unit × Option WordSwitchView => (p.2.2.getD ⟨[], []⟩).input)
        encIn (encList encBits) := by
      fun_prop
    have hl : ComputableInPolyTime
        (fun p : ℕ × Unit × Option WordSwitchView =>
          (p.2.2.getD ⟨[], []⟩).input.getD 1 [])
        encIn encBits :=
      ComputableInPolyTime.listGetDWithInput hinp (ComputableInPolyTime.const 1) []
    exact (ComputableInPolyTime.bitsGetDWithInput hl
      (ComputableInPolyTime.const 0) false).isPPTOn

/-! ### Nonvacuity of `ArithmeticCCR` -/

private theorem lowBits_zero (b : ℕ) :
    BitString.lowBits (b + 1) 0 = List.replicate (b + 1) false := by
  rw [BitString.lowBits_eq_ofFn]
  have h : (fun j : Fin (b + 1) => (0 : ℕ).testBit j.val) = fun _ => false := by
    funext j; simp
  rw [h]
  induction b + 1 with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.replicate_succ, ih]

private theorem switchLabelBits_zero (b d : ℕ) :
    switchLabelBits b d (0 : Fin (d + 1) → ZMod (2 ^ (b + 1))) =
      List.replicate ((d + 1) * (b + 1)) false := by
  simp [switchLabelBits, lowBits_zero]
  ring

private theorem switchLabelOfWord_nil (b d : ℕ) :
    switchLabelOfWord b d [] = (0 : Fin (d + 1) → ZMod (2 ^ (b + 1))) := by
  funext i
  have hof : BitString.ofList (b + 1) (BitString.listRow (b + 1) i.val []) = fun _ => false := by
    funext j
    simp [BitString.ofList, BitString.listRow, j.isLt]
  simp [switchLabelOfWord, hof, BitString.equivZModPow2_eq_sum]

private theorem encodeQuery_zeroArith (b d : ℕ) :
    (codec b d).encodeQuery
        (⟨0, 0, 0⟩ : CCR.Arithmetic.Query (Fin (d + 1) → ZMod (2 ^ (b + 1)))
          (ZMod (2 ^ (b + 1)))) =
      ((), List.replicate ((d + 1) * (b + 1) + (b + 1)) false ++ encNat 0) := by
  simp only [codec_encodeQuery, switchLabelBits_zero, ZMod.val_zero, lowBits_zero,
    Prod.mk.injEq, true_and]
  rw [← List.replicate_add]

private def firstBitZeroArith (ringBits labelDims : ℕ → ℕ) : OracleDistinguisher := fun k _ => do
  let w := (labelDims k + 1) * (ringBits k + 1) + (ringBits k + 1)
  let req := List.replicate w false ++ encNat 0
  let reply ← List.take 1 <$> ProbOracleComp.query ((), req)
  return !(reply.headD true)

private theorem firstBitZeroArith_isOraclePPT {ringBits labelDims : ℕ → ℕ}
    (hring : ComputableInPolyTime ringBits encUnary encUnary)
    (hdim : ComputableInPolyTime labelDims encUnary encUnary) :
    IsOraclePPT encBool (firstBitZeroArith ringBits labelDims) := by
  let encIn := encProd encUnary encBits
  have hk : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary := by fun_prop
  have hrb := hring.comp hk
  have hld := hdim.comp hk
  have hw1 : ComputableInPolyTime
      (fun p : ℕ × List Bool => (labelDims p.1 + 1) * (ringBits p.1 + 1) + (ringBits p.1 + 1))
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' hld (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' hrb (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.unary_add' hrb (ComputableInPolyTime.const 1))
  have hq : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        List.replicate ((labelDims p.1 + 1) * (ringBits p.1 + 1) + (ringBits p.1 + 1)) false ++
          encNat 0)
      encIn encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsReplicate false).comp hw1)
      (ComputableInPolyTime.const (encNat 0))
  have hlim : ComputableInPolyTime (fun _ : ℕ × List Bool => 1) encIn encUnary :=
    ComputableInPolyTime.const 1
  have hout : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => !(p.2.headD true))
      (encProd encIn encBits) encBool := by
    polytime
  unfold firstBitZeroArith
  exact ((IsOraclePPTOn.query_take () hq hlim).bind_with hout.isOraclePPTOn).isOraclePPT

private theorem firstBitZeroArith_isTweakUnique (ringBits labelDims : ℕ → ℕ) (k : ℕ) :
    CCR.Arithmetic.IsTweakUnique
      ((codec (ringBits k) (labelDims k)).adapt (firstBitZeroArith ringBits labelDims k [])) := by
  intro t
  refine (codec (ringBits k) (labelDims k)).isCostBounded_adapt
    (wordCost := fun _ => 1) (fun _ => by split <;> simp) ?_
  unfold firstBitZeroArith
  exact (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isCostBounded_query _ _)).bind fun _ => .pure _ 0).mono le_rfl

private theorem eval_realGame_firstBitZeroArith (ringBits labelDims : ℕ → ℕ) (k : ℕ) :
    CCR.Arithmetic.realGame (hashAt (ringBits k) (labelDims k) constEmptyHash)
        (colOf (ringBits k) (labelDims k))
        ((codec (ringBits k) (labelDims k)).adapt
          (firstBitZeroArith ringBits labelDims k [])) =
      PMF.pure true := by
  have hconst (Δ : {Δ : Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)) //
      colOf (ringBits k) (labelDims k) Δ = 1}) :
      CCR.Arithmetic.oracle (hashAt (ringBits k) (labelDims k) constEmptyHash) Δ.val
        ({ label := 0, tweak := 0, shift := 0 } :
          CCR.Arithmetic.Query (Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))
            (ZMod (2 ^ (ringBits k + 1)))) = 0 := by
    simp [CCR.Arithmetic.oracle, hashAt, constEmptyHash, switchLabelOfWord_nil]
  have hpos : 0 < (labelDims k + 1) * (ringBits k + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hreply :
      List.take 1 (switchLabelBits (ringBits k) (labelDims k)
        (0 : Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1)))) = [false] := by
    rw [switchLabelBits_zero]
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
    rw [hm]
    rfl
  unfold firstBitZeroArith
  simp only [CCR.Arithmetic.realGame, PRF.realExperiment, OracleCodec.run_adapt,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure]
  simp_rw [← encodeQuery_zeroArith (ringBits k) (labelDims k), functionOracle_codec_encodeQuery]
  simp only [map_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  simp_rw [hconst, hreply]
  simp only [List.headD_cons, Bool.not_false, PMF.bind_const]

private theorem eval_idealGame_firstBitZeroArith (ringBits labelDims : ℕ → ℕ) (k : ℕ) :
    CCR.Arithmetic.idealGame
        ((codec (ringBits k) (labelDims k)).adapt
          (firstBitZeroArith ringBits labelDims k [])) =
      PMF.uniformOfFintype Bool := by
  have hpos : 0 < (labelDims k + 1) * (ringBits k + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hhead (lbl : Fin (labelDims k + 1) → ZMod (2 ^ (ringBits k + 1))) :
      (!((List.take 1 (switchLabelBits (ringBits k) (labelDims k) lbl)).headD true)) =
        (!decide (colOf (ringBits k) (labelDims k) lbl = 1)) := by
    have hlen : (switchLabelBits (ringBits k) (labelDims k) lbl).length =
        (labelDims k + 1) * (ringBits k + 1) :=
      length_switchLabelBits (ringBits k) (labelDims k) lbl
    have htake :
        (List.take 1 (switchLabelBits (ringBits k) (labelDims k) lbl)).headD true =
          (switchLabelBits (ringBits k) (labelDims k) lbl).getD 0 false := by
      rcases List.length_pos_iff_exists_cons.mp
          (by omega : 0 < (switchLabelBits (ringBits k) (labelDims k) lbl).length)
        with ⟨hd, tl, hcons⟩
      simp [hcons]
    rw [htake, colOf_eq_one_iff]
  unfold firstBitZeroArith
  simp only [CCR.Arithmetic.idealGame, OracleCodec.run_adapt, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure]
  simp_rw [← encodeQuery_zeroArith (ringBits k) (labelDims k), functionOracle_codec_encodeQuery]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_comp, PMF.bind_map, Function.comp_def, hhead]
  let b := ringBits k
  let d := labelDims k
  let delta : Fin (d + 1) → ZMod (2 ^ (b + 1)) := fun i => if i = 0 then 1 else 0
  have hcol_delta : colOf b d delta = 1 := by
    simp [delta, colOf, AddMonoidHom.comp_apply, ZMod.castHom_apply]
  let e : Equiv.Perm (Fin (d + 1) → ZMod (2 ^ (b + 1))) := Equiv.addRight delta
  have hflip (lbl : Fin (d + 1) → ZMod (2 ^ (b + 1))) :
      (!decide (colOf b d (e lbl) = 1)) = decide (colOf b d lbl = 1) := by
    change (!decide (colOf b d (lbl + delta) = 1)) = decide (colOf b d lbl = 1)
    rw [map_add, hcol_delta]
    have hcases : colOf b d lbl = 0 ∨ colOf b d lbl = 1 := by
      have hlt : (colOf b d lbl).val < 2 := ZMod.val_lt _
      rcases Nat.mod_two_eq_zero_or_one (colOf b d lbl).val with h | h
      · left; exact ZMod.val_injective 2 (by rw [ZMod.val_zero]; omega)
      · right; exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
    rcases hcases with hc | hc <;> simp [hc]
  let p := (PMF.uniformOfFintype (Fin (d + 1) → ZMod (2 ^ (b + 1)))).map
    fun lbl => !decide (colOf b d lbl = 1)
  change p = PMF.uniformOfFintype Bool
  have hsymm : p true = p false := by
    dsimp only [p]
    conv_lhs =>
      rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    simp only [Function.comp_def, hflip, PMF.map_apply]
    refine tsum_congr fun lbl => ?_
    cases decide (colOf b d lbl = 1) <;> simp
  have hsum := PMF.tsum_coe p
  rw [tsum_bool] at hsum
  have hpfalse : p false = 2⁻¹ := by
    have h2 : p false * 2 = 1 := by
      rw [mul_two]
      conv_lhs => rhs; rw [← hsymm]
      exact hsum
    exact ENNReal.eq_inv_of_mul_eq_one_left h2
  ext x
  cases x <;> simp [PMF.uniformOfFintype_apply, hsymm, hpfalse]

private theorem not_arithmeticCCR_constEmpty (ringBits labelDims : ℕ → ℕ) :
    ¬ ArithmeticCCR ringBits labelDims constEmptyHash := by
  intro h
  have hneg := h.secure _
    ⟨firstBitZeroArith_isOraclePPT h.ringBits_polyTime h.labelDims_polyTime,
      fun k => firstBitZeroArith_isTweakUnique ringBits labelDims k⟩
  simp only [eval_realGame_firstBitZeroArith, eval_idealGame_firstBitZeroArith] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

end AsymptoticTests

end CslibFrontierTests.GarblingSwitch
