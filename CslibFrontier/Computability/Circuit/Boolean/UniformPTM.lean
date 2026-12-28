/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Foundations.Data.BitString.List
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.UniformPTM.WindowStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality
import CslibFrontier.Foundations.Data.BitString.Append
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Uniform `O(T log² T)` multi-output PTM-to-circuit compiler

Compiles any `MultiTapePTM k Bool State` for `T` steps into a De Morgan circuit
`ptmCircuit machine T effLen : Circuit signature (T + effLen) (2 * T + 1)` with gate count
`O(T log² T)` independent of input tape length `effLen`, evaluating to the framed output
`BitString.ofList (2 * T + 1) (delimit (MultiTapePTM.runClosedCoins machine ...))`, with
uniform `ComputableInPolyTime` code generation from `(1^T, 1^effLen)`.

## Main definitions

* `Cslib.Circuits.Boolean.ptmCircuit`: uniform `O(T log² T)` multi-output `MultiTapePTM` compiler.

## Main results

* `Cslib.Circuits.Boolean.exists_size_ptmCircuit_le`: `effLen`-independent `O(T log² T)` gate
  bound for `ptmCircuit`.
* `Cslib.Circuits.Boolean.eval_ptmCircuit`: exact evaluation of `ptmCircuit` to the framed
  `runClosedCoins` output.
* `Cslib.Circuits.Boolean.computableInPolyTime_code_ptmCircuit`: uniform polynomial-time code
  generation for `ptmCircuit`.

## References

* [N. Pippenger, M. J. Fischer, *Relations Among Complexity Measures*, JACM
  26(2):361-381][PippengerFischer1979].
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Encoding
open Turing Turing.MultiTapeTM

/-! ### Active-step PTM model and frame locality -/

private def stateBits (State : Type) [Fintype State] : ℕ :=
  Nat.clog 2 (Fintype.card State + 1) + 1

private theorem card_succ_lt_two_pow_stateBits (State : Type) [Fintype State] :
    Fintype.card State + 1 < 2 ^ stateBits State := by
  have h1 := Nat.le_pow_clog (by omega : 1 < 2) (Fintype.card State + 1)
  have h2 := Nat.one_le_pow (Nat.clog 2 (Fintype.card State + 1)) 2 (by omega)
  simp only [stateBits, pow_succ']
  omega

private noncomputable def encodeState {State : Type} [Fintype State]
    (s : Option State) : BitString (stateBits State) :=
  (BitString.equivFin (stateBits State)).symm <|
    match s with
    | none => ⟨0, Nat.two_pow_pos _⟩
    | some q => ⟨(Fintype.equivFin State q).val + 1, by
        have := (Fintype.equivFin State q).isLt
        have := card_succ_lt_two_pow_stateBits State
        omega⟩

private noncomputable def decodeState {State : Type} [Fintype State]
    (b : BitString (stateBits State)) : Option State :=
  match (BitString.equivFin (stateBits State) b).val with
  | 0 => none
  | m + 1 =>
    if h : m < Fintype.card State then some ((Fintype.equivFin State).symm ⟨m, h⟩) else none

private theorem decodeState_encodeState {State : Type} [Fintype State] (s : Option State) :
    decodeState (encodeState s) = s := by
  cases s with
  | none => simp [encodeState, decodeState]
  | some q =>
    simp [encodeState, decodeState, (Fintype.equivFin State q).isLt]

private def cellBits (o : Option Bool) : BitString 2 :=
  match o with
  | none => fun _ => false
  | some b => fun i => if i.val = 0 then true else b

private def rightBoundaryCell : BitString 2 := fun i => i.val == 1

private def decodeCell (c : BitString 2) : Option Bool :=
  if c 0 then some (c 1) else none

private def clampInputCell (c : BitString 2) (m : SignType) : ℤ :=
  if c 0 then m.cast
  else if c 1 then (if m = .pos then 0 else m.cast)
  else (if m = .neg then 0 else m.cast)

private structure ActiveCfg (k : ℕ) (State : Type) where
  st : Option State
  tapes : Fin (k + 2) → ℤ → BitString 2
  heads : Fin (k + 2) → ℤ

private def stepActive {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    (cfg : ActiveCfg k State) (active coin : Bool) : ActiveCfg k State :=
  if !active then cfg
  else match cfg.st with
  | none => cfg
  | some q =>
    let c0 := cfg.tapes 0 (cfg.heads 0)
    let inSym := decodeCell c0
    let wSyms : Fin k → Option Bool :=
      fun j => decodeCell (cfg.tapes ⟨j.val + 1, by omega⟩ (cfg.heads ⟨j.val + 1, by omega⟩))
    let act := MultiTapeMachine.Action.emptyOracleEquiv
      (machine.tr q inSym wSyms Empty.elim coin)
    let tapes' : Fin (k + 2) → ℤ → BitString 2 := fun t p =>
      if h0 : t.val = 0 then cfg.tapes t p
      else if hk : t.val < k + 1 then
        if p = cfg.heads t then
          match (act.workTapes ⟨t.val - 1, by omega⟩).1 with
          | none => cfg.tapes t p
          | some opt => cellBits opt
        else cfg.tapes t p
      else
        if p = cfg.heads t then
          match act.output with
          | none => cfg.tapes t p
          | some b => cellBits (some b)
        else cfg.tapes t p
    let heads' : Fin (k + 2) → ℤ := fun t =>
      if h0 : t.val = 0 then cfg.heads t + clampInputCell c0 act.inputTape
      else if hk : t.val < k + 1 then cfg.heads t + (act.workTapes ⟨t.val - 1, by omega⟩).2.cast
      else cfg.heads t + (if act.output.isSome then 1 else 0)
    ⟨act.state, tapes', heads'⟩

private def runActive {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    (cfg : ActiveCfg k State) (steps : List (Bool × Bool)) : ActiveCfg k State :=
  steps.foldl (fun c p => stepActive machine c p.1 p.2) cfg

private def initActiveTapes (k : ℕ) (xs : List Bool) : Fin (k + 2) → ℤ → BitString 2 :=
  fun t p =>
    if t.val = 0 then
      if p ≤ 0 then cellBits none
      else if h : p.toNat - 1 < xs.length then cellBits (some xs[p.toNat - 1])
      else if p = xs.length + 1 then rightBoundaryCell
      else cellBits none
    else cellBits none

private def initActiveHeads (k : ℕ) : Fin (k + 2) → ℤ := fun t => if t.val = 0 then 1 else 0

private def ActiveMatches {k : ℕ} {State : Type} {xs : List Bool}
    (a : ActiveCfg k State) (c : MultiTapeMachine.Config k Bool State Empty xs) : Prop :=
  a.st = c.tapes.state ∧ a.tapes 0 = initActiveTapes k xs 0 ∧ a.heads 0 = c.tapes.inputPos.val ∧
  (∀ j : Fin k, ∀ p : ℤ, a.tapes ⟨j.val + 1, by omega⟩ p = cellBits (c.tapes.workTapes j p)) ∧
  (∀ j : Fin k, a.heads ⟨j.val + 1, by omega⟩ = c.tapes.workTapePos j) ∧
  a.heads ⟨k + 1, by omega⟩ = c.tapes.output.length ∧
  (∀ p : ℤ, a.tapes ⟨k + 1, by omega⟩ p =
    if h : 0 ≤ p ∧ p.toNat < c.tapes.output.length then cellBits (some c.tapes.output[p.toNat])
    else cellBits none)

private theorem decodeCell_initActiveTapes {k : ℕ} {xs : List Bool} (pos : Fin (xs.length + 2)) :
    decodeCell (initActiveTapes k xs 0 pos.val) = inputAt xs pos.val := by
  simp only [initActiveTapes, Fin.val_zero, ↓reduceIte, inputAt]
  by_cases h0 : pos.val = 0
  · simp [h0, decodeCell, cellBits]
  · rw [ite_eq_right (by omega : ¬ (pos.val : ℤ) ≤ 0), ite_eq_right h0]
    by_cases hlt : pos.val - 1 < xs.length
    · rw [dite_eq_left (by omega : (pos.val : ℤ).toNat - 1 < xs.length),
        List.getElem?_eq_getElem hlt]
      rfl
    · have hr : (pos.val : ℤ) = (xs.length : ℤ) + 1 := by have := pos.isLt; omega
      rw [dite_eq_right (by omega), ite_eq_left hr, List.getElem?_eq_none (by omega)]
      rfl

private theorem clampInputCell_eq_moveInputPos {k : ℕ} {xs : List Bool}
    (pos : Fin (xs.length + 2)) (m : SignType) :
    (pos.val : ℤ) + clampInputCell (initActiveTapes k xs 0 pos.val) m =
      (moveInputPos pos m).val := by
  have hv := val_moveInputPos_eq pos m
  by_cases h0 : pos.val = 0
  · rcases m with _ | _ | _ <;>
      simp [initActiveTapes, h0, clampInputCell, cellBits, SignType.cast] at hv ⊢
  · by_cases hr : pos.val = xs.length + 1
    · have hc : initActiveTapes k xs 0 pos.val = rightBoundaryCell := by
        simp only [initActiveTapes, Fin.val_zero, ↓reduceIte, hr]
        rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
      rcases m with _ | _ | _ <;>
        simp [hc, clampInputCell, rightBoundaryCell, SignType.cast] at hv ⊢ <;> omega
    · have hlt : pos.val - 1 < xs.length := by have := pos.isLt; omega
      rcases m with _ | _ | _ <;>
        simp [initActiveTapes, h0, hlt, clampInputCell, cellBits, SignType.cast] at hv ⊢ <;> omega

private theorem stepActive_matches {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    {xs : List Bool} {a : ActiveCfg k State} {c : MultiTapeMachine.Config k Bool State Empty xs}
    (hm : ActiveMatches a c) (bit : Bool) :
    ActiveMatches (stepActive machine a true bit) ((machine.withCoin bit).step c) := by
  obtain ⟨hst, ht0, hh0, hwt, hwp, hho, hto⟩ := hm
  cases hs : c.tapes.state with
  | none =>
    have heq : ((machine.withCoin bit).step c).tapes = c.tapes := by
      simp [MultiTapeMachine.step, hs]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [stepActive, hst, hs, heq, ht0, hh0, hwt, hwp, hho, hto]
  | some q =>
    have hstep := MultiTapePTM.step_withCoin_of_state machine hs bit
    have hin : decodeCell (a.tapes 0 (a.heads 0)) = c.tapes.inputSymbol := by
      rw [ht0, hh0, decodeCell_initActiveTapes, Cfg.inputSymbol_eq_inputAt]
    have hws : (fun j : Fin k => decodeCell (a.tapes ⟨j.val + 1, by omega⟩
        (a.heads ⟨j.val + 1, by omega⟩))) = c.tapes.workTapeSymbols := funext fun j => by
      simp only [Cfg.workTapeSymbols, hwt j, hwp j]
      cases c.tapes.workTapes j (c.tapes.workTapePos j) <;> rfl
    simp only [ActiveMatches, stepActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hst, hs,
      hstep, hin, hws, Action.apply, Fin.val_zero, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.lt_irrefl, Nat.add_sub_cancel, hho]
    refine ⟨trivial, funext fun _ => by simp [ht0], ?_, fun j p => ?_, fun j => ?_, ?_, fun p => ?_⟩
    · rw [ht0, hh0]
      exact clampInputCell_eq_moveInputPos (k := k) c.tapes.inputPos _
    · simp only [show j.val + 1 < k + 1 by omega, ↓reduceDIte, hwp j]
      by_cases hp : p = c.tapes.workTapePos j <;>
        cases ((MultiTapeMachine.Action.emptyOracleEquiv _).workTapes j).1 <;> simp [hp, hwt j]
    · simp [show j.val + 1 < k + 1 by omega, hwp j]
    · cases (MultiTapeMachine.Action.emptyOracleEquiv _).output <;> simp
    · have houtStep : ∀ o : Option Bool,
          (if p = c.tapes.output.length then
            match o with | none => a.tapes ⟨k + 1, by omega⟩ p | some b => cellBits (some b)
          else a.tapes ⟨k + 1, by omega⟩ p) =
          if h : 0 ≤ p ∧ p.toNat < (c.tapes.output ++ o.toList).length then
            cellBits (some (c.tapes.output ++ o.toList)[p.toNat]) else cellBits none := by
        rintro (_ | b)
        · simp [hto p]
        · by_cases hp : p = c.tapes.output.length
          · subst hp; simp
          · simp only [hp, ↓reduceIte, hto p, Option.toList_some]
            by_cases h1 : 0 ≤ p ∧ p.toNat < c.tapes.output.length
            · have h2 : 0 ≤ p ∧ p.toNat < (c.tapes.output ++ [b]).length :=
                ⟨h1.1, by simp [Nat.lt_succ_of_lt h1.2]⟩
              simp only [h1, h2, List.getElem_append_left h1.2]
            · have h2 : ¬ (0 ≤ p ∧ p.toNat < (c.tapes.output ++ [b]).length) := by
                simp only [List.length_append, List.length_singleton]; omega
              simp only [h1, h2, ↓reduceDIte]
      exact houtStep _

private theorem runActive_matches {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    {xs : List Bool} (coins : List Bool) (pad : ℕ) :
    ActiveMatches
      (runActive machine ⟨some machine.initial, initActiveTapes k xs, initActiveHeads k⟩
        (coins.map (fun b => (true, b)) ++ List.replicate pad (false, false)))
      (MultiTapePTM.runClosedConfigFromCoins machine coins (machine.initialConfig xs)) := by
  have hmain : ∀ cs a (c : MultiTapeMachine.Config k Bool State Empty xs), ActiveMatches a c →
      ActiveMatches (runActive machine a (cs.map fun b => (true, b)))
        (MultiTapePTM.runClosedConfigFromCoins machine cs c) := fun cs =>
    List.recOn cs (fun _ _ h => h) fun b _ ih _ _ h => ih _ _ (stepActive_matches machine h b)
  have hpad : ∀ n a, runActive machine a (List.replicate n (false, false)) = a := fun n =>
    Nat.recOn n (fun _ => rfl) fun _ ih a => ih a
  rw [runActive, List.foldl_append, show List.foldl _ _ (List.replicate pad (false, false)) = _
    from hpad pad _]
  exact hmain coins _ _ ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, rfl,
    fun p => by simp [initActiveTapes, MultiTapeMachine.initialConfig, Cfg.init]⟩

private theorem stepActive_move_le {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    (cfg : ActiveCfg k State) (active coin : Bool) (t : Fin (k + 2)) :
    |(stepActive machine cfg active coin).heads t - cfg.heads t| ≤ 1 := by
  cases active
  · simp [stepActive]
  · cases hst : cfg.st with
    | none => simp [stepActive, hst]
    | some q =>
      simp only [stepActive, hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h0 hk
      · rcases (MultiTapeMachine.Action.emptyOracleEquiv _).inputTape with _ | _ | _ <;>
          simp [clampInputCell, SignType.cast] <;> split_ifs <;> simp
      · rcases ((MultiTapeMachine.Action.emptyOracleEquiv _).workTapes ⟨t.val - 1, by omega⟩).2
          with _ | _ | _ <;> simp [SignType.cast]
      · simp
      · simp

private theorem stepActive_frame {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    {c₁ c₂ : ActiveCfg k State} (hst : c₁.st = c₂.st)
    (hcur : ∀ t, c₁.tapes t (c₁.heads t) = c₂.tapes t (c₂.heads t)) (active coin : Bool) :
    (stepActive machine c₁ active coin).st = (stepActive machine c₂ active coin).st ∧
    (∀ t, (stepActive machine c₁ active coin).heads t - c₁.heads t =
      (stepActive machine c₂ active coin).heads t - c₂.heads t) ∧
    (∀ t, (stepActive machine c₁ active coin).tapes t (c₁.heads t) =
      (stepActive machine c₂ active coin).tapes t (c₂.heads t)) ∧
    (∀ t p, p ≠ c₁.heads t → (stepActive machine c₁ active coin).tapes t p = c₁.tapes t p) := by
  unfold stepActive
  by_cases ha : active
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hst]
    cases hc2 : c₂.st with
    | none => exact ⟨by rw [hst, hc2], fun _ => by simp, hcur, fun _ _ _ => rfl⟩
    | some q =>
      have hws : (fun j : Fin k =>
          decodeCell (c₁.tapes ⟨j.val + 1, by omega⟩ (c₁.heads ⟨j.val + 1, by omega⟩))) =
          (fun j : Fin k =>
          decodeCell (c₂.tapes ⟨j.val + 1, by omega⟩ (c₂.heads ⟨j.val + 1, by omega⟩))) :=
        funext fun j => congrArg decodeCell (hcur ⟨j.val + 1, by omega⟩)
      refine ⟨by simp [hcur 0, hws], fun t => by simp only [hcur 0, hws]; split_ifs <;> omega,
        fun t => by simp only [hcur 0, hws, ↓reduceIte]; split_ifs <;> simp [hcur t],
        fun t p hp => by simp only [hp, ↓reduceIte]; split_ifs <;> rfl⟩
  · simp [ha, hst, hcur]

private theorem runActive_frame {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State) :
    ∀ (steps : List (Bool × Bool)) (c₁ c₂ : ActiveCfg k State),
      c₁.st = c₂.st →
      (∀ t (δ : ℤ), |δ| < steps.length →
        c₁.tapes t (c₁.heads t + δ) = c₂.tapes t (c₂.heads t + δ)) →
      (runActive machine c₁ steps).st = (runActive machine c₂ steps).st ∧
      (∀ t, (runActive machine c₁ steps).heads t - c₁.heads t =
        (runActive machine c₂ steps).heads t - c₂.heads t) ∧
      (∀ t, |(runActive machine c₁ steps).heads t - c₁.heads t| ≤ steps.length) ∧
      (∀ t (δ : ℤ), |δ| < steps.length →
        (runActive machine c₁ steps).tapes t (c₁.heads t + δ) =
          (runActive machine c₂ steps).tapes t (c₂.heads t + δ)) ∧
      (∀ t (δ : ℤ), (steps.length : ℤ) ≤ |δ| →
        (runActive machine c₁ steps).tapes t (c₁.heads t + δ) = c₁.tapes t (c₁.heads t + δ))
  | [], _, _, hst, _ =>
    ⟨hst, fun _ => by simp [runActive], fun _ => by simp [runActive],
      fun _ δ h => False.elim ((abs_nonneg δ).not_gt (by simpa using h)), fun _ _ _ => rfl⟩
  | (a, b) :: rest, c₁, c₂, hst, hag => by
    have hcur : ∀ t, c₁.tapes t (c₁.heads t) = c₂.tapes t (c₂.heads t) := fun t => by
      simpa using hag t 0 (by simp)
    obtain ⟨hst1, hdh1, htc1, hne1⟩ := stepActive_frame machine hst hcur a b
    have hne2 := (stepActive_frame machine hst.symm (fun t => (hcur t).symm) a b).2.2.2
    have hmv := stepActive_move_le machine c₁ a b
    set c₁' := stepActive machine c₁ a b
    set c₂' := stepActive machine c₂ a b
    have hstepEq : ∀ t (δ : ℤ), |δ| < ((a, b) :: rest).length →
        c₁'.tapes t (c₁.heads t + δ) = c₂'.tapes t (c₂.heads t + δ) := fun t δ hδ => by
      by_cases hz : δ = 0
      · simpa [hz] using htc1 t
      · rw [hne1 t _ (by omega), hne2 t _ (by omega)]
        exact hag t δ hδ
    have hag1 : ∀ t (δ : ℤ), |δ| < rest.length →
        c₁'.tapes t (c₁'.heads t + δ) = c₂'.tapes t (c₂'.heads t + δ) := fun t δ hδ => by
      set d := c₁'.heads t - c₁.heads t
      rw [show c₁'.heads t + δ = c₁.heads t + (d + δ) by omega,
        show c₂'.heads t + δ = c₂.heads t + (d + δ) by linarith [hdh1 t]]
      exact hstepEq t (d + δ) (by
        obtain ⟨_, _⟩ := abs_le.mp (hmv t)
        obtain ⟨_, _⟩ := abs_lt.mp hδ
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, abs_lt]
        omega)
    obtain ⟨hstR, hdhR, hbdR, hagR, houtR⟩ := runActive_frame machine rest c₁' c₂' hst1 hag1
    have houtR2 := (runActive_frame machine rest c₂' c₁' hst1.symm
      (fun t' δ' h' => (hag1 t' δ' h').symm)).2.2.2.2
    rw [show runActive machine c₁ ((a, b) :: rest) = runActive machine c₁' rest from rfl,
      show runActive machine c₂ ((a, b) :: rest) = runActive machine c₂' rest from rfl]
    refine ⟨hstR, fun t => by linarith [hdh1 t, hdhR t], fun t => ?_, ?_, ?_⟩
    · obtain ⟨_, _⟩ := abs_le.mp (hmv t)
      obtain ⟨_, _⟩ := abs_le.mp (hbdR t)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, abs_le]
      omega
    · intro t δ hδ
      set d := c₁'.heads t - c₁.heads t
      have h1 : c₁.heads t + δ = c₁'.heads t + (δ - d) := by omega
      have h2 : c₂.heads t + δ = c₂'.heads t + (δ - d) := by linarith [hdh1 t]
      rw [h1, h2]
      by_cases hlt : |δ - d| < rest.length
      · exact hagR t (δ - d) hlt
      · rw [houtR t (δ - d) (not_lt.mp hlt), houtR2 t (δ - d) (not_lt.mp hlt), ← h1, ← h2]
        exact hstepEq t δ hδ
    · intro t δ hδ
      set d := c₁'.heads t - c₁.heads t
      have h1 : c₁.heads t + δ = c₁'.heads t + (δ - d) := by omega
      obtain ⟨_, _⟩ := abs_le.mp (hmv t)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, le_abs] at hδ
      rw [h1, houtR t (δ - d) (by rw [le_abs]; omega), ← h1]
      exact hne1 t _ (by omega)

/-! ### Recursive `2^d`-step window simulator `simRec` -/

private def winPack {H : ℕ} (tapes : Fin H → ℤ → BitString 2) (heads : Fin H → ℤ)
    (N : ℕ) : Fin H → BitString (2 * N) := fun t i =>
  tapes t (heads t + ((i.val / 2 : ℕ) : ℤ) - ((N / 2 : ℕ) : ℤ))
    ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩

private noncomputable def packCfg {k : ℕ} {State : Type} [Fintype State]
    (st : Option State) (tapes : Fin (k + 2) → ℤ → BitString 2) (heads : Fin (k + 2) → ℤ)
    (N : ℕ) : BitString (stateBits State + (k + 2) * (2 * N)) :=
  Fin.append (encodeState st)
    ((BitString.blocksEquiv (m := k + 2) (k := 2 * N)).symm (winPack tapes heads N))

private theorem packCfg_cast {k N₁ N₂ : ℕ} {State : Type} [Fintype State] (hN : N₁ = N₂)
    (st : Option State) (tapes : Fin (k + 2) → ℤ → BitString 2) (heads : Fin (k + 2) → ℤ) :
    packCfg st tapes heads N₁ ∘ Fin.cast (by rw [hN]) = packCfg st tapes heads N₂ := by
  subst hN
  rfl

private noncomputable def step1Fn {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    BitString ((stateBits State + (k + 2) * (2 * 1)) + 1 * 2) →
      BitString ((stateBits State + (k + 2) * (2 * 1)) + (k + 2) * 2) := fun x =>
  let stIn : BitString (stateBits State) := fun i => x (Fin.castAdd (1 * 2) (Fin.castAdd _ i))
  let wIn : Fin (k + 2) → BitString 2 :=
    BitString.blocksEquiv fun i => x (Fin.castAdd (1 * 2) (Fin.natAdd (stateBits State) i))
  let cfg : ActiveCfg k State := ⟨decodeState stIn, fun t _ => wIn t, fun _ => 0⟩
  let cfg' := stepActive machine cfg (x (Fin.natAdd _ ⟨0, by omega⟩))
    (x (Fin.natAdd _ ⟨1, by omega⟩))
  Fin.append (Fin.append (encodeState cfg'.st)
    ((BitString.blocksEquiv (m := k + 2) (k := 2)).symm fun t => cfg'.tapes t 0))
    ((BitString.blocksEquiv (m := k + 2) (k := 2)).symm fun t =>
      (BitString.equivFin 2).symm ⟨(cfg'.heads t + 1).toNat % 4, Nat.mod_lt _ (by decide)⟩)

private noncomputable def step1Circ {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    Circuit signature ((stateBits State + (k + 2) * (2 * 1)) + 1 * 2)
      ((stateBits State + (k + 2) * (2 * 1)) + (k + 2) * 2) :=
  (exists_computes_size_eq_complexity (I := interpretation) (f := step1Fn machine)).choose

private theorem toNat_add_pow_lt {d : ℕ} {δ : ℤ} (h : |δ| ≤ (2 ^ d : ℕ)) :
    (δ + (2 ^ d : ℤ)).toNat < 2 ^ (d + 2) := by
  obtain ⟨_, _⟩ := abs_le.mp h
  have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega)
  have h1 : ((2 ^ d : ℕ) : ℤ) = (2 ^ d : ℤ) := by norm_cast
  have h2 : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  omega

@[local simp]
private theorem winPack_one {H : ℕ} (tapes : Fin H → ℤ → BitString 2) (heads : Fin H → ℤ)
    (t : Fin H) (b : Fin 2) : winPack tapes heads 1 t b = tapes t (heads t) b := by
  simp [winPack, show b.val / 2 = 0 by omega, show b.val % 2 = b.val by omega]

private theorem eval_step1Circ {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (cfg : ActiveCfg k State) (active coin : Bool) :
    let cfg' := stepActive machine cfg active coin
    (step1Circ machine).eval interpretation
      (Fin.append (packCfg cfg.st cfg.tapes cfg.heads 1)
        (fun i : Fin (1 * 2) => if i.val = 0 then active else coin)) =
      Fin.append (packCfg cfg'.st cfg'.tapes cfg.heads 1)
        ((BitString.blocksEquiv (m := k + 2) (k := 2)).symm fun t =>
          (BitString.equivFin 2).symm ⟨(cfg'.heads t - cfg.heads t + 1).toNat,
            toNat_add_pow_lt (d := 0)
              (by simpa using stepActive_move_le machine cfg active coin t)⟩) := by
  rw [step1Circ, funext (exists_computes_size_eq_complexity (I := interpretation)
    (f := step1Fn machine)).choose_spec.1]
  simp only [step1Fn, packCfg, Fin.append_left, Fin.append_right, decodeState_encodeState,
    Equiv.apply_symm_apply, ↓reduceIte, one_ne_zero]
  obtain ⟨hst1, hdh1, htc1, _⟩ := stepActive_frame machine (c₁ := ⟨cfg.st, fun t _ =>
    winPack cfg.tapes cfg.heads 1 t, fun _ => 0⟩) (c₂ := cfg) rfl
    (fun t => funext fun b => by simp) active coin
  refine congrArg₂ Fin.append (congrArg₂ Fin.append (congrArg encodeState hst1)
    (congrArg _ (funext fun t => funext fun b => by simpa using congrFun (htc1 t) b)))
    (congrArg _ (funext fun t => congrArg (BitString.equivFin 2).symm (Fin.ext (by
      have := abs_le.mp (stepActive_move_le machine cfg active coin t)
      dsimp only
      rw [show _ + 1 = (stepActive machine cfg active coin).heads t - cfg.heads t + 1 by
        linarith [hdh1 t], Nat.mod_eq_of_lt (by omega)]))))

private noncomputable def simRec {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ∀ d : ℕ, Circuit signature ((stateBits State + (k + 2) * (2 * (2 * 2 ^ d - 1))) + 2 ^ d * 2)
      ((stateBits State + (k + 2) * (2 * (2 * 2 ^ d - 1))) + (k + 2) * (d + 2))
  | 0 => step1Circ machine
  | d + 1 =>
    let castIn := Circuit.wiring signature (Fin.cast (by
      have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have h2 : 4 * 2 ^ d - 1 = 2 * 2 ^ (d + 1) - 1 := by omega
      rw [h2, h1]; ring :
      (stateBits State + (k + 2) * (2 * (4 * 2 ^ d - 1))) + (2 ^ d * 2 + 2 ^ d * 2) =
        (stateBits State + (k + 2) * (2 * (2 * 2 ^ (d + 1) - 1))) + 2 ^ (d + 1) * 2))
    let castOut := Circuit.wiring signature (Fin.cast (by
      have h1 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have h2 : 2 * 2 ^ (d + 1) - 1 = 4 * 2 ^ d - 1 := by omega
      rw [h2] :
      (stateBits State + (k + 2) * (2 * (2 * 2 ^ (d + 1) - 1))) + (k + 2) * (d + 1 + 2) =
        (stateBits State + (k + 2) * (2 * (4 * 2 ^ d - 1))) + (k + 2) * (d + 2 + 1)))
    castOut.comp ((simStepAux (stateBits State) (k + 2) (2 ^ d) (d + 2) (simRec machine d)).comp
      castIn)

private theorem midSlice_winPack {H P : ℕ} (hP : 0 < P) (tapes : Fin H → ℤ → BitString 2)
    (heads : Fin H → ℤ) (t : Fin H) :
    midSlice (winPack tapes heads (4 * P - 1) t) = winPack tapes heads (2 * P - 1) t := by
  funext i
  simp only [midSlice, winPack, show (2 * P + i.val) % 2 = i.val % 2 by omega,
    show (4 * P - 1) / 2 = 2 * P - 1 by omega, show (2 * P - 1) / 2 = P - 1 by omega]
  congr 1
  omega

private theorem spliceWin_winPack {H P : ℕ} (hP : 0 < P) (tapes₀ tapes₁ : Fin H → ℤ → BitString 2)
    (heads₀ : Fin H → ℤ)
    (ht : ∀ t (δ : ℤ), (P : ℤ) ≤ |δ| → tapes₁ t (heads₀ t + δ) = tapes₀ t (heads₀ t + δ))
    (t : Fin H) :
    spliceWin (winPack tapes₁ heads₀ (2 * P - 1) t) (winPack tapes₀ heads₀ (4 * P - 1) t) =
      winPack tapes₁ heads₀ (4 * P - 1) t := by
  funext i
  simp only [spliceWin, winPack, show (4 * P - 1) / 2 = 2 * P - 1 by omega]
  by_cases h : 2 * P ≤ i.val ∧ i.val < 2 * P + 2 * (2 * P - 1)
  · rw [dite_eq_left h]
    simp only [show (i.val - 2 * P) / 2 = i.val / 2 - P by omega,
      show (i.val - 2 * P) % 2 = i.val % 2 by omega, show (2 * P - 1) / 2 = P - 1 by omega]
    congr 1
    omega
  · rw [dite_eq_right h, add_sub_assoc]
    exact (congrFun (ht t ((i.val / 2 : ℤ) - ((2 * P - 1 : ℕ) : ℤ))
      (by have := i.isLt; rw [le_abs]; omega)) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩).symm

private theorem rotShift_fwd_mod_eq {P L : ℕ} (hL : 2 * P < 2 ^ L) {Δ : ℤ} (hΔ : |Δ| ≤ P) :
    rotShift (4 * P - 1) L true (Δ + P).toNat % (4 * P - 1) = (Δ + P).toNat % (4 * P - 1) := by
  obtain ⟨_, _⟩ := abs_le.mp hΔ
  rw [rotShift_fwd_mod, Nat.mod_eq_of_lt (show (Δ + P).toNat < 2 ^ L by omega)]

private def rotSpliced {H P L : ℕ} (tapes₀ tapes₁ : Fin H → ℤ → BitString 2)
    (heads₀ : Fin H → ℤ) (Δ : Fin H → ℤ) (t : Fin H) : BitString (2 * (4 * P - 1)) :=
  rotWin
    (spliceWin (winPack tapes₁ heads₀ (2 * P - 1) t) (winPack tapes₀ heads₀ (4 * P - 1) t))
    (4 * P - 1 - P + rotShift (4 * P - 1) L true (Δ t + P).toNat)

private theorem eval_simRec_unrot {H P L : ℕ} (hP : 0 < P) (hL : 2 * P < 2 ^ L)
    (tapes₀ tapes₁ tapes₂ : Fin H → ℤ → BitString 2) (heads₀ : Fin H → ℤ) (Δ : Fin H → ℤ)
    (hΔ : ∀ t, |Δ t| ≤ P)
    (ht₁ : ∀ t (δ : ℤ), (P : ℤ) ≤ |δ| → tapes₁ t (heads₀ t + δ) = tapes₀ t (heads₀ t + δ))
    (ht₂ : ∀ t (δ : ℤ), (P : ℤ) ≤ |δ| →
      tapes₂ t (heads₀ t + Δ t + δ) = tapes₁ t (heads₀ t + Δ t + δ)) (t : Fin H) :
    rotWin
      (spliceWin (winPack tapes₂ (fun t' => heads₀ t' + Δ t') (2 * P - 1) t)
        (rotSpliced (L := L) tapes₀ tapes₁ heads₀ Δ t))
      (P + rotShift (4 * P - 1) L false (Δ t + P).toNat) =
      winPack tapes₂ heads₀ (4 * P - 1) t := by
  obtain ⟨_, _⟩ := abs_le.mp (hΔ t)
  rw [rotSpliced, spliceWin_winPack hP tapes₀ tapes₁ heads₀ ht₁ t]
  set δp := (Δ t + P).toNat
  funext i
  simp only [rotWin, spliceWin]
  set r := (i.val / 2 + (P + rotShift (4 * P - 1) L false δp)) % (4 * P - 1) with hr_eq
  have hr : r < 4 * P - 1 := Nat.mod_lt _ (by omega)
  have hback : (r + (4 * P - 1 - P + rotShift (4 * P - 1) L true δp)) % (4 * P - 1) =
      i.val / 2 := by
    rw [hr_eq, Nat.mod_add_mod, show i.val / 2 + (P + rotShift (4 * P - 1) L false δp) +
        (4 * P - 1 - P + rotShift (4 * P - 1) L true δp) = (4 * P - 1) + (i.val / 2 +
        (rotShift (4 * P - 1) L true δp + rotShift (4 * P - 1) L false δp)) by omega,
      Nat.add_mod_left, Nat.add_mod, rotShift_fwd_add_bwd (4 * P - 1) L _ (by omega), Nat.add_zero,
      Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have hm1 : (r + (4 * P - 1 - P + δp)) % (4 * P - 1) = i.val / 2 := by
    rw [Nat.add_mod r, Nat.add_mod (4 * P - 1 - P), ← rotShift_fwd_mod_eq hL (hΔ t),
      ← Nat.add_mod (4 * P - 1 - P), ← Nat.add_mod, hback]
  by_cases hmid : 2 * P ≤ 2 * r + i.val % 2 ∧ 2 * r + i.val % 2 < 2 * P + 2 * (2 * P - 1)
  · rw [dite_eq_left hmid]
    rw [show r + (4 * P - 1 - P + δp) = (4 * P - 1) + (r + Δ t).toNat by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hm1
    simp only [winPack, ← hr_eq, show (2 * P - 1) / 2 = P - 1 by omega, show (4 * P - 1) / 2 =
      2 * P - 1 by omega, show (2 * r + i.val % 2 - 2 * P) / 2 = r - P by omega,
      show (2 * r + i.val % 2 - 2 * P) % 2 = i.val % 2 by omega]
    exact congrArg₂ (tapes₂ t) (by omega) (Fin.ext rfl)
  · rw [dite_eq_right hmid]
    simp only [winPack, ← hr_eq, show (4 * P - 1) / 2 = 2 * P - 1 by omega, show (2 * r +
      i.val % 2) / 2 = r by omega, show (2 * r + i.val % 2) % 2 = i.val % 2 by omega, hback,
      show (2 * (i.val / 2) + i.val % 2) / 2 = i.val / 2 by omega,
      show (2 * (i.val / 2) + i.val % 2) % 2 = i.val % 2 by omega]
    have hge : (P : ℤ) ≤ |((i.val / 2 : ℤ) - ((2 * P - 1 : ℕ) : ℤ)) - Δ t| := by
      by_contra hlt
      obtain ⟨_, _⟩ := abs_lt.mp (not_le.mp hlt)
      have hc := Nat.ModEq.add_right_cancel' (4 * P - 1 - P + δp) (hm1.trans (by
        rw [show ((i.val / 2 : ℤ) - Δ t).toNat + (4 * P - 1 - P + δp) = (4 * P - 1) + i.val / 2 by
          omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)] :
          i.val / 2 = (((i.val / 2 : ℤ) - Δ t).toNat + (4 * P - 1 - P + δp)) % (4 * P - 1)))
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at hc
      omega
    simpa only [show heads₀ t + Δ t + ((((i.val / 2 : ℕ) : ℤ) - ((2 * P - 1 : ℕ) : ℤ)) - Δ t) =
      heads₀ t + ((i.val / 2 : ℕ) : ℤ) - ((2 * P - 1 : ℕ) : ℤ) by omega] using
      congrFun (ht₂ t ((((i.val / 2 : ℕ) : ℤ) - ((2 * P - 1 : ℕ) : ℤ)) - Δ t) hge).symm _

private theorem midSlice_rotWin_splice {H P L : ℕ} (hP : 0 < P) (hL : 2 * P < 2 ^ L)
    (tapes₀ tapes₁ : Fin H → ℤ → BitString 2) (heads₀ : Fin H → ℤ) (Δ : Fin H → ℤ)
    (hΔ : ∀ t, |Δ t| ≤ P) (ht : ∀ t (δ : ℤ), (P : ℤ) ≤ |δ| →
      tapes₁ t (heads₀ t + δ) = tapes₀ t (heads₀ t + δ)) (t : Fin H) :
    midSlice (rotSpliced (L := L) tapes₀ tapes₁ heads₀ Δ t) =
      winPack tapes₁ (fun t' => heads₀ t' + Δ t') (2 * P - 1) t := by
  obtain ⟨_, _⟩ := abs_le.mp (hΔ t)
  rw [rotSpliced, spliceWin_winPack hP tapes₀ tapes₁ heads₀ ht t]
  funext i
  let q := ((P + i.val / 2 : ℤ) + Δ t).toNat
  have hsum : ((2 * P + i.val) / 2 + (4 * P - 1 - P +
      rotShift (4 * P - 1) L true (Δ t + P).toNat)) % (4 * P - 1) = q := by
    rw [Nat.add_mod, Nat.add_mod (4 * P - 1 - P), rotShift_fwd_mod_eq hL (hΔ t),
      ← Nat.add_mod (4 * P - 1 - P), ← Nat.add_mod, show (2 * P + i.val) / 2 +
        (4 * P - 1 - P + (Δ t + P).toNat) = (4 * P - 1) + q by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  simpa only [midSlice, rotWin, winPack, hsum, show (2 * q + (2 * P + i.val) % 2) / 2 = q by omega,
    show (2 * q + (2 * P + i.val) % 2) % 2 = i.val % 2 by omega,
    show (2 * P - 1) / 2 = P - 1 by omega, show (4 * P - 1) / 2 = 2 * P - 1 by omega] using
    congrArg₂ (tapes₁ t) (by omega) (Fin.ext rfl)

private def packSteps (steps : List (Bool × Bool)) : BitString (steps.length * 2) := fun i =>
  let p := steps.getD (i.val / 2) (false, false)
  if i.val % 2 = 0 then p.1 else p.2

private theorem cast_append2 {A₁ A₂ B₁ B₂ : ℕ} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (u₁ : BitString A₁) (u₂ : BitString A₂) (v₁ : BitString B₁) (v₂ : BitString B₂)
    (hu : u₁ ∘ Fin.cast hA.symm = u₂) (hv : v₁ ∘ Fin.cast hB.symm = v₂) :
    Fin.append u₁ v₁ ∘ Fin.cast (by omega : A₂ + B₂ = A₁ + B₁) = Fin.append u₂ v₂ := by
  subst hA hB hu hv
  rfl

private theorem packSteps_split {P M : ℕ} {steps : List (Bool × Bool)}
    (hM : M = P * 2 + P * 2) (hlen : M = steps.length * 2)
    (hs0 : (steps.take P).length = P) (hs1 : (steps.drop P).length = P) :
    (packSteps steps ∘ Fin.cast hlen) ∘ Fin.cast hM.symm =
      Fin.append (packSteps (steps.take P) ∘ Fin.cast (by rw [hs0]))
        (packSteps (steps.drop P) ∘ Fin.cast (by rw [hs1])) := funext fun i => by
  by_cases hq : i.val < P * 2
  · rw [BitString.append_apply_lt _ _ _ hq]
    simp only [packSteps, Function.comp_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (show i.val / 2 < P by omega)]
  · rw [BitString.append_apply_ge _ _ _ hq]
    simp only [packSteps, Function.comp_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show i.val % 2 = (i.val - P * 2) % 2 by omega,
      show i.val / 2 = P + (i.val - P * 2) / 2 by omega]

private theorem eval_simRec {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ∀ (d : ℕ) (cfg : ActiveCfg k State) (steps : List (Bool × Bool))
      (hlen : steps.length = 2 ^ d),
      let cfg' := runActive machine cfg steps
      (simRec machine d).eval interpretation
        (Fin.append (packCfg cfg.st cfg.tapes cfg.heads (2 * 2 ^ d - 1))
          (packSteps steps ∘ Fin.cast (by rw [hlen]))) =
        Fin.append (packCfg cfg'.st cfg'.tapes cfg.heads (2 * 2 ^ d - 1))
          ((BitString.blocksEquiv (m := k + 2) (k := d + 2)).symm fun t =>
            (BitString.equivFin (d + 2)).symm ⟨(cfg'.heads t - cfg.heads t + (2 ^ d : ℤ)).toNat,
              toNat_add_pow_lt (by simpa [hlen] using (runActive_frame machine steps cfg cfg rfl
                (fun _ _ _ => rfl)).2.2.1 t)⟩)
  | 0, cfg, steps, hlen => by
    obtain ⟨a, b, rfl⟩ : ∃ a b, steps = [(a, b)] := by
      rcases steps with _ | ⟨⟨a, b⟩, _ | _⟩ <;> simp_all
    rw [show packSteps [(a, b)] ∘ Fin.cast rfl = fun i : Fin (1 * 2) =>
      if i.val = 0 then a else b from funext fun i => by fin_cases i <;> simp [packSteps]]
    simpa [simRec, runActive] using eval_step1Circ machine cfg a b
  | d + 1, cfg, steps, hlen => by
    set P := 2 ^ d
    have hP : 0 < P := Nat.pow_pos (by omega)
    have h2d1 : 2 ^ (d + 1) = 2 * P := pow_succ' 2 d
    have hL : 2 * P < 2 ^ (d + 2) := by linarith [show 2 ^ (d + 2) = 4 * P by ring]
    have hs0 : (steps.take P).length = P := by
      simp [hlen, h2d1, Nat.min_eq_left (by omega : P ≤ 2 * P)]
    have hs1 : (steps.drop P).length = P := by simp [hlen, h2d1, Nat.two_mul]
    set cfg1 := runActive machine cfg (steps.take P)
    set cfg2 := runActive machine cfg1 (steps.drop P)
    obtain ⟨_, _, hΔ0', _, ht1'⟩ :=
      runActive_frame machine (steps.take P) cfg cfg rfl (fun _ _ _ => rfl)
    obtain ⟨_, _, hΔ1', _, ht2'⟩ :=
      runActive_frame machine (steps.drop P) cfg1 cfg1 rfl (fun _ _ _ => rfl)
    have hΔ0 : ∀ t, |cfg1.heads t - cfg.heads t| ≤ P := fun t => by simpa [hs0] using hΔ0' t
    have hΔ1 : ∀ t, |cfg2.heads t - cfg1.heads t| ≤ P := fun t => by simpa [hs1] using hΔ1' t
    have ht1 : ∀ t (δ : ℤ), (P : ℤ) ≤ |δ| → cfg1.tapes t (cfg.heads t + δ) =
        cfg.tapes t (cfg.heads t + δ) := fun t δ hδ => ht1' t δ (by simpa [hs0] using hδ)
    have hih0 := eval_simRec machine d cfg (steps.take P) hs0
    have hih1 := eval_simRec machine d cfg1 (steps.drop P) hs1
    unfold packCfg at hih0 hih1
    rw [show winPack cfg.tapes cfg.heads (2 * P - 1) = _ from
      funext fun t => (midSlice_winPack hP cfg.tapes cfg.heads t).symm] at hih0
    rw [show winPack cfg1.tapes cfg1.heads (2 * P - 1) = _ from funext fun t => by
      simpa only [add_sub_cancel] using (midSlice_rotWin_splice hP hL cfg.tapes cfg1.tapes
        cfg.heads (fun t' => cfg1.heads t' - cfg.heads t') hΔ0 ht1 t).symm] at hih1
    have hN : 2 * 2 ^ (d + 1) - 1 = 4 * P - 1 := by omega
    have hfin := funext fun t => by
      simpa only [rotSpliced, add_sub_cancel, show ((P : ℕ) : ℤ) = (2 ^ d : ℤ) by norm_cast] using
        eval_simRec_unrot hP hL cfg.tapes cfg1.tapes cfg2.tapes cfg.heads
          (fun t' => cfg1.heads t' - cfg.heads t') hΔ0 ht1
          (fun t' δ hδ => by
            simpa only [add_sub_cancel] using ht2' t' δ (by simpa [hs1] using hδ)) t
    have hcfg2 : runActive machine cfg steps = cfg2 := by
      simp only [runActive, cfg2, cfg1, ← List.foldl_append, List.take_append_drop]
    simp only [simRec, Circuit.eval_comp, Circuit.eval_wiring]
    rw [cast_append2 (by rw [hN]) (by ring) _ _ _ _ (packCfg_cast hN _ _ _)
      (packSteps_split (by ring) (by rw [hlen]) hs0 hs1), packCfg,
      eval_simStepAux (simRec machine d) _ _ _ _ _ _ _ _ _ _ hih0 hih1, hfin]
    refine cast_append2 (by rw [hN]) (by ring) _ _ _ _
      (by rw [hcfg2]; exact packCfg_cast hN.symm _ _ _) (funext fun i =>
      congrArg (fun f => (BitString.blocksEquiv (m := k + 2) (k := d + 2 + 1)).symm f _)
        (funext fun t => congrArg (BitString.equivFin _).symm (Fin.ext (by
          have := abs_le.mp (hΔ0 t)
          have := abs_le.mp (hΔ1 t)
          have : (2 ^ (d + 1) : ℤ) = 2 * (P : ℤ) := by exact_mod_cast h2d1
          dsimp only [cfg1, cfg2, P] at *
          rw [hcfg2]
          omega))))

private theorem exists_size_simRec_le {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ∃ C : ℕ, ∀ d : ℕ, (simRec machine d).size ≤ C * 2 ^ d * (d + 1) ^ 2 := by
  let C := (step1Circ machine).size + 186 * (k + 2) + 1
  refine ⟨C, fun d => ?_⟩
  induction d with
  | zero => simp [simRec, C]; omega
  | succ d ih =>
    have h1 := size_simStepAux_le (stateBits State) (k + 2) (2 ^ d) (d + 2) (simRec machine d)
    have hsz : (simRec machine (d + 1)).size =
        (simStepAux (stateBits State) (k + 2) (2 ^ d) (d + 2) (simRec machine d)).size := by
      simp [simRec]
    rw [hsz]
    have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hd3 : d + 3 ≤ 3 * 2 ^ d := by
      have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
      omega
    have hsq3 : (d + 2 + 1) ^ 2 ≤ 6 * (d + 2) * 2 ^ d := by
      have : d + 2 + 1 ≤ 2 * (d + 2) := by omega
      nlinarith
    have hterm : 48 * (k + 2) * (d + 2) * 2 ^ d + 23 * (k + 2) * (d + 2 + 1) ^ 2 ≤
        C * 2 ^ (d + 1) * (d + 2) := by
      have hB : 23 * (k + 2) * (d + 2 + 1) ^ 2 ≤ 138 * (k + 2) * (d + 2) * 2 ^ d := by
        have := Nat.mul_le_mul_left (23 * (k + 2)) hsq3
        linarith
      have hC : 186 * (k + 2) ≤ C := by dsimp only [C]; omega
      calc 48 * (k + 2) * (d + 2) * 2 ^ d + 23 * (k + 2) * (d + 2 + 1) ^ 2
          ≤ 186 * (k + 2) * (d + 2) * 2 ^ d := by linarith
        _ = (186 * (k + 2)) * 2 ^ d * (d + 2) := by ring
        _ ≤ C * (2 * 2 ^ d) * (d + 2) := by gcongr; omega
        _ = C * 2 ^ (d + 1) * (d + 2) := by rw [h2d]
    have hsq : (d + 1) ^ 2 + (d + 2) ≤ (d + 2) ^ 2 := by nlinarith
    calc (simStepAux (stateBits State) (k + 2) (2 ^ d) (d + 2) (simRec machine d)).size
        ≤ 2 * (simRec machine d).size +
            (48 * (k + 2) * (d + 2) * 2 ^ d + 23 * (k + 2) * (d + 2 + 1) ^ 2) := by omega
      _ ≤ 2 * (C * 2 ^ d * (d + 1) ^ 2) + C * 2 ^ (d + 1) * (d + 2) := by omega
      _ = C * 2 ^ (d + 1) * ((d + 1) ^ 2 + (d + 2)) := by rw [h2d]; ring
      _ ≤ C * 2 ^ (d + 1) * (d + 2) ^ 2 := Nat.mul_le_mul_left _ hsq

/-! ### Full `O(T log² T)` PTM circuit compiler (`ptmCircuit`) -/

private noncomputable def initStateBits {State : Type} [Fintype State]
    (s : Option State) : List Bool :=
  List.ofFn (encodeState s)

private def ptmSimInWidth (S k T : ℕ) : ℕ :=
  (S + (k + 2) * (2 * (2 * 2 ^ Nat.clog 2 (T + 1) - 1))) + 2 ^ Nat.clog 2 (T + 1) * 2

private def ptmTape0Sub (T effLen P cell b : ℕ) : Fin (T + effLen) ⊕ Bool :=
  if h : P - 1 ≤ cell ∧ cell < P - 1 + min effLen (T + 1) then
    if b = 0 then .inr true
    else .inl ⟨T + (cell - (P - 1)), by have := Nat.min_le_left effLen (T + 1); omega⟩
  else if cell = P - 1 + min effLen (T + 1) then .inr (decide (b = 1))
  else .inr false

private noncomputable def ptmInitWire {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (T effLen : ℕ) :
    Fin ((stateBits State + (k + 2) * (2 * (2 * 2 ^ Nat.clog 2 (T + 1) - 1))) +
      2 ^ Nat.clog 2 (T + 1) * 2) → Fin (T + effLen) ⊕ Bool := fun i =>
  let P := 2 ^ Nat.clog 2 (T + 1)
  let N := 2 * P - 1
  if i.val < stateBits State then .inr ((initStateBits (some machine.initial)).getD i.val false)
  else if i.val < stateBits State + (k + 2) * (2 * N) then
    let rem := i.val - stateBits State
    if rem / (2 * N) = 0 then ptmTape0Sub T effLen P ((rem % (2 * N)) / 2) ((rem % (2 * N)) % 2)
    else .inr false
  else
    let q := i.val - (stateBits State + (k + 2) * (2 * N))
    if h : q / 2 < T then
      if q % 2 = 0 then .inr true else .inl ⟨q / 2, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
    else .inr false

private def ptmOutWire (S k T : ℕ) :
    Fin (2 * T + 1) →
      Fin ((S + (k + 2) * (2 * (2 * 2 ^ Nat.clog 2 (T + 1) - 1))) +
        (k + 2) * (Nat.clog 2 (T + 1) + 2)) ⊕ Bool := fun i =>
  let P := 2 ^ Nat.clog 2 (T + 1)
  let N := 2 * P - 1
  let W := (S + (k + 2) * (2 * N)) + (k + 2) * (Nat.clog 2 (T + 1) + 2)
  if i.val < 2 * T then
    let idx := S + (k + 1) * (2 * N) + (2 * (P - 1 + i.val / 2) + i.val % 2)
    if h2 : idx < W then .inl ⟨idx, h2⟩ else .inr false
  else .inr false

/-- **Uniform `O(T log² T)` multi-output `MultiTapePTM` compiler**: takes `(coins : BitString T)`
and `(inp : BitString effLen)` and outputs
`BitString.ofList (2 * T + 1) (delimit (runClosedCoins ...))`, with gate count `O(T log² T)`
independent of `effLen`. -/
noncomputable def ptmCircuit {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (T effLen : ℕ) :
    Circuit signature (T + effLen) (2 * T + 1) :=
  (substituteCircuit (ptmOutWire (stateBits State) k T)).comp
    ((simRec machine (Nat.clog 2 (T + 1))).comp (substituteCircuit (ptmInitWire machine T effLen)))

/-- **`O(T log² T)` gate-count bound for `ptmCircuit`**, completely independent of `effLen`. -/
theorem exists_size_ptmCircuit_le {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ∃ C : ℕ, ∀ T effLen : ℕ,
      (ptmCircuit machine T effLen).size ≤ C * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 := by
  obtain ⟨Cs, hCs⟩ := exists_size_simRec_le machine
  refine ⟨8 * Cs + 4, fun T effLen => ?_⟩
  set d := Nat.clog 2 (T + 1)
  have hpow : 2 ^ d ≤ 2 * (T + 1) := Nat.pow_clog_le_mul (by omega) (by omega)
  have hdlog : d + 1 ≤ 2 * (Nat.log 2 (T + 2) + 1) := by
    have h1 : d ≤ Nat.log 2 (T + 1) + 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (Nat.lt_pow_succ_log_self (by omega) (T + 1)).le
    have h2 : Nat.log 2 (T + 1) ≤ Nat.log 2 (T + 2) := Nat.log_mono_right (by omega)
    omega
  have h1 : (simRec machine d).size ≤ 8 * Cs * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 :=
    (hCs d).trans <| calc Cs * 2 ^ d * (d + 1) ^ 2
        ≤ Cs * (2 * (T + 1)) * (2 * (Nat.log 2 (T + 2) + 1)) ^ 2 := by gcongr
      _ = 8 * Cs * (T + 1) * (Nat.log 2 (T + 2) + 1) ^ 2 := by ring
      _ ≤ 8 * Cs * (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 := by gcongr; omega
  have hpos : 1 ≤ (T + 2) * (Nat.log 2 (T + 2) + 1) ^ 2 := by nlinarith
  simp only [ptmCircuit, Circuit.size_comp, size_substituteCircuit]
  nlinarith

private theorem eval_ptmTape0Sub {k T effLen P : ℕ} (hP : T + 1 ≤ P) (coins : BitString T)
    (inp : BitString effLen) (cell : ℕ) (b : Fin 2) :
    (ptmTape0Sub T effLen P cell b.val).elim (Fin.append coins inp) id =
      initActiveTapes k ((List.ofFn inp).take (T + 1)) 0
        (1 + (cell : ℤ) - ((P - 1 : ℕ) : ℤ)) b := by
  simp only [ptmTape0Sub, initActiveTapes, Fin.val_zero, ↓reduceIte, List.length_take,
    List.length_ofFn, Nat.min_comm (T + 1)]
  by_cases hpos : P - 1 ≤ cell ∧ cell < P - 1 + min effLen (T + 1)
  · simp only [hpos, and_self, ↓reduceDIte, cellBits, List.getElem_take, List.getElem_ofFn,
      show ¬ (1 + (cell : ℤ) - ((P - 1 : ℕ) : ℤ) ≤ 0) by omega,
      show (1 + (cell : ℤ) - ((P - 1 : ℕ) : ℤ)).toNat - 1 < min effLen (T + 1) by omega,
      ↓reduceIte]
    fin_cases b
    · rfl
    · simp only [one_ne_zero, ↓reduceIte, Sum.elim_inl]
      rw [BitString.append_apply_ge _ _ _ (not_lt.mpr (Nat.le_add_right _ _))]
      exact congrArg inp (Fin.ext (by dsimp only; omega))
  · simp only [hpos, ↓reduceDIte]
    fin_cases b <;>
      (dsimp only; split_ifs <;> first | omega | simp_all [cellBits, rightBoundaryCell])

private theorem eval_ptmInit {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (T effLen : ℕ) (coins : BitString T)
    (inp : BitString effLen) :
    let P := 2 ^ Nat.clog 2 (T + 1)
    let xs := (List.ofFn inp).take (T + 1)
    let steps := (List.ofFn coins).map (fun b => (true, b)) ++ List.replicate (P - T) (false, false)
    (substituteCircuit (ptmInitWire machine T effLen)).eval interpretation (Fin.append coins inp) =
      Fin.append (packCfg (some machine.initial) (initActiveTapes k xs) (initActiveHeads k)
        (2 * P - 1)) (packSteps steps ∘ Fin.cast (by
          have hP : T + 1 ≤ P := Nat.le_pow_clog (by omega) (T + 1); simp [steps]; omega)) := by
  funext i
  rw [eval_substituteCircuit]
  dsimp only [substitute, ptmInitWire, packCfg]
  have hP : T + 1 ≤ 2 ^ Nat.clog 2 (T + 1) := Nat.le_pow_clog (by omega) (T + 1)
  by_cases h1 : i.val < stateBits State
  · simp only [h1, ↓reduceIte, Sum.elim_inr, id_eq, initStateBits, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, ↓reduceDIte, Option.getD_some]
    rw [BitString.append_apply_lt _ _ _ (by omega), BitString.append_apply_lt _ _ _ h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.val < stateBits State + (k + 2) * (2 * (2 * 2 ^ Nat.clog 2 (T + 1) - 1))
    · simp only [h2, ↓reduceIte]
      rw [BitString.append_apply_lt _ _ _ h2, BitString.append_apply_ge _ _ _ h1,
        BitString.blocksEquiv_symm_val]
      simp only [winPack, initActiveHeads,
        show (2 * 2 ^ Nat.clog 2 (T + 1) - 1) / 2 = 2 ^ Nat.clog 2 (T + 1) - 1 by omega]
      by_cases ht0 : (i.val - stateBits State) / (2 * (2 * 2 ^ Nat.clog 2 (T + 1) - 1)) = 0
      · simp only [ht0, ↓reduceIte]
        exact eval_ptmTape0Sub (k := k) hP coins inp _ ⟨_, Nat.mod_lt _ (by omega)⟩
      · simp [ht0, initActiveTapes, cellBits]
    · simp only [h2, ↓reduceIte]
      rw [BitString.append_apply_ge _ _ _ h2]
      simp only [packSteps, Function.comp_apply, Fin.val_cast, List.getD_eq_getElem?_getD]
      split_ifs with hst hb
      · rw [List.getElem?_append_left (by simp [hst]), List.getElem?_map, List.getElem?_ofFn,
          dite_eq_left hst]
        rfl
      · rw [List.getElem?_append_left (by simp [hst]), List.getElem?_map, List.getElem?_ofFn,
          dite_eq_left hst]
        exact BitString.append_apply_lt coins inp _ hst
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
        split_ifs <;> rfl
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
        split_ifs <;> rfl

/-- **Exact functional correctness of `ptmCircuit`**: its `(2 * T + 1)`-bit output equals
`BitString.ofList (2 * T + 1) (delimit (runClosedCoins ...))`. -/
@[simp, scoped grind =]
theorem eval_ptmCircuit {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (T effLen : ℕ)
    (coins : BitString T) (inp : BitString effLen) :
    (ptmCircuit machine T effLen).eval interpretation (Fin.append coins inp) =
      BitString.ofList (2 * T + 1)
        (delimit (MultiTapePTM.runClosedCoins machine (List.ofFn coins) (List.ofFn inp))) := by
  set P := 2 ^ Nat.clog 2 (T + 1)
  have hP : T + 1 ≤ P := Nat.le_pow_clog (by omega) (T + 1)
  have hsteps : ((List.ofFn coins).map (fun b => (true, b)) ++
      List.replicate (P - T) (false, false)).length = P := by simp; omega
  let xs := (List.ofFn inp).take (T + 1)
  have hm := (runActive_matches machine (xs := xs) (List.ofFn coins) (P - T)).2.2.2.2.2.2
  rw [← MultiTapePTM.runClosedCoins_take_of_le machine (List.ofFn coins)
    (show (List.ofFn coins).length ≤ T + 1 by simp) (List.ofFn inp)]
  set out := MultiTapePTM.runClosedCoins machine (List.ofFn coins) xs
  have houtLen : out.length ≤ T := MultiTapePTM.length_output_eval_runClosed_le machine T xs out
    (by simpa [out] using MultiTapePTM.runClosedCoins_mem_support machine (List.ofFn coins) xs)
  funext i
  rw [ptmCircuit, Circuit.eval_comp, Circuit.eval_comp, eval_ptmInit, eval_simRec machine _
    ⟨some machine.initial, initActiveTapes k xs, initActiveHeads k⟩ _ hsteps,
    eval_substituteCircuit]
  by_cases hi : i.val < 2 * T
  · set N := 2 * P - 1
    set off := 2 * (P - 1 + i.val / 2) + i.val % 2
    have h2N : off < 2 * N := by omega
    have hlt1 : stateBits State + (k + 1) * (2 * N) + off <
        stateBits State + (k + 2) * (2 * N) := by nlinarith
    have hdiv : ((k + 1) * (2 * N) + off) / (2 * N) = k + 1 := by
      rw [Nat.mul_comm (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2N, Nat.add_zero]
    have hmod : ((k + 1) * (2 * N) + off) % (2 * N) = off := by
      rw [Nat.mul_comm (k + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt h2N]
    dsimp only [P, N, off] at hlt1 hdiv hmod
    simp only [substitute, ptmOutWire, packCfg, hi, ↓reduceIte,
      Nat.lt_of_lt_of_le hlt1 (Nat.le_add_right _ _), ↓reduceDIte, Sum.elim_inl]
    rw [BitString.append_apply_lt _ _ _ hlt1,
      BitString.append_apply_ge _ _ _ (not_lt.mpr ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))), BitString.blocksEquiv_symm_val]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left, hdiv, hmod, winPack, initActiveHeads,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show (2 * (2 ^ Nat.clog 2 (T + 1) - 1 + i.val / 2) + i.val % 2) / 2 =
        2 ^ Nat.clog 2 (T + 1) - 1 + i.val / 2 by omega,
      show (2 * (2 ^ Nat.clog 2 (T + 1) - 1 + i.val / 2) + i.val % 2) % 2 = i.val % 2 by omega,
      show (2 * 2 ^ Nat.clog 2 (T + 1) - 1) / 2 = 2 ^ Nat.clog 2 (T + 1) - 1 by omega,
      show (0 : ℤ) + ((2 ^ Nat.clog 2 (T + 1) - 1 + i.val / 2 : ℕ) : ℤ) -
        ((2 ^ Nat.clog 2 (T + 1) - 1 : ℕ) : ℤ) = ((i.val / 2 : ℕ) : ℤ) by omega,
      hm ((i.val / 2 : ℕ) : ℤ), show (machine.runClosedConfigFromCoins (List.ofFn coins)
        (MultiTapeMachine.initialConfig machine xs)).tapes.output = out from rfl,
      Int.natCast_nonneg, Int.toNat_natCast, true_and, BitString.ofList]
    rcases Nat.mod_two_eq_zero_or_one i.val with hpar | hpar
    · conv_rhs => rw [show i.val = 2 * (i.val / 2) by omega, getD_delimit_two_mul]
      by_cases hj : i.val / 2 < out.length <;> simp [hpar, cellBits, hj]
    · conv_rhs => rw [show i.val = 2 * (i.val / 2) + 1 by omega, getD_delimit_two_mul_add_one]
      by_cases hj : i.val / 2 < out.length <;> simp [hpar, cellBits, List.getD_eq_getElem?_getD, hj]
  · simp only [substitute, ptmOutWire, hi, ↓reduceIte, Sum.elim_inr, id_eq, BitString.ofList]
    conv_rhs => rw [show i.val = 2 * T by have := i.isLt; omega, getD_delimit_two_mul]
    simp [houtLen]

/-! ### Uniform polynomial-time code generation for `ptmCircuit` -/

private theorem code_wiring_cast_eq_id {m n : ℕ} (h : m = n) :
    (Circuit.wiring signature (Fin.cast h)).code = (Circuit.id signature m).code := by
  subst h; rfl

private def simRecStepCodeP (S H P d : ℕ)
    (prevCode : List (Op × List ℕ) × List ℕ) : List (Op × List ℕ) × List ℕ :=
  let wIn := (S + H * (2 * (2 * (2 * P) - 1))) + (2 * P) * 2
  let wOut := (S + H * (2 * (2 * (2 * P) - 1))) + H * (d + 1 + 2)
  Circuit.compCode wIn (Circuit.id signature wOut).code
    (Circuit.compCode wIn (simStepCode S H P (d + 2) prevCode) (Circuit.id signature wIn).code)

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_simRecStepCodeP (S H : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × (List (Op × List ℕ) × List ℕ)) × ℕ =>
        (2 * q.1.1, simRecStepCodeP S H q.1.1 q.2 q.1.2))
      (encProd (encProd encUnary encCode) encUnary) (encProd encUnary encCode) := by
  let encQ := encProd (encProd encUnary encCode) encUnary
  let Q := (ℕ × (List (Op × List ℕ) × List ℕ)) × ℕ
  have hWinB := unary_to_binary.comp (by polytime : ComputableInPolyTime
    (fun q : Q => (S + H * (2 * (2 * (2 * q.1.1) - 1))) + (2 * q.1.1) * 2) encQ encUnary)
  have hsim := (computableInPolyTime_simStepCode S H).comp
    (((by polytime : ComputableInPolyTime (fun q : Q => q.1.1) encQ encUnary).prod
      (by polytime : ComputableInPolyTime (fun q : Q => q.2 + 2) encQ encUnary)).prod
      ((snd encUnary encCode).comp (fst _ _)))
  exact (by polytime : ComputableInPolyTime (fun q : Q => 2 * q.1.1) encQ encUnary).prod
    (computableInPolyTime_compCode hWinB
      (computableCircuitCode_id (σ := signature) (encOp := encOp) (by polytime :
        ComputableInPolyTime
          (fun q : Q => (S + H * (2 * (2 * (2 * q.1.1) - 1))) + H * (q.2 + 1 + 2))
          encQ encUnary)).computableInPolyTime
      (computableInPolyTime_compCode hWinB hsim
        (computableCircuitCode_id (σ := signature) (encOp := encOp) (by polytime :
          ComputableInPolyTime
            (fun q : Q => (S + H * (2 * (2 * (2 * q.1.1) - 1))) + (2 * q.1.1) * 2)
            encQ encUnary)).computableInPolyTime))

private theorem simRec_foldl_eq {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) (d : ℕ) :
    (List.range d).foldl
      (fun acc m => (2 * acc.1, simRecStepCodeP (stateBits State) (k + 2) acc.1 m acc.2))
      (1, (step1Circ machine).code) = (2 ^ d, (simRec machine d).code) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    refine Prod.ext (by ring) ?_
    simp only [simRec, simRecStepCodeP, code_simStepAux, Circuit.code_comp, code_wiring_cast_eq_id]
    rw [show 2 * 2 ^ (d + 1) - 1 = 4 * 2 ^ d - 1 by omega,
      show 2 ^ (d + 1) * 2 = 2 ^ d * 2 + 2 ^ d * 2 by omega,
      show 2 * (2 * 2 ^ d) - 1 = 4 * 2 ^ d - 1 by omega,
      show 2 * 2 ^ d * 2 = 2 ^ d * 2 + 2 ^ d * 2 by omega]

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_simRec_code {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ComputableInPolyTime (fun T : ℕ => (simRec machine (Nat.clog 2 (T + 1))).code)
      encUnary encCode := by
  let S := stateBits State
  let H := k + 2
  obtain ⟨Cs, hCs⟩ := exists_size_simRec_le machine
  let M (T : ℕ) := S + H * (4 * (2 * (T + 1)) + T + 3) + 4 * (T + 1) +
    Cs * (2 * (T + 1)) * (T + 3) ^ 2 + 1
  have hB : PolyBounded (fun T : ℕ => (encUnary T).length)
      (fun T => 2 * (2 * (T + 1)) + 1 + (2 * M T * (23 + 8 * M T) + 1 + M T * (2 * M T + 1))) :=
    (PolyBounded.of_forall_le 5 1 fun T => by simp [encUnary_apply]; omega).add
      (polyBounded_encCode_bound (PolyBounded.of_forall_le (S + H * 12 + 8 + 18 * Cs + 1) 3
        fun T => by
        simp only [encUnary_apply, List.length_replicate, M]
        have h1 : 2 * (T + 1) * (T + 3) ^ 2 ≤ 18 * (T + 1) ^ 3 := by
          nlinarith [pow_two (T + 3), pow_two (T + 1)]
        nlinarith [Nat.mul_le_mul_left Cs h1, Nat.le_self_pow (by omega : 3 ≠ 0) (T + 1)]))
  have hfold := foldlWith (encIn := encUnary) (encP := encUnary) (encA := encUnary)
    (encB := encProd encUnary encCode) (encL := encList encUnary) (par := id)
    (list := fun T => List.range (Nat.clog 2 (T + 1)))
    (init := fun _ => (1, (step1Circ machine).code))
    (step := fun _ acc m => (2 * acc.1, simRecStepCodeP S H acc.1 m acc.2)) id'
    (range.comp ((unary_clog_const 2).comp (by polytime))) (const _)
    (((computableInPolyTime_simRecStepCodeP S H).comp
      (((snd _ _).comp (fst _ _)).prod (snd _ _))).of_enc_eq fun _ => rfl) hB fun T i hi => by
      rw [List.length_range] at hi
      rw [List.take_range, Nat.min_eq_left hi, simRec_foldl_eq machine i,
        Turing.MultiTapeTM.encProd_apply, List.length_append, length_delimit, encUnary_apply,
        List.length_replicate]
      have hpow : 2 ^ i ≤ 2 * (T + 1) :=
        (Nat.pow_le_pow_right (by omega) hi).trans (Nat.pow_clog_le_mul (by omega) (by omega))
      have hiT : i + 1 ≤ T + 3 :=
        (Nat.add_le_add_right (hi.trans (Nat.clog_le_self 2 (T + 1))) 1).trans (by omega)
      have hsz : (simRec machine i).size ≤ Cs * (2 * (T + 1)) * (T + 3) ^ 2 :=
        (hCs i).trans (by gcongr)
      have hH : H * (2 * (2 * 2 ^ i - 1) + (i + 2)) ≤ H * (4 * (2 * (T + 1)) + T + 3) :=
        Nat.mul_le_mul_left H (by omega)
      have hH0 : H * (2 * (2 * 2 ^ i - 1)) ≤ H * (4 * (2 * (T + 1)) + T + 3) :=
        Nat.mul_le_mul_left H (by omega)
      have h3 : (S + H * (2 * (2 * 2 ^ i - 1))) + H * (i + 2) ≤ M T := by
        rw [add_assoc, ← mul_add]; dsimp [M]; omega
      refine Nat.add_le_add (by omega) ((length_encCode_le _).trans (by
        gcongr <;> (dsimp [M, S, H] at *; omega)))
  exact ((snd encUnary encCode).comp hfold).of_enc_eq fun T =>
    congrArg encCode (congrArg Prod.snd (simRec_foldl_eq machine _)).symm

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_ptmInit {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (substituteCircuit (ptmInitWire machine p.1 p.2)).code)
      (encProd encUnary encUnary) encCode := by
  let E := encProd encUnary encUnary
  have hP := unary_pow_clog_const (input := E) (size := fun p : ℕ × ℕ => p.1 + 1) (by polytime) 2 2
  refine computableInPolyTime_substituteCircuit (by polytime) ?_
  simp only [toNat_outputs_substituteCircuit, ptmInitWire, ptmTape0Sub]
  simp only [apply_dite (Sum.elim Fin.val _), apply_ite (Sum.elim Fin.val _),
    Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq]
  let encI := encWithFinUnary E (ptmSimInWidth (stateBits State) k ·.1)
  have hq := computableInPolyTime_withFinUnary_fst (.id' (encIn := encI))
  have hiU := computableInPolyTime_withFinUnary_val (.id' (encIn := encI))
  have hi := unary_to_binary.comp hiU
  have hTb := unary_to_binary.comp ((fst _ _).comp hq)
  have hEb := unary_to_binary.comp ((snd _ _).comp hq)
  have hPb := unary_to_binary.comp (hP.comp hq)
  have hst := (bitsGetD false).comp ((const (initStateBits (some machine.initial))).prod hiU)
  polytime

open Circuit ComputableInPolyTime in
private theorem computableInPolyTime_ptmOut (S k : ℕ) :
    ComputableInPolyTime (fun T : ℕ => (substituteCircuit (ptmOutWire S k T)).code)
      encUnary encCode := by
  have hP := unary_pow_clog_const (input := encUnary) (size := fun T : ℕ => T + 1) (by polytime) 2 2
  have hclog := (unary_clog_const 2).comp
    (by polytime : ComputableInPolyTime (· + 1) encUnary encUnary)
  refine computableInPolyTime_substituteCircuit (by polytime) ?_
  simp only [toNat_outputs_substituteCircuit, ptmOutWire]
  simp only [apply_dite (Sum.elim Fin.val _), apply_ite (Sum.elim Fin.val _),
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, add_zero]
  let encI := encWithFinUnary encUnary (fun T => 2 * T + 1)
  have hq := computableInPolyTime_withFinUnary_fst (.id' (encIn := encI))
  have hi := computableInPolyTime_withFinUnary_val_binary (.id' (encIn := encI))
  have hTb := unary_to_binary.comp hq
  have hPb := unary_to_binary.comp (hP.comp hq)
  have hcb := unary_to_binary.comp (hclog.comp hq)
  polytime

/-- **Uniform polynomial-time code generation for `ptmCircuit`** in `(1^T, 1^effLen)`. -/
theorem computableInPolyTime_code_ptmCircuit {k : ℕ} {State : Type} [Fintype State]
    (machine : MultiTapePTM k Bool State) :
    ComputableInPolyTime (fun p : ℕ × ℕ => (ptmCircuit machine p.1 p.2).code)
      (encProd encUnary encUnary) encCode := by
  have hT := ComputableInPolyTime.fst (α := ℕ) (β := ℕ) encUnary encUnary
  have hInB := ComputableInPolyTime.unary_to_binary.comp (by polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2) (encProd encUnary encUnary) encUnary)
  exact (Circuit.computableInPolyTime_compCode hInB
    ((computableInPolyTime_ptmOut (stateBits State) k).comp hT)
    (Circuit.computableInPolyTime_compCode hInB ((computableInPolyTime_simRec_code machine).comp hT)
      (computableInPolyTime_ptmInit machine))).of_enc_eq fun p =>
    congrArg encCode (by simp [ptmCircuit, Circuit.code_comp])

end Cslib.Circuits.Boolean
