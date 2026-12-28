/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

public import CslibFrontier.Languages.Imp.Compiler
import CslibFrontier.Languages.Imp.Hoare

/-!
# Regression Tests for the IMP Compiler Contract

Exercises the `IMP` compiler contract and state API through ordinary imports:
* `compile_correct` on a state with register `0` holding a paired natural `Nat.pair a b` and
  nonzero (positive and negative) scratch registers `1..4`, for codes that read and overwrite
  scratch space (`.left` and `.pair .succ .right`);
* non-termination via `compile_correct` on a diverging `rfind'` code with nonzero scratch;
* canonical trailing-zero normalization of `State.ofList`;
* ordinary-import access to `IsQuine` and `exists_quine_ge`.
-/

public section

namespace CslibFrontierTests.Languages.Imp.Compiler

open Cslib.Languages.Imp

/-- State storing `x` in register `0` and nonzero integers in scratch registers `1..4`. -/
def dirtyState (x : ℕ) : State :=
  State.ofList [(x : ℤ), 17, -4, 99, -12]

private theorem dirtyState_get_zero (x : ℕ) : (dirtyState x).get 0 = (x : ℤ) := by
  simp [dirtyState]

/-- Verify that `dirtyState` genuinely populates scratch registers `1..4` with nonzero values. -/
example (x : ℕ) :
    (dirtyState x).get 1 = 17 ∧ (dirtyState x).get 2 = -4 ∧
    (dirtyState x).get 3 = 99 ∧ (dirtyState x).get 4 = -12 := by
  simp [dirtyState]

/-- Full biconditional `compile_correct` contract for `.left` on a dirty-scratch state: `.left`
invokes `stmtUnpair 0 1 2 3`, overwriting registers `1..3`, and terminates with `y` in register `0`
iff `y = a`. -/
example (a b y : ℕ) :
    (∃ π, EvalStmt (compile .left) (dirtyState (Nat.pair a b)) π ∧ π.get 0 = y) ↔ y = a := by
  have h := compile_correct .left (dirtyState (Nat.pair a b)) (Nat.pair a b)
    (dirtyState_get_zero _)
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := h.2 π hπ
    simp only [Nat.Partrec.Code.eval, PFun.coe_val, Part.mem_some_iff, Nat.unpair_pair] at hy'
    omega
  · rintro rfl
    exact h.1 y (by simp [Nat.Partrec.Code.eval])

/-- Exact `compile_correct` contract for `.pair .succ .right` on a dirty-scratch state, exercising
`shiftStmt`, `stmtUnpair`, and `stmtPair` together with nonzero scratch registers `1..4`. -/
example (a b y : ℕ) :
    let x := Nat.pair a b
    (∃ π, EvalStmt (compile (.pair .succ .right)) (dirtyState x) π ∧ π.get 0 = y) ↔
      y = Nat.pair (x + 1) b := by
  intro x
  have h := compile_correct (.pair .succ .right) (dirtyState x) x (dirtyState_get_zero x)
  have heval : Nat.pair (x + 1) b ∈ (Nat.Partrec.Code.pair .succ .right).eval x := by
    simp [Nat.Partrec.Code.eval, Seq.seq, Functor.map, x]
  constructor
  · rintro ⟨π, hπ, hπ0⟩
    obtain ⟨y', hy', hy'0⟩ := h.2 π hπ
    have hEq : y' = Nat.pair (x + 1) b := Part.mem_unique hy' heval
    omega
  · rintro rfl
    exact h.1 _ heval

/-- Diverging code `.rfind' (.comp .succ .zero)` fails to halt on any dirty-scratch state. -/
example (x : ℕ) :
    ¬ ∃ π, EvalStmt (compile (.rfind' (.comp .succ .zero))) (dirtyState x) π := by
  rintro ⟨π, hπ⟩
  obtain ⟨y, hy, -⟩ :=
    (compile_correct (.rfind' (.comp .succ .zero)) (dirtyState x) x (dirtyState_get_zero x)).2 π hπ
  simp only [Nat.Partrec.Code.eval, Nat.unpaired, Part.mem_map_iff, Functor.map] at hy
  obtain ⟨d, hd, -⟩ := hy
  obtain ⟨hzero, -⟩ := Nat.mem_rfind.1 hd
  obtain ⟨r, hr, hr0⟩ := (Part.mem_map_iff _).1 hzero
  obtain ⟨k, hk, hk'⟩ := Part.mem_bind_iff.1 hr
  simp [pure, PFun.pure] at hk hk' hr0
  omega

/-- Canonical trailing-zero normalization equates zero-padded lists with `State.init` and
`State.empty`. -/
example : State.ofList [5, 0, 0] = State.init 5 ∧ State.ofList [0, 0] = State.empty := by
  constructor <;> apply State.ext_get <;> intro v <;>
    rcases v with _ | _ | _ | _ <;> simp [State.init, State.get_set_ne]

/-- Ordinary-import client for `exists_quine_ge` unfolding `@[expose] def IsQuine` on a dirty
initial state. -/
example (m x : ℕ) :
    ∃ q : Stmt, m ≤ Encodable.encode q ∧
      ∃ π : State, EvalStmt q (dirtyState x) π ∧ π.get 0 = Encodable.encode q := by
  obtain ⟨q, hq, hm⟩ := exists_quine_ge m
  exact ⟨q, hm, hq (dirtyState x)⟩

end CslibFrontierTests.Languages.Imp.Compiler

namespace CslibFrontierTests.Languages.Imp.Hoare

open Cslib.Languages.Imp
open scoped Cslib.Languages.Imp

/-- Decrement loop: `while 0 < x_v do x_v := x_v - 1`. -/
private def decLoop (v : ℕ) : Stmt :=
  .whileDo (.lt .zero (.var v)) (.assign v (.sub (.var v) .one))

/-- Syntactic Hoare derivation showing `decLoop v` reduces any nonnegative register `v` to `0`
while preserving every distinct register `w`. -/
private theorem hoare_decLoop {v w : ℕ} (hw : w ≠ v) (z : ℤ) :
    Hoare (fun σ => 0 ≤ σ.get v ∧ σ.get w = z) (decLoop v)
      (fun τ => τ.get v = 0 ∧ τ.get w = z) := by
  refine Hoare.consequence_post (Hoare.whileDo ?_) ?_
  · refine Hoare.consequence_pre (fun σ ⟨⟨hv, hwz⟩, hb⟩ => ?_)
      (Hoare.assign v (.sub (.var v) .one) _)
    simp only [evalBExp, evalAExp] at hb
    have hlt := of_decide_eq_true hb
    simp only [evalAExp, State.get_set_self, State.get_set_ne _ hw]
    exact ⟨by omega, hwz⟩
  · intro τ ⟨⟨hv, hwz⟩, hb⟩
    simp only [evalBExp, evalAExp] at hb
    have hnot := of_decide_eq_false hb
    exact ⟨by omega, hwz⟩

/-- `hoare_decLoop` transports directly to both `EvalStmt` and every terminating `execStmt` run. -/
example {v w : ℕ} (hw : w ≠ v) (z : ℤ) {σ τ : State} (hP : 0 ≤ σ.get v ∧ σ.get w = z) :
    (EvalStmt (decLoop v) σ τ → τ.get v = 0 ∧ τ.get w = z) ∧
    (∀ fuel, execStmt fuel (decLoop v) σ = some τ → τ.get v = 0 ∧ τ.get w = z) :=
  ⟨fun heval => (hoare_decLoop hw z).sound σ τ hP heval,
   fun _ he => (hoare_decLoop hw z).execStmt hP he⟩

/-- Concrete fuel boundary: `decLoop 0` runs out of fuel at `fuel = 2` on `[2, 7]`. -/
example : execStmt 2 (decLoop 0) (State.ofList [2, 7]) = none := by
  simp [decLoop, execStmt]

/-- Concrete fuel boundary: `decLoop 0` terminates at `fuel = 3` on `[2, 7]`, reaching `x₀ = 0`
while preserving `x₁ = 7`. -/
example :
    ∃ τ, execStmt 3 (decLoop 0) (State.ofList [2, 7]) = some τ ∧
      τ.get 0 = 0 ∧ τ.get 1 = 7 := by
  refine ⟨(State.ofList [2, 7]).set 0 0, ?_, by simp, by simp⟩
  simp [decLoop, execStmt]

/-- Running out of fuel at `fuel = 2` does not witness divergence: `{x₀ = 2} decLoop 0 {False}`
is not derivable because the loop terminates at `fuel = 3`. -/
example : ¬ Hoare (fun σ => σ.get 0 = 2) (decLoop 0) (fun _ => False) := by
  intro h
  have h3 : execStmt 3 (decLoop 0) (State.ofList [2, 7]) =
      some ((State.ofList [2, 7]).set 0 0) := by
    simp [decLoop, execStmt]
  exact h.execStmt (by simp) h3

/-- Non-terminating loop: `while true do noop`. -/
private def whileTrueNoop : Stmt :=
  .whileDo .tt .noop

/-- Under partial correctness, the diverging loop `whileTrueNoop` syntactically derives the
`False` postcondition from `True`. -/
private theorem hoare_whileTrueNoop :
    Hoare (fun _ => True) whileTrueNoop (fun _ => False) := by
  refine Hoare.consequence_post (Hoare.whileDo ?_) ?_
  · exact Hoare.consequence_pre (fun _ _ => trivial) (Hoare.noop _)
  · intro _ ⟨_, hb⟩
    cases hb

/-- `hoare_whileTrueNoop` witnesses divergence under both `EvalStmt` and all fuel values of
`execStmt`. -/
example (fuel : ℕ) (σ τ : State) :
    ¬ EvalStmt whileTrueNoop σ τ ∧ execStmt fuel whileTrueNoop σ = none := by
  constructor
  · intro heval
    exact hoare_whileTrueNoop.sound σ τ trivial heval
  · cases he : execStmt fuel whileTrueNoop σ with
    | none => rfl
    | some π => exact False.elim (hoare_whileTrueNoop.execStmt trivial he)

/-- One-armed conditional clamping a negative register up to `0`. -/
private def clampNonneg (v : ℕ) : Stmt :=
  .ifThen (.lt (.var v) .zero) (.assign v .zero)

/-- Syntactic Hoare derivation for the one-armed conditional `clampNonneg`. -/
private theorem hoare_clampNonneg (v : ℕ) :
    Hoare (fun _ => True) (clampNonneg v) (fun τ => 0 ≤ τ.get v) := by
  refine Hoare.ifThen ?_ ?_
  · exact Hoare.consequence_pre (fun σ _ => by simp) (Hoare.assign v .zero _)
  · intro σ _ hb
    simp only [evalBExp, evalAExp] at hb
    have hnot := of_decide_eq_false hb
    omega

/-- Both branches of the one-armed conditional `clampNonneg 0` execute as specified: a negative
state `[-5]` is clamped to `0`, and a nonnegative state `[4]` is left unchanged at `4`. -/
example :
    (∃ τ, execStmt 2 (clampNonneg 0) (State.ofList [-5]) = some τ ∧
      τ.get 0 = 0 ∧ 0 ≤ τ.get 0) ∧
    (∃ τ, execStmt 1 (clampNonneg 0) (State.ofList [4]) = some τ ∧
      τ.get 0 = 4 ∧ 0 ≤ τ.get 0) := by
  constructor
  · have hneg : execStmt 2 (clampNonneg 0) (State.ofList [-5]) =
        some ((State.ofList [-5]).set 0 0) := by
      simp [clampNonneg, execStmt]
    exact ⟨_, hneg, by simp, (hoare_clampNonneg 0).execStmt trivial hneg⟩
  · have hpos : execStmt 1 (clampNonneg 0) (State.ofList [4]) = some (State.ofList [4]) := by
      simp [clampNonneg, execStmt]
    exact ⟨_, hpos, by simp, (hoare_clampNonneg 0).execStmt trivial hpos⟩

/-- Consistency witness: `Hoare` is not vacuous and rejects an invalid assignment triple. -/
example : ¬ Hoare (fun _ => True) (.assign 0 .zero) (fun τ => τ.get 0 = 1) := by
  intro h
  have h1 : (State.empty.set 0 0).get 0 = 1 :=
    h.sound State.empty _ trivial (EvalStmt.assign 0 .zero State.empty)
  simp at h1

/-- Structural `wlp` normalization across the module boundary via `simp` and `scoped grind`. -/
example (σ : State) :
    wlp (.seq (.assign 0 (.add (.var 0) .one)) (.assign 1 (.var 0)))
      (fun τ => τ.get 1 = 5) σ ↔ σ.get 0 = 4 := by
  simp only [wlp_seq, wlp_assign, evalAExp, State.get_set_self]
  omega

/-- `scoped grind` consumes `wlp_ifThen` and `wlp_noop` across the module boundary. -/
example (σ : State) (Q : State → Prop) (h : evalBExp σ .ff = false) :
    wlp (.ifThen .ff .noop) Q σ ↔ Q σ := by
  grind

/-- Semantic completeness and fuel-equivalence witness via `Hoare.complete` and
`hoare_iff_all_execStmt`. -/
example :
    Hoare (fun σ => σ.get 0 = 4)
      (.seq (.assign 0 (.add (.var 0) .one)) (.assign 1 (.var 0)))
      (fun τ => τ.get 1 = 5) := by
  rw [hoare_iff_all_execStmt]
  intro fuel σ τ hP he
  have heval : EvalStmt (.seq (.assign 0 (.add (.var 0) .one)) (.assign 1 (.var 0))) σ τ :=
    evalStmt_iff_exists_execStmt.mpr ⟨fuel, he⟩
  cases heval with
  | seq h₁ h₂ =>
    cases h₁
    cases h₂
    simp [hP]

/-- Direct `Hoare.complete` witness for `Stmt.noop` via `validTriple_iff_imp_wlp` and
`wlp_noop`. -/
example (P : State → Prop) : Hoare P Stmt.noop P := by
  apply Hoare.complete
  rw [validTriple_iff_imp_wlp]
  intro σ hP
  exact (wlp_noop P σ).mpr hP

/-- Fuel-bounded `wlp` witness via `wlp_iff_all_execStmt`: a diverging loop satisfies
`wlp whileTrueNoop Q σ` for every postcondition `Q`. -/
example (Q : State → Prop) (σ : State) : wlp whileTrueNoop Q σ := by
  rw [wlp_iff_all_execStmt]
  intro fuel τ he
  exact False.elim (hoare_whileTrueNoop.execStmt trivial he)

end CslibFrontierTests.Languages.Imp.Hoare
