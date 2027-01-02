/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Tableau.Decoder.Assembly
import CslibFrontier.Computability.Circuit.Boolean.Tableau.GuessHorizon
import CslibFrontier.Computability.Complexity.Classes.Alternation.AcceptingSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Palindrome

/-! Tests for succinct tableau formulas, the field-stage decoder, local value-game encodings and
acceptance, and word-game potential bounds. -/

set_option linter.privateModule false

namespace CslibFrontierTests.Tableau

section Decoder

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Tableau
open Cslib.Circuits.Boolean.Tableau.Decoder

private def gates : List (Op × List ℕ) := fieldGates 1 2 1 [true, false] 1 1
private def wire (idx w : ℕ) : Bool :=
  evalOutput (List.ofFn fun i : Fin 8 => idx.testBit i) gates w

example : gates.length = 75 ∧
    wire 64 37 = true ∧ wire 32 37 = false ∧ wire 96 37 = true ∧
    wire 64 18 = true ∧ wire 32 18 = false ∧
    wire 16 (18 + 11 * 4 + 3) = true ∧ wire 32 (18 + 11 * 4 + 3) = false ∧
    wire 5 82 = true ∧ wire 19 82 = false := by decide

example : (List.range 83).all (fun w => wire 100 w == fieldVal 1 2 1 [true, false] 1 1 100 w) := by
  decide

example : (List.range 83).all (fun w => wire 211 w == fieldVal 1 2 1 [true, false] 1 1 211 w) := by
  decide

private def halt : Turing.MultiTapeTM 0 Bool Unit :=
  Turing.MultiTapeTM.ofTr () fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some true, state := none }

example : ∃ c : Circuit signature (clauseBits 0 Unit 2) (3 * (labelBits 0 Unit 2 + 1)),
    List.ofFn (c.eval interpretation fun i => (4 : ℕ).testBit i) =
      [(1, true), (1, true), (1, true)].flatMap (litBits (labelBits 0 Unit 2)) ∧
    List.ofFn (c.eval interpretation fun i => (20 : ℕ).testBit i) =
      [(5, false), (5, false), (5, false)].flatMap (litBits (labelBits 0 Unit 2)) ∧
    List.ofFn (c.eval interpretation fun i => (12 : ℕ).testBit i) =
      (unitClause (outLabel 0 Unit 2, true)).flatMap (litBits (labelBits 0 Unit 2)) := by
  obtain ⟨c, -, -, hc⟩ := exists_decoder halt [true, false] (n := 2) (T := 2) (by norm_num)
    (by norm_num)
  have hbits : 2 ^ 5 ≤ 2 ^ clauseBits 0 Unit 2 := Nat.pow_le_pow_right (by norm_num) (by
    have := one_le_slotBits (k := 0) (State := Unit)
    simp only [clauseBits]; omega)
  refine ⟨c, ?_, ?_, ?_⟩ <;> rw [hc _ (by omega)] <;>
    simp [clauseAt, clauseOf, unitClause, inputLabel]

end Decoder

section LocalValueGame

open Cslib Cslib.Circuits.Boolean.Tableau Cslib.Circuits.Boolean.Tableau.ValueGame
open Turing Turing.MultiTapeTM Turing.MultiTapeATM.WordGame

-- `encLocalClaim` preserves the exact encoded words of the former right-nested tuple encoding.
example (n T w : ℕ) (v : Bool) :
    encLocalClaim ⟨n, T, w, v⟩ =
      encProd encNat (encProd encNat (encProd encNat encBool)) (n, T, w, v) := rfl

example : encLocal (List.replicate 1000 true) ⟨List.replicate 1000 true, 4, 7, true⟩ =
      encLocal (List.replicate 1000 false) ⟨List.replicate 1000 false, 4, 7, true⟩ ∧
    (encLocal [true] ⟨[false], 0, 0, true⟩).head? = some true ∧
    (encLocal [true] ⟨[true], 0, 0, true⟩).head? = some false := by
  refine ⟨by simp only [encLocal_self, List.length_replicate], ?_⟩
  rw [encLocal_of_ne (by decide), encLocal_self]
  exact ⟨rfl, rfl⟩

example {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (x : List Bool) (T i : ℕ) (hi : i < x.length) :
    Wins (update tm (encLocal x)) (localPosition tm (⟨x.length, T, i, x[i]⟩, x[i]?)) ∧
      ¬ Wins (update tm (encLocal x)) (localPosition tm (⟨x.length, T, i, !x[i]⟩, x[i]?)) := by
  have hw : i < x.length + numGates k State T := by omega
  have h₁ := position_encLocal (tm := tm) (c := ⟨x, T, i, x[i]⟩) rfl
  have h₂ := position_encLocal (tm := tm) (c := ⟨x, T, i, !x[i]⟩) rfl
  simp only [Claim.toLocal_mk] at h₁ h₂
  rw [← h₁, ← h₂, wins_position_iff x T i hw, wins_position_iff x T i hw, val_input tm hi]
  simp

example {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (x : List Bool) (T w : ℕ) (v : Bool)
    (hw : w < x.length + numGates k State T) :
    let lc₀ : LocalClaim := ⟨x.length, T, w, v⟩
    let M := localMachine tm lc₀
    (∀ choices : List Bool, w < choices.length → M.halted (M.run x choices) = true) ∧
      (∃ c, ∀ choices : List Bool,
        (encLocalState (M.run x choices)).length ≤
          8 * Nat.size x.length + 12 * Nat.size T + c) := by
  intro lc₀ M
  refine ⟨fun choices hlen => ?_, ?_⟩
  · change M.halted (M.replay x choices M.init) = true
    rw [localMachine_init]
    exact halted_replay_localMachine (tm := tm) lc₀ hw choices hlen
  · obtain ⟨c, hc⟩ := exists_length_le_of_replay_localMachine (tm := tm)
    refine ⟨c, fun choices => ?_⟩
    change (encLocalState (M.replay x choices M.init)).length ≤ _
    rw [localMachine_init]
    exact hc lc₀ x T w v choices hw

end LocalValueGame

section GuessHorizon

open Cslib.Circuits.Boolean.Tableau.ValueGame Cslib.Complexity Turing.MultiTapeTM

example : (horizonMachine palindromeDecider).AcceptsFrom
    [] (horizonStart ([] : List Bool).length) :=
  (accepts_horizonMachine_iff (computesInTimeAndSpace_palindromeDecider [])).mpr
    (decide_eq_true List.Palindrome.nil)

example : ¬ (horizonMachine palindromeDecider).AcceptsFrom
    [true, false] (horizonStart ([true, false] : List Bool).length) := by
  intro h
  have hv := (accepts_horizonMachine_iff
    (computesInTimeAndSpace_palindromeDecider [true, false])).mp h
  exact (by decide : ([true, false] : List Bool).reverse ≠ [true, false])
    (List.Palindrome.iff_reverse_eq.mp (of_decide_eq_true hv))

example : {x : List Bool | x.Palindrome} ∈
    AcceptingTreeASPACE (Function.Embedding.refl _) (fun n => Nat.size n + 1) :=
  DTIME_subset_acceptingTreeASPACE id (fun _ => le_rfl) <|
    mem_DTIME_iff_exists_space.mpr
      ⟨3, 3, fun n => 3 * n + 4, decidableInTimeAndSpace_palindrome⟩

end GuessHorizon

section Succinct

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Turing Turing.MultiTapeTM

private def emitLoop : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun q _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := if q then none else some true,
      state := some true }

private def silent : MultiTapeTM 0 Bool Bool :=
  MultiTapeTM.ofTr false fun _ _ _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := none, state := some false }

example :
    Fintype.card (MultiTapeTM.Situation 2 Bool) = 54 ∧
    (MultiTapeTM.Feature.sit ⟨false, some true, fun _ => none⟩).Holds
      (Cfg.init (k := 2) false [true]) ∧
    ¬ (MultiTapeTM.Feature.sit ⟨false, some false, fun _ => none⟩).Holds
      (Cfg.init (k := 2) false [true]) ∧
    ((Cfg.init (k := 2) false [true]).situation false ==
      ⟨false, some true, fun _ => none⟩) = true ∧
    ((Cfg.init (k := 2) false [true]).situation false ==
      ⟨false, some true, fun i => if i = 0 then some true else none⟩) = false := by
  decide

example (b : Bool) : (Tableau.succinctCNF emitLoop [b] 1 1).Satisfiable ∧
    ¬ (Tableau.succinctCNF silent [] 1 1).Satisfiable := by
  refine ⟨(Tableau.satisfiable_succinctCNF_iff emitLoop (by norm_num) (by simp)).2
    ⟨[b], rfl, List.prefix_refl _, ?_⟩, ?_⟩
  · have hout : (emitLoop.runFrom (emitLoop.initCfg [b]) 1).output = [true] := by
      change (emitLoop.step (emitLoop.initCfg [b])).output = _
      rw [MultiTapeTM.step_of_state (q := false) rfl]
      simp [emitLoop, Action.apply]
    rw [hout]; rfl
  · rw [Tableau.satisfiable_succinctCNF_iff silent (by norm_num) (by simp)]
    rintro ⟨y, -, -, h⟩
    have hout : (silent.runFrom (silent.initCfg y) 1).output = [] := by
      change (silent.step (silent.initCfg y)).output = _
      rw [MultiTapeTM.step_of_state (q := false) rfl]
      simp [silent, Action.apply]
    rw [hout] at h
    exact absurd h (by decide)

end Succinct

section WordGamePotential

open Turing Turing.MultiTapeTM Turing.MultiTapeATM Turing.MultiTapeATM.WordGame

private def prepare (u : Bool) : MultiTapeTM 1 Bool (Fin 3) :=
  .ofTr 0 fun q _ _ => match q.val with
    | 0 => ⟨0, fun _ => (some (some u), 1), none, some 1⟩
    | 1 => ⟨0, fun _ => (some (some false), -1), none, some 2⟩
    | _ => ⟨0, fun _ => (none, 0), none, none⟩

private def eraseSecond : MultiTapeTM 1 Bool (Fin 4) :=
  .ofTr 0 fun q _ work => match q.val with
    | 0 => ⟨0, fun _ => (none, 1), none, some 1⟩
    | 1 => ⟨0, fun _ => (some none, -1), none, some (if work 0 = some true then 2 else 3)⟩
    | 2 => ⟨0, fun _ => (none, 0), none, some 3⟩
    | _ => ⟨0, fun _ => (none, 0), none, none⟩

example (u : Bool) : (wordGame (prepare u) eraseSecond 0).toPTM.toNTM.RunsInTime [] 12 := by
  have hprep : (prepare u).runFrom (Cfg.init (prepare u).q₀ []) 3 =
      wordsCfg [] none (Function.update (fun _ => []) 0 [u, false]) [] := by
    have hsingle : tapeOfList [u] = Function.update (fun _ => none) 0 (some u) := by
      simpa using tapeOfList_append_single ([] : List Bool) u
    have hpair : tapeOfList [u, false] = Function.update (tapeOfList [u]) 1 (some false) :=
      tapeOfList_append_single [u] false
    simp [MultiTapeTM.runFrom, Function.iterate_succ_apply', MultiTapeTM.step_of_state,
      MultiTapeTM.tr_ofTr, prepare, Action.apply, Cfg.init, wordsCfg, hpair, hsingle, funext_iff]
  apply runsInTime_wordGame_of_potential (U := List.take 1)
    (fun w => if 2 ≤ w.length then 7 else 0) hprep
  intro v x r h b
  have hshape : ∀ {w}, Reach (List.take 1) [u, false] w → w = [u, false] ∨ w = [u] := by
    intro w hr
    induction hr with
    | start => exact Or.inl rfl
    | @move v' x' r' b' _ ih =>
      rcases ih with h1 | h1
      · cases h1
        exact Or.inr rfl
      · simp at h1
  rcases hshape h with h | h
  · cases h
    refine ⟨if b then 4 else 3, ?_, by cases b <;> simp⟩
    have hpair : tapeOfList [u, b] = Function.update (tapeOfList [u]) 1 (some b) :=
      tapeOfList_append_single [u] b
    have herase : Function.update (tapeOfList [u, b]) 1 none = tapeOfList [u] := by
      rw [hpair, Function.update_idem]; exact Function.update_eq_self_iff.mpr rfl
    have hread : tapeOfList [u, b] (1 : ℤ) = some b := rfl
    cases b <;>
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply', MultiTapeTM.step_of_state,
        MultiTapeTM.tr_ofTr, eraseSecond, Action.apply, Cfg.workTapeSymbols, wordsCfg,
        hread, herase, funext_iff]
  · simp at h

example (w : List Bool) : Ends List.tail w.length w ∧ Ends id 0 [true] ∧
    ¬ ∃ φ : List Bool → ℕ, ∀ b : Bool, 3 + φ (id [false, b]) ≤ φ [false, false] := by
  refine ⟨Ends.of_potential List.length fun _ _ _ _ _ => by simp,
    Ends.of_potential (fun _ => 0) fun _ _ _ h _ =>
      ((show Ends id 0 [true] from trivial).of_reach h).elim, ?_⟩
  rintro ⟨φ, h⟩; have := h false; simp only [id] at this; omega

end WordGamePotential

end CslibFrontierTests.Tableau
