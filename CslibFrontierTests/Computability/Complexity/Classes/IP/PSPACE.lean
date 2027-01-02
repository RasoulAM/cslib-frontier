/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.IP.AdviceProver
import CslibFrontier.Computability.Complexity.Classes.IP.BestReply
import CslibFrontier.Computability.Complexity.Classes.IP.PSPACE

/-!
# IP = PSPACE and Best-Reply Concrete Witnesses

Consolidated concrete `evalFrom`, `encFrame`/`encEvalState`/`encAliveState`, and `firstArgmax`
tests.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.IP.PSPACE

open Cslib Cslib.Complexity Cslib.Complexity.Interaction Turing Turing.MultiTapeTM

-- `encFrame`, `encEvalState`, and `encAliveState` preserve the exact encoded words of the former
-- tuple encodings.
example (f : GameTree.Frame (List Bool)) :
    encFrame f =
      encProd encBits (encProd encBits (encProd encNat encNat))
        (f.message, f.reply, f.total, f.best) :=
  rfl

example {α : Type} (e : α ↪ List Bool) (s : EvalState α) :
    encEvalState e s =
      encProd e (encProd (encList encFrame) (encSilentOption encNat))
        (s.input, s.stack, s.ret) :=
  rfl

example {k : ℕ} {Control Operation Entry : Type} [Finite Control] [Fintype Operation]
    (e : Entry ↪ List Bool) (s : AliveState k Control Operation Entry) :
    encAliveState e s =
      encProd encFiniteConfig (encProd (encList e) encBool) (s.config, s.rest, s.live) :=
  rfl

/-- The verifier: send `[true]`, then output `[true]` exactly when the reply starts with `false`. -/
private def verifier : MultiTapePTM 0 Bool (Fin 3) Unit where
  initial := 0
  tr state _ _ answer _ :=
    if state = 0 then
      .step { inputTape := 0, workTapes := Fin.elim0, output := none, state := some 1 }
        (fun _ => some true) (fun _ => 0)
    else if state = 1 then .query () 2
    else
      let out := if answer () = some false then some true else none
      .step { inputTape := 0, workTapes := Fin.elim0, output := out, state := none }
        (fun _ => none) (fun _ => 0)

/-- The instances: one point, encoded by the empty word. -/
private def enc : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- The number of coins, rounds and message lengths. -/
private def fuel : Unit → ℕ := fun _ => 3

/-- Once a program has finished after `h`, it follows no longer history. -/
private theorem outcome_append_cons_invalid {F : WordQueryComp Unit Bool} {h : History} {b : Bool}
    (hh : outcome F h = .done b) (x : List Bool × List Bool) (e : History) :
    outcome F (h ++ x :: e) = .invalid := by
  unfold outcome at hh ⊢
  rw [after_append]
  rcases hah : after F h with _ | ⟨c⟩ | ⟨q, next⟩
  · rw [hah] at hh
    cases hh
  · simp only [Option.bind_some]
    rfl
  · rw [hah] at hh
    cases hh

/-- The value of a history after which every program has finished is the number of accepting
programs. -/
private theorem value_succ_of_done {R : Type} [Fintype R] {F : R → WordQueryComp Unit Bool}
    {h : History} (hh : ∀ r, ∃ b, outcome (F r) h = .done b) (L n : ℕ) :
    value F L (n + 1) h = accepted F h := by
  have hz (m : List Bool) (y : List Bool) : value F L n (h ++ [(m, y)]) = 0 := by
    refine Nat.le_zero.mp ((value_le_card n _).trans ?_)
    refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_))
    intro r _
    obtain ⟨b, hb⟩ := hh r
    simpa using outcome_append_cons_invalid hb (m, y) []
  simp [value, hz]

/-- The value of a history that no program follows is `0`. -/
private theorem value_eq_zero_of_invalid {R : Type} [Fintype R] {F : R → WordQueryComp Unit Bool}
    {h : History} (hh : ∀ r, outcome (F r) h = .invalid) (L n : ℕ) : value F L n h = 0 := by
  refine Nat.le_zero.mp ((value_le_card n h).trans (Nat.le_zero.mpr ?_))
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ => by simp [hh r])

/-- The accepting continuation: all `8` coin values accept after the history that answers the
message `[true]` with `[false]`. -/
example : evalFrom enc verifier fuel ((), [([true], [false])]) = 8 := by
  have hdone : ∀ r, outcome (coinFamily verifier 3 [] r) [([true], [false])] = .done true := by
    decide +kernel
  rw [evalFrom_eq]
  change value (coinFamily verifier 3 []) 3 3 _ = 8
  rw [value_succ_of_done fun r => ⟨true, hdone r⟩]
  simp [accepted, hdone]

/-- A history that follows the verifier but replies with `[true]` rejects every coin value. -/
example : evalFrom enc verifier fuel ((), [([true], [true])]) = 0 := by
  have hdone : ∀ r, outcome (coinFamily verifier 3 [] r) [([true], [true])] = .done false := by
    decide +kernel
  rw [evalFrom_eq]
  change value (coinFamily verifier 3 []) 3 3 _ = 0
  rw [value_succ_of_done fun r => ⟨false, hdone r⟩]
  simp [accepted, hdone]

/-- A history recording another message than the one the verifier sends: the shifted programs
reject, although the reply `[false]` would be accepted after the message `[true]`. -/
example : evalFrom enc verifier fuel ((), [([false], [false])]) = 0 := by
  have hinv : ∀ r, outcome (coinFamily verifier 3 [] r) [([false], [false])] = .invalid := by
    decide +kernel
  rw [evalFrom_eq]
  exact value_eq_zero_of_invalid hinv 3 3

/-- Ordinary-import callers can rewrite sums and cardinalities over `BitString.shortWords L` using
`image_decodeWord_iterate_firstCode` and `injOn_decodeWord_iterate_firstCode` (checked concretely
at `L = 1`). -/
example (L : ℕ) (f : List Bool → ℕ) :
    (∑ w ∈ BitString.shortWords L, f w =
      ∑ i ∈ Finset.range (codeCount L),
        f (BitString.decodeWord (Cslib.BitString.increment^[i] (firstCode L)))) ∧
      (BitString.shortWords L).card = codeCount L := by
  refine ⟨?_, ?_⟩
  · rw [← image_decodeWord_iterate_firstCode (L := L),
      Finset.sum_image injOn_decodeWord_iterate_firstCode]
  · rw [← image_decodeWord_iterate_firstCode (L := L),
      Finset.card_image_of_injOn injOn_decodeWord_iterate_firstCode, Finset.card_range]

example :
    (∑ w ∈ BitString.shortWords 1, (w.length + 1) = 5) ∧ (BitString.shortWords 1).card = 3 := by
  rw [← image_decodeWord_iterate_firstCode (L := 1),
    Finset.sum_image injOn_decodeWord_iterate_firstCode,
    Finset.card_image_of_injOn injOn_decodeWord_iterate_firstCode, Finset.card_range]
  decide

end CslibFrontierTests.Computability.Complexity.Classes.IP.PSPACE

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.BestReply

open Cslib.Complexity Cslib.Complexity.Interaction Cslib.Probability Turing.MultiTapeTM

/-! ### The first maximizer -/

/-- The first of two equal maxima wins: `[3, 5, 5, 1]` is maximal at index `1`, with value `5`. -/
example : firstArgmax (fun i => [3, 5, 5, 1].getD i 0) 4 = (1, 5) := by decide

/-- A later strict improvement replaces an earlier maximum. -/
example : firstArgmax (fun i => [3, 5, 5, 1, 7].getD i 0) 5 = (4, 7) := by decide

/-- The empty range gives `(0, 0)`, and a constant function is maximal at its first point. -/
example : firstArgmax (fun _ => 2) 0 = (0, 0) ∧ firstArgmax (fun _ => 2) 3 = (0, 2) := by decide

/-- The maximum of `[3, 5, 5, 1]` is that of `Finset.sup`. -/
example : (Finset.range 4).sup (fun i => [3, 5, 5, 1].getD i 0) = 5 := by
  rw [← firstArgmax_snd]
  decide

/-! ### A prover computable from advice: nonvacuity of `mem_MA_of_adviceProver` -/

/-- The verifier `pure a` accepts exactly `true`, whatever the prover answers. -/
private theorem acceptProb_pure_bool (a : Bool) (P : Prover Unit) :
    acceptProb (pure a : FunctionOracleComp Unit Bool) P = if a then 1 else 0 := by
  cases a
  · exact acceptProb_eq_zero P (by simp)
  · simp [acceptProb]

/-- **Every hypothesis of `mem_MA_of_adviceProver` holds** for `A = {true}`, the verifier
`pure a`, the constant prover `G = []` with empty advice, and `ℓ = ρ = 0`. -/
example : ({true} : Set Bool) ∈ MA encBool := by
  refine mem_MA_of_adviceProver (verifier := fun a => pure a) (G := fun _ => [])
    (ComputableInPolyTime.id'.isOraclePPTOn) ?_ (ComputableInPolyTime.const []) 0 0 ?_
  · intro a ha P
    obtain rfl : a = false := by simpa using ha
    simp [acceptProb_pure_bool]
  · intro a ha
    obtain rfl : a = true := ha
    refine ⟨[], by simp, by simp, ?_⟩
    simp only [acceptProb_pure_bool, ite_true]
    exact ENNReal.div_le_of_le_mul (by norm_num)

end CslibFrontierTests.Computability.Complexity.Classes.IP.BestReply
