/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Tactic.PolyTime

/-!
# Replaying a list oracle

The instruction-indexed transcript of oracle replies (`Turing.MultiTapePTM.oracleReplies`) of a
coin-fixed run depends only on replies to requests visited in that run
(`Turing.MultiTapePTM.oracleReplies_congr_of_visited`). Since the pending request of the instruction
at index `i` has at most `i` symbols (`Turing.MultiTapePTM.length_pendingRequest_replayPrefix_le`),
agreement on words shorter than the clock also suffices (`Turing.MultiTapePTM.oracleReplies_congr`).

In particular, the polynomial-time transcript certificate
(`Turing.MultiTapePTM.computableInPolyTime_oracleReplies`) applies when the oracle answers
by testing list membership. A finite list agreeing with an oracle language on short words
can therefore replace it
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle`).

## Main results

* `Turing.MultiTapePTM.oracleReplies_congr_of_visited`: agreement on the requests made against
  the first oracle suffices to preserve the transcript.
* `Turing.MultiTapePTM.oracleReplies_congr`: transcripts depend only on the replies to words
  shorter than the clock.
* `Turing.MultiTapePTM.oracleReplies_succ`: a transcript one instruction longer extends the
  shorter one by the reply at its last instruction.
* `Turing.MultiTapePTM.computableInPolyTime_oracleReplies`: the transcript against an oracle that
  is itself polynomial-time computable is polynomial-time computable, uniformly in a parameter on
  which the oracle and the clock may depend.
* `Turing.MultiTapePTM.computableInPolyTime_replayAccept`: replay under the same conditions and
  test whether the output is `[true]`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 3.4.
-/

public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine MultiTapeTM

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  (machine : MultiTapePTM k Bool Control Operation)

/-- Two oracles give the same canonical transcript if they agree at each query instruction visited
in the run against `g`. Non-query instructions have `false` padding under both oracles. -/
theorem oracleReplies_congr_of_visited {g g' : List Bool → Bool} {fuel : ℕ} (input : List Bool)
    (h : ∀ i < fuel,
      let cfg := machine.replayPrefix input (machine.oracleReplies g fuel input) i
      (machine.pendingQuery cfg).isSome = true →
        g (machine.pendingRequest cfg) = g' (machine.pendingRequest cfg)) :
    machine.oracleReplies g fuel input = machine.oracleReplies g' fuel input := by
  let t := machine.oracleReplies g fuel input
  have hlen : t.length = fuel := machine.length_oracleReplies g fuel input
  change t = machine.oracleReplies g' fuel input
  rw [← hlen]
  refine (machine.eq_oracleReplies_iff g' input t).2 fun i hi => ?_
  let cfg := machine.replayPrefix input t i
  let q := machine.pendingRequest cfg
  change t.getD i false = if (machine.pendingQuery cfg).isSome then g' q else false
  calc
    t.getD i false = (if (machine.pendingQuery cfg).isSome then g q else false) :=
      machine.getD_oracleReplies g fuel input i (hlen ▸ hi)
    _ = _ := by
      by_cases hq : (machine.pendingQuery cfg).isSome = true
      · simp only [ite_eq_left hq]
        exact h i (hlen ▸ hi) hq
      · simp only [ite_eq_right hq]

/-- **Transcripts depend only on short replies.** Oracles that agree on every word of length less
than the clock give the same transcript: the request pending before instruction `i` has at most
`i` symbols. -/
theorem oracleReplies_congr {g g' : List Bool → Bool} {fuel : ℕ} (input : List Bool)
    (h : ∀ w : List Bool, w.length < fuel → g w = g' w) :
    machine.oracleReplies g fuel input = machine.oracleReplies g' fuel input := by
  exact machine.oracleReplies_congr_of_visited input fun i hi _ =>
    h _ (lt_of_le_of_lt ((machine.length_pendingRequest_replayPrefix_le
      input (machine.oracleReplies g fuel input) i).trans (Nat.min_le_left _ _)) hi)

/-- A canonical transcript one instruction longer extends the shorter one by the reply at its
last instruction. -/
theorem oracleReplies_succ (g : List Bool → Bool) (fuel : ℕ) (input : List Bool) :
    machine.oracleReplies g (fuel + 1) input = machine.oracleReplies g fuel input ++
      [let cfg := machine.replayConfig input (machine.oracleReplies g fuel input)
       if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false] := by
  have hlen := machine.length_oracleReplies g (fuel + 1) input
  have htake : (machine.oracleReplies g (fuel + 1) input).take fuel =
      machine.oracleReplies g fuel input := by
    unfold oracleReplies
    rw [take_oracleRepliesFrom, Nat.min_eq_left (Nat.le_succ fuel)]
  have hbit := machine.getD_oracleReplies g (fuel + 1) input fuel (Nat.lt_succ_self fuel)
  rw [List.getD_eq_getElem _ _ (by omega), replayPrefix, htake] at hbit
  rw [← List.take_of_length_le (l := machine.oracleReplies g (fuel + 1) input) hlen.le,
    List.take_succ_eq_append_getElem (by omega), htake, hbit]

section PolyTime

variable [Finite Control] [Finite Operation]

/-- **The canonical transcript against a polynomial-time oracle is polynomial-time computable**,
uniformly in a parameter `a` the oracle `g a` and the clock `T a` may depend on. -/
theorem computableInPolyTime_oracleReplies {α : Type} {enc : α ↪ List Bool}
    {g : α → List Bool → Bool} {T : α → ℕ} {input : α → List Bool}
    (hg : ComputableInPolyTime (fun p : α × List Bool => g p.1 p.2) (encProd enc encBits) encBool)
    (hin : ComputableInPolyTime input enc encBits) (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun a => machine.oracleReplies (g a) (T a) (input a)) enc encBits := by
  let _ := Fintype.ofFinite Operation
  have _ := machine.pendingQuery_pt
  have _ := machine.pendingRequest_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Operation × Control)) (encFinite _) encBool :=
    .of_finite _
  have hstep : ComputableInPolyTime
      (fun p : α × List Bool => p.2 ++ [if (machine.pendingQuery
          (machine.replayConfig (input p.1) p.2)).isSome then
        g p.1 (machine.pendingRequest (machine.replayConfig (input p.1) p.2)) else false])
      (encProd enc encBits) encBits := by
    have := hg
    have := hin
    polytime
  have hit := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := fun a s => s ++ [if (machine.pendingQuery (machine.replayConfig (input a) s)).isSome
      then g a (machine.pendingRequest (machine.replayConfig (input a) s)) else false]) hT
    (ComputableInPolyTime.const []) hstep (growth := fun _ => 1)
    ⟨PolyBounded.of_forall_le 1 0 fun _ => by simp, fun a s => by simp⟩
  have heq : ∀ a (n : ℕ),
      (fun s : List Bool => s ++ [if (machine.pendingQuery
          (machine.replayConfig (input a) s)).isSome then
        g a (machine.pendingRequest (machine.replayConfig (input a) s)) else false])^[n] [] =
        machine.oracleReplies (g a) n (input a) := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, machine.oracleReplies_succ]
  simpa only [heq] using hit

/-- Replay against a polynomial-time reply function and check for the one-symbol accepting output,
uniformly in the parameter determining the input, reply function and clock. -/
theorem computableInPolyTime_replayAccept {α : Type} {enc : α ↪ List Bool}
    {g : α → List Bool → Bool} {T : α → ℕ} {input : α → List Bool}
    (hg : ComputableInPolyTime (fun p : α × List Bool => g p.1 p.2) (encProd enc encBits) encBool)
    (hin : ComputableInPolyTime input enc encBits) (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun a =>
      decide (machine.replayOutput (input a) (machine.oracleReplies (g a) (T a) (input a)) =
        [true])) enc encBool :=
  (machine.computableInPolyTime_replayOutput.comp
    (hin.prod (machine.computableInPolyTime_oracleReplies hg hin hT))).decide_eq' (.const [true])

end PolyTime

end Turing.MultiTapePTM
