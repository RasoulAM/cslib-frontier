/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Tactic.PolyTime

/-!
# Oracles given as finite lists

A computation in polynomial time relative to an oracle language `S` asks only words no longer
than its clock, a polynomial `q` in the encoded input length. So any finite list `ℓ` of words
that agrees with `S` on the words of length at most `q n` can replace the oracle, and the run
against `ℓ` is polynomial-time in the input and `ℓ` together
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle`). This is how a sparse oracle
is replaced by advice, or by a guessed list of its short members.

The proof replays the computation, as a fixed finite machine under a polynomial clock
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_replayOutput`), from its
instruction-indexed transcript of oracle replies, using list membership to answer requests
(`Turing.MultiTapePTM.computableInPolyTime_oracleReplies`).
Oracles that agree on the words no longer than the clock give the same transcript
(`Turing.MultiTapePTM.oracleReplies_congr`).

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle`,
  `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle_bool`: polynomial time
  relative to `S` is polynomial time with a list that agrees with `S` on short words.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 3.4.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α β : Type} {S : Set (List Bool)} {input : α ↪ List Bool}

open Classical in
/-- **A finite list can replace the oracle.** If `f` is computable in polynomial time relative to
`S`, there are a polynomial `q` and a function `F`, polynomial-time in an instance and a list of
words together, such that `F (a, ℓ)` is the encoded result `output (f a)` whenever `ℓ` agrees with
`S` on every word of length at most `q (input a).length`. -/
theorem ComputableInPolyTimeWithOracle.exists_listOracle {f : α → β} {output : β ↪ List Bool}
    (hf : ComputableInPolyTimeWithOracle S f input output) :
    ∃ (F : α × List (List Bool) → List Bool) (q : Polynomial ℕ),
      ComputableInPolyTime F (encProd input (encList encBits)) encBits ∧
        ∀ a ℓ, (∀ w : List Bool, w.length ≤ q.eval (input a).length → (w ∈ ℓ ↔ w ∈ S)) →
          F (a, ℓ) = output (f a) := by
  obtain ⟨k, m, machine, q, hrun⟩ := hf.exists_replayOutput
  let T : α → ℕ := fun a => q.eval (input a).length
  have hinput' : ComputableInPolyTime (fun x : α × List (List Bool) => input x.1)
      (encProd input (encList encBits)) encBits :=
    (ComputableInPolyTime.fst input (encList encBits)).of_enc_eq fun _ => rfl
  have hreply : ComputableInPolyTime
      (fun p : (α × List (List Bool)) × List Bool => decide (p.2 ∈ p.1.2))
      (encProd (encProd input (encList encBits)) encBits) encBool :=
    .decide_mem (by polytime) (by polytime)
  have htranscript := machine.computableInPolyTime_oracleReplies (g := fun x w => decide (w ∈ x.2))
    (T := fun x => T x.1) hreply hinput' (by polytime [T])
  refine ⟨_, q, machine.computableInPolyTime_replayOutput.comp (hinput'.prod htranscript),
    fun a ℓ hℓ => ?_⟩
  change machine.replayOutput (input a) (machine.oracleReplies (fun w => decide (w ∈ ℓ)) (T a)
    (input a)) = output (f a)
  rw [machine.oracleReplies_congr (g' := fun w => decide (w ∈ S)) _
    fun w hw => decide_eq_decide.mpr (hℓ w hw.le)]
  exact hrun a

/-- **A finite list can replace the oracle of a decision**: the Boolean form of
`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle`. -/
theorem ComputableInPolyTimeWithOracle.exists_listOracle_bool {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle S f input encBool) :
    ∃ (F : α × List (List Bool) → Bool) (q : Polynomial ℕ),
      ComputableInPolyTime F (encProd input (encList encBits)) encBool ∧
        ∀ a ℓ, (∀ w : List Bool, w.length ≤ q.eval (input a).length → (w ∈ ℓ ↔ w ∈ S)) →
          F (a, ℓ) = f a := by
  obtain ⟨F, q, hF, hFS⟩ := hf.exists_listOracle
  refine ⟨fun x => decide (F x = [true]), q,
    ComputableInPolyTime.decide_eq' hF (ComputableInPolyTime.const [true]), fun a ℓ hℓ => ?_⟩
  cases hb : f a <;> simp [hFS a ℓ hℓ, hb, encBool_apply]

end Cslib.Complexity
