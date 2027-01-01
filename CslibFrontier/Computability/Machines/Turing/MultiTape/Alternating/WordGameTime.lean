/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Alternating.WordGame
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Foundations.Data.Fin.Embedding

/-!
# Compiling locally computed word games to alternating time

A plain preparation certificate and a plain update certificate (`ComputableInTimeAndSpace`)
compile to one finite multitape alternating machine. The update may be specified only on typed
reachable positions. Its time is charged at each actual position, together with the current
encoded position length and control overhead; because a multi-tape machine emits at most one
symbol per transition, the preparation and update time bounds also dominate the output lengths,
so the scaled potential pays for tidy normalization, copying the current word, writing the
successor, clearing temporary tapes, and alternating dispatch.

A natural-valued potential paying `tF p + (encPos p).length + 1` per reachable move bounds the
total running time along every branch within `c * (tI a + potential a (I a) + 1)` for a uniform
machine-dependent constant `c`. The potential is a proof device; the machine does not compute it.
There is no random-access or free-decoder assumption.

This is a compiler for a local bit-evaluation game, not a contraction construction. In particular,
a polynomial-time certificate for generating an entire arithmetic circuit cannot be substituted
for a small local-decoding cost.

## Main results

* `Turing.MultiTapeATM.exists_wordGame`: one native alternating machine accepts the winning
  positions and obeys the potential time bound, charging preparation and every round update.
-/

public section

namespace Turing.MultiTapeATM

open MultiTapeTM WordGame

/-- Compile a typed word-game preparation and update into one finite native alternating machine.
All time spent on the encoded positions and work-tape management between rounds is charged, up to
a uniform constant `c` depending only on the realizing machines. `hpos` also requires the update
for both possible move bits, including the move not chosen by an existential winning strategy. -/
theorem exists_wordGame {α π : Type} {enc : α ↪ List Bool}
    {encPos : π ↪ List Bool} {I : α → List Bool} {U : List Bool → List Bool}
    {F : π → List Bool} {tI sI : α → ℕ} {tF sF : π → ℕ}
    (hI : ComputableInTimeAndSpace I enc encBits tI sI)
    (hF : ComputableInTimeAndSpace F encPos encBits tF sF)
    (potential : α → List Bool → ℕ)
    (hpos : ∀ a u x r b, Reach U (I a) (u :: x :: r) →
      ∃ p, encPos p = u :: b :: r ∧ F p = U (u :: b :: r) ∧
        tF p + (encPos p).length + 1 + potential a (F p) ≤ potential a (u :: x :: r)) :
    ∃ (c k : ℕ) (State : Type) (_ : Finite State) (atm : MultiTapeATM k Bool State),
      ∀ a, (atm.Accepts (enc a) ↔ Wins U (I a)) ∧
        atm.toPTM.toNTM.RunsInTime (enc a) (c * (tI a + potential a (I a) + 1)) := by
  classical
  obtain ⟨cI, _, kI, SI, _, TI, hTI⟩ := Internal.NormalForm.exactBounds hI
  obtain ⟨cF, _, kF, SF, _, TF, hTF⟩ := Internal.NormalForm.exactBounds hF
  have hlenI (a : α) : (I a).length ≤ tI a := by simpa using hI.length_le a
  have hlenF (p : π) : (F p).length ≤ tF p := by simpa using hF.length_le p
  let K := kI + kF + 3
  let N : Fin K := ⟨0, by omega⟩
  let O : Fin K := ⟨1, by omega⟩
  let M : Fin K := ⟨2, by omega⟩
  have hNO : N ≠ O := by simp [N, O]
  have hNM : N ≠ M := by simp [N, M]
  have hOM : O ≠ M := by simp [O, M]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (show kI + 1 ≤ K by omega) (Fin.last kI) N
  obtain ⟨eF, heFi, heFo⟩ := Fin.exists_embedding_eq₂ (show kF + 1 + 2 ≤ K by omega)
    (i := Fin.natAdd (kF + 1) 0) (o := (Fin.last kF).castAdd 2) (by simp [Fin.ext_iff]) hNO
  let P := TI.outputToWord.extendTapes eI
  let R := frozenRound (nop K Bool) ((TF.onWords true).extendTapes eF) N O M hNO hNM hOM
  have hprep (a : α) : P.runFrom (Cfg.init P.q₀ (enc a))
      (cI * (tI a + 1) + (I a).length + 2) =
      wordsCfg (enc a) none (Function.update (fun _ => []) N (I a)) [] := by
    have h := (hTI a).outputToWord_onTape heI
    simp only [encBits_apply] at h
    obtain ⟨ws, em, hrun, ⟨rfl, rfl⟩, _⟩ := transformsTapes_iff_runFrom.mp h
      (enc a) (fun _ => []) [] ⟨rfl, rfl⟩
    rw [Cfg.init_eq_wordsCfg]
    exact hrun
  have hround (p : π) (input : List Bool) :
      R.runFrom (wordsCfg input (some R.q₀) (Function.update (fun _ => []) N (encPos p)) [])
          (cF * (tF p + 1) + 3 * (encPos p).length + 7 * (F p).length + 23) =
        wordsCfg input none (Function.update (fun _ => []) N (F p)) [] := by
    have hN := (hTF p).onWords_extendTapes true heFi heFo
    simp only [encBits_apply] at hN
    have h := transformsTapes_frozenRound hNO hNM hOM
      (fun inp ws out _ => transformsInSpace_nop _ Bool inp ws out trivial) hN
    obtain ⟨ws, em, hrun, ⟨rfl, rfl⟩, _⟩ := transformsTapes_iff_runFrom.mp h input _ [] rfl
    have ht : 1 + (cF * (tF p + 1) + (F p).length + 6 +
        (3 * ((encPos p).length + 1) +
          ((3 * (F p).length + 10) + 3 * ((F p).length + 1)))) =
        cF * (tF p + 1) + 3 * (encPos p).length + 7 * (F p).length + 23 := by omega
    rw [ht] at hrun
    exact hrun
  let scale := cF + 26
  refine ⟨cI + scale, K, _, inferInstance, wordGame P R N, fun a => ⟨?_, ?_⟩⟩
  · apply accepts_wordGame_iff_of_computes (hprep a)
    intro u x r hr b
    obtain ⟨p, hp, hF, _⟩ := hpos a u x r b hr
    refine ⟨cF * (tF p + 1) + 3 * (encPos p).length + 7 * (F p).length + 23, ?_⟩
    rw [← hF, ← hp]
    exact hround p (enc a)
  · have h := runsInTime_wordGame_of_potential (R := R)
        (fun w => scale * potential a w) (hprep a) (by
      intro u x r hr b
      obtain ⟨p, hp, hF, hcost⟩ := hpos a u x r b hr
      refine ⟨cF * (tF p + 1) + 3 * (encPos p).length + 7 * (F p).length + 23, ?_, ?_⟩
      · rw [← hF, ← hp]
        exact hround p (enc a)
      · rw [← hF]
        have hscale := Nat.mul_le_mul_left scale hcost
        have hFp := hlenF p
        dsimp only [scale] at hscale ⊢
        nlinarith)
    exact h.mono (by have hIa := hlenI a; dsimp only [scale]; nlinarith)

end Turing.MultiTapeATM
