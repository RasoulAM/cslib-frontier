/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Step
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# All rounds of the upper-case checker

`roundsProg` runs a fixed number of steps of `STNU.rounds` from an empty stack. After the answer is
known, the other steps do nothing.

## Main results

* `Cslib.Algorithms.WordRAM.TemporalNetworks.roundsProg_spec`: the answer is that of `STNU.rounds`,
  in time `O(count * (R + m + n * log n))`.
* `Cslib.Algorithms.WordRAM.TemporalNetworks.realizes_roundsProg`: the machine code.
-/

public section

namespace Cslib.Algorithms.WordRAM.TemporalNetworks

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.TemporalNetworks Cslib.Algorithms.Lean.Dijkstra
open Cslib.Algorithms.Lean.Dijkstra.Native.Fibonacci Cslib.DataStructure.PriorityQueue

variable {n m : ℕ}

private def roundsBody : StepArgs × ℕ → Memory.Prog ℕ
  | (x, acc) => do
    let _ ← Memory.read x.stack
    if acc < 2 then pure acc else
    stepProg (x, acc - 2)

private def roundsBodySafe (w : ℕ) : StepArgs × ℕ → Memory.State → Prop
  | (x, acc), s =>
    x.stack < s.frontier ∧ Fits w 2 ∧ (¬ acc < 2 → stepSafe w (x, acc - 2) s)

private theorem realizes_roundsBody :
    Realizes .exact roundsBody
      (appendWords stepArgsWords WordEncoding.encode)
      WordEncoding.encode roundsBodySafe (fun _ _ => 0) := by
  unfold roundsBody
  realize [realizes_stepProg]
  all_goals
    obtain ⟨x, acc⟩ := d
    obtain ⟨h₁, h₂, h₃⟩ := h
    first | exact h₂ | exact h₃ (by assumption) | omega

/-- At most `count` steps of the rounds, from an empty stack. The answer is `0` or `1`. -/
def roundsProg : StepArgs × ℕ → Memory.Prog ℕ
  | (x, count) => do
    let acc ← iterate roundsBody x count 2
    if acc = 0 then pure 0 else pure 1

/-- What the machine code of `roundsProg` needs. -/
def roundsSafe (w : ℕ) : StepArgs × ℕ → Memory.State → Prop
  | (x, count), s => Fits w 2 ∧ iterationSafe roundsBody roundsBodySafe w x count 2 s

/-- Uniform `Realizes .exact` certificate for `roundsProg`. -/
theorem realizes_roundsProg :
    Realizes .exact roundsProg
      (appendWords stepArgsWords WordEncoding.encode)
      WordEncoding.encode roundsSafe (fun _ _ => 0) := by
  have hloop := Realizes.iterate₀ _ _ realizes_roundsBody
    fun ⟨_, _⟩ s => by
      rw [roundsBody, memoryCost_bind']; exact Nat.le_add_right 1 _
  unfold roundsProg
  realize [hloop]
  all_goals first | exact h.1 | exact h.2 | exact h.1.of_le (by omega)

/-- The frontier grows by at most this much in a step. -/
@[expose] def stepGrowth (n m R : ℕ) : ℕ := 14 * n + 15 * R + 10 * m + 21

/-- The time of a step, up to the potential of the heap. -/
@[expose] def stepTime (n m R : ℕ) : ℕ :=
  518 * R + 344 * m + 338 * n + 510 + 322 * ((n + 1) * (Nat.log 2 (n + 1) + 1))

/-- **The rounds.** The answer is `1` if `STNU.rounds` answers `true`, and `0` if not. The potential
of the heap before the first round pays for the difference between the time of a search and its
average. -/
theorem roundsProg_spec {w B W H count : ℕ} {e : HeapLayout}
    (hV : ValidHeap w (n + 1) (6 * (2 * B) + 1) e) {D : Block}
    (hD : Dictionary.Memory.Valid D w (n + 1) (6 * (2 * B) + 2)) {T : STNU.Tables n m}
    {N : STNU (Fin n) (Fin m) ℤ} {r : STNU.Rounds n m ℤ} {h₀ : Fin n → ℤ} {P : Places}
    {s : Memory.State} (hlay : StepLayout n m (T.records N).length count e D P)
    (hA : ∀ k, ¬ N.IsContingent (N.act k)) (htgt : Function.Injective N.tgt) (hW : N.Within W)
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (hB : H + (n + count + 1) * W ≤ B) (htr : N.Tracks W h₀ 0 T r)
    (hstack : r.stack = []) (hwf : Memory.WellFormed w s) (hs : HoldsRound P N T r s.mem)
    (hout : P.out + 3 * (n + 2 + 2 * (T.records N).length + m) ≤ s.frontier)
    (hfit : Fits w (s.frontier + stepGrowth n m (T.records N).length * count))
    (hBw : Fits w (32 * B + 16)) (hheap : EmptyHeap hV s) :
    let R := (T.records N).length
    let y := (P.args n m R e D, count)
    roundsSafe w y s ∧
      Memory.FramedTriple w s (roundsProg y)
        (heapPotential (n + 1) e s + stepTime n m R * count) Set.univ fun b t =>
          b = (if N.rounds count r then 1 else 0) ∧
            t.frontier ≤ s.frontier + stepGrowth n m R * count := by
  intro R y
  let inv (i acc : ℕ) (t : Memory.State) : Prop :=
    ((acc = 0 ∧ N.rounds count r = false) ∨ (acc = 1 ∧ N.rounds count r = true) ∨
      ∃ T' r', acc = r'.stack.length + 2 ∧ r'.stack.length ≤ i + 1 ∧
        N.rounds count r = N.rounds (count - i) r' ∧ (T'.records N).length = R ∧
        N.Tracks W h₀ i T' r' ∧ HoldsRound P N T' r' t.mem) ∧
      EmptyHeap hV t ∧ Memory.WellFormed w t ∧ t.frontier ≤ s.frontier + stepGrowth n m R * i
  have hfit : Fits w (s.frontier + stepGrowth n m R * count) := hfit
  have h2 : Fits w 2 := hBw.of_le (by omega)
  have hP : P.stack < s.frontier := by
    have := hlay.stack
    have := hlay.links
    omega
  have hstep (i : ℕ) (hi : i < count) (acc : ℕ) (t : Memory.State) (hinv : inv i acc t)
      (hmod : Memory.Modifies Set.univ s t) :
      roundsBodySafe w (P.args n m R e D, acc) t ∧ ∃ c',
        Memory.FramedTriple w t (roundsBody (P.args n m R e D, acc)) c' Set.univ fun a' t' =>
          inv (i + 1) a' t' ∧ c' + heapPotential (n + 1) e t' ≤
            heapPotential (n + 1) e t + stepTime n m R := by
    obtain ⟨h, hheap', hwf', hfr⟩ := hinv
    have hfr₀ := hmod.1
    have hG : stepGrowth n m R = 14 * n + 15 * R + 10 * m + 21 := rfl
    have hgrow : stepGrowth n m R * i + stepGrowth n m R ≤ stepGrowth n m R * count := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left (stepGrowth n m R) hi
    have hdone (acc : ℕ) (hacc : acc < 2)
        (h : (acc = 0 ∧ N.rounds count r = false) ∨ (acc = 1 ∧ N.rounds count r = true)) :
        roundsBodySafe w (P.args n m R e D, acc) t ∧ ∃ c',
          Memory.FramedTriple w t (roundsBody (P.args n m R e D, acc)) c' Set.univ fun a' t' =>
            inv (i + 1) a' t' ∧ c' + heapPotential (n + 1) e t' ≤
              heapPotential (n + 1) e t + stepTime n m R := by
      refine ⟨⟨hP.trans_le hfr₀, h2, fun h => absurd hacc h⟩, 0 + 1, ?_⟩
      unfold roundsBody
      dsimp only [Places.args]
      refine .read_bind (by omega) ?_
      rw [ite_eq_left hacc]
      exact .pure ⟨⟨h.imp_right .inl, hheap', hwf', by rw [Nat.mul_succ]; omega⟩,
        by unfold stepTime; omega⟩
    rcases h with h | h | ⟨T', r', rfl, hlen', hrounds, hR, htr', hs'⟩
    · exact hdone acc (by omega) (.inl h)
    · exact hdone acc (by omega) (.inr h)
    have hBi : H + (n + i + 2) * W ≤ B :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (by omega)) H) hB
    obtain ⟨c, hsafe, hstep⟩ := stepProg_spec hV hD (hR ▸ hlay) hA htgt hW hH hBi htr' hlen' hi hwf'
      hs' (by rw [hR]; omega) (hfit.of_le (by rw [hR]; omega)) hBw hheap'
    rw [hR] at hsafe hstep
    refine ⟨⟨hP.trans_le hfr₀, h2, fun _ => ?_⟩, c + 1, ?_⟩
    · rw [Nat.add_sub_cancel]
      exact hsafe
    unfold roundsBody
    dsimp only [Places.args]
    refine .read_bind (by omega) ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    refine (hstep.wellFormed hwf').mono le_rfl fun b u ⟨⟨h, hheapu, hfru, hcost⟩, hwfu⟩ => ?_
    refine ⟨⟨?_, hheapu, hwfu, by rw [Nat.mul_succ]; omega⟩,
      by unfold stepTime; omega⟩
    have hcount : count - i = count - (i + 1) + 1 := by omega
    rw [hcount] at hrounds
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨T₂, r₂, h₁, h₂, h₃, h₄, h₅, h₆⟩
    · exact .inl ⟨h₁, hrounds.trans (h₂ _)⟩
    · exact .inr (.inl ⟨h₁, hrounds.trans (h₂ _)⟩)
    · exact .inr (.inr ⟨T₂, r₂, h₁, h₂, hrounds.trans (h₃ _), h₄, h₅, h₆⟩)
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate_state_potential (w := w) (s := s)
    (body := roundsBody) (safe := roundsBodySafe) (d := P.args n m R e D) (n := count)
    (B := stepTime n m R) (a₀ := 2) (S := Set.univ)
    (Q := fun acc t => inv count acc t)
    (fun _ _ t => heapPotential (n + 1) e t) inv
    ⟨.inr (.inr ⟨T, r, by simp [hstack], by simp [hstack], rfl, rfl, htr, hs⟩), hheap, hwf,
      by omega⟩
    hstep fun _ _ h _ => h
  refine ⟨⟨h2, hsafe⟩, ?_⟩
  unfold roundsProg
  refine Memory.FramedTriple.mono (c := heapPotential (n + 1) e s + stepTime n m R * count + 0)
    (.bind_same (hloop.mono le_rfl fun acc t ⟨h, _, _, hfr⟩ => ?_)) le_rfl fun _ _ => id
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨T', r', rfl, -, h, -⟩
  · rw [ite_eq_left rfl]
    exact .pure ⟨by simp [h], hfr⟩
  · rw [ite_eq_right one_ne_zero]
    exact .pure ⟨by simp [h], hfr⟩
  · rw [ite_eq_right (by omega)]
    rw [Nat.sub_self, STNU.rounds] at h
    exact .pure ⟨by simp [h], hfr⟩

end Cslib.Algorithms.WordRAM.TemporalNetworks
