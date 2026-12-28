/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Relator

/-!
# Reading a bit by deterministic reachability on triples

To read bit `i` of `x`, repeatedly halve `x`, then take the parity of the result. The three
coordinates store a remainder, a count of pending halvings and a partial quotient. Removing
a pair increments the quotient. At a remainder of zero or one we can start the next halving
or, if none remain, read off the answer. Both bit values have a positive reachability test.

This is the finite relation underlying the construction. Translating formulas to eliminate a
built-in BIT predicate is a separate step.

## Main definitions

* `Step`: a partial transition on triples using only equality, successor and tests for 0 and 1.

## Main results

* `rightUnique_step`: ordinary and deterministic reachability use the same edges.
* `reaches_iff_testBit`: an initialized triple reaches a specified terminal bit exactly when
  that bit agrees with `Nat.testBit`, with the least significant bit at index zero.

## References

* Original three-coordinate construction for this library. For background on defining bits
  from successor by transitive closure see [N. Immerman, *Languages That Capture Complexity
  Classes*][Immerman1987], Lemma 3.2.
-/

public section

namespace Cslib.Logic.FO.Ordered.BitReachability

open Relation

variable {n : ℕ}

/-- At `(r, j, q)`, count another pair in `r` or restart on `q` with one fewer halving.
All successor tests are on natural indices and cannot wrap at the end of the universe. -/
@[expose] def Step (s t : Fin 3 → Fin n) : Prop :=
  ((s 0).val = (t 0).val + 2 ∧ t 1 = s 1 ∧ (t 2).val = (s 2).val + 1) ∨
  ((s 0).val < 2 ∧ t 0 = s 2 ∧ (s 1).val = (t 1).val + 1 ∧ (t 2).val = 0)

/-- Every triple has at most one successor, even outside initialized runs. -/
theorem rightUnique_step : Relator.RightUnique (Step (n := n)) := by
  intro s t u ht hu
  obtain ⟨h₀, h₁, h₂⟩ : t 0 = u 0 ∧ t 1 = u 1 ∧ t 2 = u 2 := by
    unfold Step at ht hu
    omega
  funext i
  match i with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂

private theorem step_bit {s t : Fin 3 → Fin n} (h : Step s t) :
    (2 * (s 2).val + (s 0).val).testBit (s 1).val =
      (2 * (t 2).val + (t 0).val).testBit (t 1).val := by
  rcases h with ⟨hr, hj, hq⟩ | ⟨hr, hq, hj, hz⟩
  · rw [hj, show 2 * (s 2).val + (s 0).val = 2 * (t 2).val + (t 0).val by omega]
  · rw [hj, Nat.testBit_succ, hq, hz,
      show (2 * (s 2).val + (s 0).val) / 2 = (s 2).val by omega, Nat.mul_zero, Nat.zero_add]

variable [NeZero n]

private theorem reaches_terminal (r j q : Fin n) (hfit : 2 * q.val + r.val < n) :
    ∃ b p : Fin n, b.val < 2 ∧ ReflTransGen Step ![r, j, q] ![b, 0, p] := by
  induction h : r.val + j.val + q.val using Nat.strong_induction_on generalizing r j q with
  | ind m ih =>
    by_cases hr : 2 ≤ r.val
    · let r' : Fin n := ⟨r.val - 2, by omega⟩
      let q' : Fin n := ⟨q.val + 1, by omega⟩
      have he : Step ![r, j, q] ![r', j, q'] :=
        Or.inl ⟨(Nat.sub_add_cancel hr).symm, rfl, rfl⟩
      obtain ⟨b, p, hb, hp⟩ := ih _ (show r'.val + j.val + q'.val < m by
        dsimp [r', q']; omega) r' j q' (by dsimp [r', q']; omega) rfl
      exact ⟨b, p, hb, hp.head he⟩
    by_cases hj : j = 0
    · subst j
      exact ⟨r, q, by omega, .refl⟩
    have hjv : 0 < j.val := Nat.pos_of_ne_zero fun he => hj (Fin.ext he)
    let j' : Fin n := ⟨j.val - 1, by omega⟩
    have he : Step ![r, j, q] ![q, j', 0] :=
      Or.inr ⟨by change r.val < 2; omega, rfl, (Nat.sub_add_cancel hjv).symm, rfl⟩
    obtain ⟨b, p, hb, hp⟩ := ih _ (show q.val + j'.val + (0 : Fin n).val < m by
      simp only [j', Fin.val_zero]; omega) q j' 0 (by simp) rfl
    exact ⟨b, p, hb, hp.head he⟩

private theorem terminal_bit {x i b q : Fin n} (hb : b.val < 2)
    (h : ReflTransGen Step ![x, i, 0] ![b, 0, q]) :
    (x.val.testBit i.val).toNat = b.val := by
  have aux {s t : Fin 3 → Fin n} (hst : ReflTransGen Step s t) :
      (2 * (s 2).val + (s 0).val).testBit (s 1).val =
        (2 * (t 2).val + (t 0).val).testBit (t 1).val := by
    induction hst with
    | refl => rfl
    | tail _ he ih => exact ih.trans (step_bit he)
  have he := aux h
  change (2 * 0 + x.val).testBit i.val = (2 * q.val + b.val).testBit 0 at he
  rw [Nat.mul_zero, Nat.zero_add, Nat.testBit_zero] at he
  rw [he]
  by_cases hodd : (2 * q.val + b.val) % 2 = 1
  · rw [decide_eq_true hodd, Bool.toNat_true]; omega
  · rw [decide_eq_false hodd, Bool.toNat_false]; omega

/-- Reach either answer by the same transition relation. Requiring a bit at the target is
essential since a path may also stop partway through the last division. -/
theorem reaches_iff_testBit (x i b : Fin n) (hb : b.val < 2) :
    (∃ q, ReflTransGen Step ![x, i, 0] ![b, 0, q]) ↔ (x.val.testBit i.val).toNat = b.val := by
  refine ⟨fun ⟨_, h⟩ => terminal_bit hb h, fun hx => ?_⟩
  obtain ⟨c, q, hc, h⟩ := reaches_terminal x i 0 (by simp)
  obtain rfl : c = b := Fin.ext ((terminal_bit hc h).symm.trans hx)
  exact ⟨q, h⟩

-- The top input at a non-power-of-two size. Reading bit two of four needs two restarts.
private example : ∃ q, ReflTransGen Step ![4, 2, 0] ![(1 : Fin 5), 0, q] :=
  (reaches_iff_testBit 4 2 1 (by decide)).mpr (by decide)

-- On the two-element universe, the high bit is zero even for the largest input.
private example : ¬ ∃ q, ReflTransGen Step ![1, 1, 0] ![(1 : Fin 2), 0, q] := by
  rw [reaches_iff_testBit _ _ _ (by decide)]
  decide

end Cslib.Logic.FO.Ordered.BitReachability
