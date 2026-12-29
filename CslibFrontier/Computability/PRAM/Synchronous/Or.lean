/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Degree

/-!
# Exact deterministic time for OR on synchronous CREW

After `t` steps, processor `i` and cell `i` hold the OR of intervals starting at
`i` of lengths `F(2t)` and `F(2t+1)`, respectively. A processor extends its
interval by reading the cell just past it. It then extends the interval of a cell
to its left by writing **only** when its new bit is true. Otherwise the old
cell already holds the right answer. All intervals are padded with false bits.

## Main results

* `Or.run` and `Or.correct` give a legal, correct execution with one processor
  per bit whenever `n ≤ F(2T+1)`. The machine uses distinct blank, zero and one symbols.
* `or_iff` proves the bound is exact even with no processor limit.

## References

The conditional-write algorithm of [Cook, Dwork and Reischuk][CookDworkReischuk1986]
gives the upper bound in [DietzfelbingerKutylowskiReischuk1994], Theorem 1.4(a).
Corollary 4.2 gives the OR lower bound. The interval addresses implement the
grouping argument in [Kutyłowski, Algorithm 2.1][Kutylowski1992].
-/

public section

namespace Cslib.PRAM.Synchronous

namespace Or

variable {n : ℕ}

/-- Disjoin the bits in `[j, j + k)`. Clipping at `n` has the same effect as false padding. -/
private def window (x : BitString n) (j k : ℕ) : Bool :=
  (((List.ofFn x).drop j).take k).any id

private theorem append (x : BitString n) (j a b : ℕ) :
    window x j (a + b) = (window x j a || window x (j + a) b) := by
  simp only [window, List.take_add, List.any_append, List.drop_drop]

private theorem outside (x : BitString n) {j : ℕ} (hj : n ≤ j) (k : ℕ) :
    window x j k = false := by
  simp [window, List.drop_eq_nil_of_le (show (List.ofFn x).length ≤ j by simpa)]

private theorem single (x : BitString n) {j : ℕ} (hj : j < n) :
    window x j 1 = x ⟨j, hj⟩ := by
  simp [window, List.take_one, List.head?_drop, hj]

/-- Local state is the clock and one bit. A read beyond the input returns blank.
The updated processor at `i` may write back to `i - F(2t+1)`, where `t` is the
old clock. No processor writes outside the input. -/
@[expose] def machine (n : ℕ) : Machine (Fin n) (Clocked Bool) (Option Bool) where
  init _ := ⟨0, false⟩
  read i s := i.val + Nat.fib (2 * s.time)
  update _ s w := ⟨s.time + 1, s.value || w.getD false⟩
  target i s :=
    let shift := Nat.fib (2 * (s.time - 1) + 1)
    if s.value ∧ shift ≤ i.val then some (i.val - shift) else none
  emit _ _ := some true
  input := some
  blank := none
  out w := w.getD false

private def processor (t : ℕ) (i : Fin n) (x : BitString n) : Clocked Bool :=
  ⟨t, window x i.val (Nat.fib (2 * t))⟩

private def memory (t j : ℕ) (x : BitString n) : Option Bool :=
  if j < n then some (window x j (Nat.fib (2 * t + 1))) else none

private theorem getD_memory (t j : ℕ) (x : BitString n) :
    (memory t j x).getD false = window x j (Nat.fib (2 * t + 1)) := by
  by_cases h : j < n
  · simp [memory, h]
  · simp [memory, h, outside x (Nat.le_of_not_gt h)]

private theorem target_iff (t : ℕ) (x : BitString n) (i : Fin n) (j : ℕ) :
    (machine n).target i (processor (t + 1) i x) = some j ↔
    i.val = j + Nat.fib (2 * t + 1) ∧ window x i.val (Nat.fib (2 * (t + 1))) = true := by
  simp only [machine, processor, Nat.add_sub_cancel]
  split
  · next h =>
      rw [Option.some.injEq, and_iff_left h.1]
      omega
  · next h =>
      exact iff_of_false (by simp) (fun ⟨eq, hit⟩ => h ⟨hit, by omega⟩)

private theorem memory_step (t j : ℕ) (x : BitString n) (hj : j < n) :
    memory (t + 1) j x = some (window x j (Nat.fib (2 * t + 1)) ||
      window x (j + Nat.fib (2 * t + 1)) (Nat.fib (2 * (t + 1)))) := by
  rw [memory, ite_eq_left hj, Nat.mul_succ, Nat.fib_add_two (n := 2 * t + 1), append]

/-- A legal trace for all horizons. This is a specification by intervals.
Evaluating a single entry can scan the entire input. -/
def run (n T : ℕ) : Execution (machine n) n T where
  state := processor
  cell := memory
  legal x := {
    start i := by
      simp [processor, machine, window]
    load j := by
      by_cases h : j < n
      · simp [memory, Machine.load, machine, h, single x h]
      · simp [memory, Machine.load, machine, h]
    read t _ i := by
      simp only [processor, machine, Nat.mul_succ, Nat.fib_add_two, append, getD_memory]
    exclusive t _ i k j hi hk := by
      exact Fin.ext (((target_iff t x i j).mp hi).1.trans ((target_iff t x k j).mp hk).1.symm)
    write t _ i j h := by
      obtain ⟨eq, hit⟩ := (target_iff t x i j).mp h
      change memory (t + 1) j x = some true
      rw [memory_step t j x (by omega), ← eq, hit, Bool.or_true]
    keep t _ j h := by
      change memory (t + 1) j x = memory t j x
      by_cases hj : j < n
      · have miss : window x (j + Nat.fib (2 * t + 1)) (Nat.fib (2 * (t + 1))) = false := by
          by_cases hk : j + Nat.fib (2 * t + 1) < n
          · apply Bool.eq_false_iff.mpr
            intro hit
            exact h ⟨_, hk⟩ ((target_iff ..).mpr ⟨rfl, hit⟩)
          · exact outside x (Nat.le_of_not_gt hk) _
        rw [memory_step t j x hj, miss, Bool.or_false, memory, ite_eq_left hj]
      · simp [memory, hj]
  }

/-- Once the first interval covers the input, cell zero yields its disjunction. -/
theorem correct {T : ℕ} (h : n ≤ Nat.fib (2 * T + 1)) :
    (run n T).output = threshold n 1 := by
  funext x
  change (memory T 0 x).getD false = _
  rw [getD_memory, window, List.drop_zero, List.take_of_length_le (by simpa using h),
    threshold_one_right, Bool.eq_iff_iff]
  simp [List.any_eq_true, List.mem_ofFn]

end Or

/-- The exact deterministic OR threshold, including empty inputs and zero steps. -/
theorem or_iff {n T : ℕ} : Computes T (threshold n 1) ↔ n ≤ Nat.fib (2 * T + 1) :=
  ⟨fun h => QueryComplexity.degree_threshold_one_right.symm.trans_le h.degree_le,
    fun h => ⟨_, _, _, _, Or.run n T, Or.correct h⟩⟩

-- Cell zero is already the output. Two steps beat pairwise doubling by one bit.
private example : Computes 0 (threshold 0 1) := or_iff.mpr (by decide)
private example : Computes 0 (threshold 1 1) := or_iff.mpr (by decide)
private example : ¬Computes 0 (threshold 2 1) := mt or_iff.mp (by decide)
private example : Computes 2 (threshold 5 1) := or_iff.mpr (by decide)
private example : ¬Computes 2 (threshold 6 1) := mt or_iff.mp (by decide)

end Cslib.PRAM.Synchronous
