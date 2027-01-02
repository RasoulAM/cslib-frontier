/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Batteries.Data.List.Lemmas

/-!
# Chunks of a list

Batteries gives the number of chunks and proves that flattening `List.toChunks n l` recovers `l`.
Here we locate each chunk and show that every chunk except the last has exactly `n` elements
when `n` is positive.

## Main results

* `Cslib.ForMathlib.List.length_pos_and_le_of_mem_toChunks`: for `0 < n`, every chunk has between
  `1` and `n` elements.
* `Cslib.ForMathlib.List.toChunks_of_ne_nil`: for `0 < n`, a non-empty list chunks as its first
  `n` elements followed by the chunks of the rest.
* `Cslib.ForMathlib.List.length_toChunks_le`: there are at most as many chunks as elements.
* `Cslib.ForMathlib.List.length_of_mem_dropLast_toChunks`: for `0 < n`, every chunk except the last
  has exactly `n` elements.
* `Cslib.ForMathlib.List.drop_toChunks`, `Cslib.ForMathlib.List.getElem_toChunks`: for `0 < n`,
  dropping `j` chunks drops `j * n` elements, and chunk `j` holds the `n` elements from position
  `j * n`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*}

/-- For `0 < n`, a non-empty list chunks as its first `n` elements followed by the chunks of the
rest. -/
theorem toChunks_of_ne_nil {n : ℕ} (hn : 0 < n) {l : List α} (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  rcases le_total n l.length with h | h
  · exact toChunks_eq_take_cons hn h
  rw [toChunks_of_length_le hl h, take_of_length_le h, drop_of_length_le h, toChunks_nil]

/-- For `0 < n`, every chunk has between `1` and `n` elements. -/
theorem length_pos_and_le_of_mem_toChunks {n : ℕ} (hn : 0 < n) {l c : List α}
    (hc : c ∈ l.toChunks n) : 0 < c.length ∧ c.length ≤ n :=
  ⟨length_pos_of_mem_toChunks hc, length_le_of_mem_toChunks hn hc⟩

/-- For `0 < n`, every chunk except the last has exactly `n` elements. -/
theorem length_of_mem_dropLast_toChunks {n : ℕ} (hn : 0 < n) {l c : List α}
    (hc : c ∈ (l.toChunks n).dropLast) : c.length = n := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp at hc
    · rw [toChunks_of_ne_nil hn hl] at hc
      obtain hd | hd := eq_or_ne (l.drop n) []
      · simp [hd] at hc
      · rw [dropLast_cons_of_ne_nil (by simp [toChunks_of_ne_nil hn hd])] at hc
        rcases mem_cons.1 hc with rfl | hc
        · have : n < l.length := by simpa using hd
          simp; omega
        · exact ih _ (by have := length_pos_iff.2 hl; simp; omega) hc rfl

/-- For `0 < n`, dropping `j` chunks drops `j * n` elements. -/
theorem drop_toChunks {n : ℕ} (hn : 0 < n) (j : ℕ) (l : List α) :
    (l.toChunks n).drop j = (l.drop (j * n)).toChunks n := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp
    · rw [toChunks_of_ne_nil hn hl, drop_succ_cons, ih, drop_drop, Nat.succ_mul, Nat.add_comm]

/-- For `0 < n`, there are at most as many chunks as elements. -/
theorem length_toChunks_le {n : ℕ} (hn : 0 < n) (l : List α) :
    (l.toChunks n).length ≤ l.length := by
  rw [length_toChunks hn]
  generalize l.length = L
  rcases L with _ | L
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    have := Nat.le_mul_of_pos_left L hn
    rw [Nat.mul_succ]
    omega

/-- For `0 < n`, chunk `j` holds the `n` elements from position `j * n`, or fewer at the end. -/
theorem getElem_toChunks {n : ℕ} (hn : 0 < n) {l : List α} {j : ℕ}
    (hj : j < (l.toChunks n).length) : (l.toChunks n)[j] = (l.drop (j * n)).take n := by
  have hd : l.drop (j * n) ≠ [] := by
    intro h
    have := congrArg (·.length) (drop_toChunks hn j l)
    simp only [h, toChunks_nil, length_drop, length_nil] at this
    omega
  have := congrArg (·.head?) (drop_toChunks hn j l)
  simp only [head?_drop, toChunks_of_ne_nil hn hd, head?_cons, getElem?_eq_getElem hj,
    Option.some.injEq] at this
  exact this

end Cslib.ForMathlib.List
