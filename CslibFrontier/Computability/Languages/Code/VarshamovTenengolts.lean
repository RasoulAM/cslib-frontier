/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelsDeletion
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import CslibFrontier.Foundations.Data.List.InsertIdx
import CslibFrontier.Foundations.Data.List.WordsOfLength
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Bool.Count
import Mathlib.Data.Set.Finite.List

/-!
# Varshamov-Tenengolts single-deletion codes

This file defines the binary Varshamov-Tenengolts code `VT_a(n)` [VarshamovTenengolts1965;
Sloane2002, §2, Definition 2.1], constructs the computable checksum-deficiency single-deletion
decoder [Levenshtein1966; Sloane2002, §2, Decoding algorithm], proves exact recovery of every
codeword after at most one deletion, derives pairwise disjointness of one-block output sets under
`Channel.deletion 1 n`, and proves the elementary pigeonhole lower bound
`∃ a < n + 1, 2 ^ n ≤ (n + 1) * (vtCode n a).ncard`.

All definitions and theorems hold uniformly for every `n : ℕ` (including the degenerate `n = 0`
case, where `vtCode 0 a = {[]}` and deletion hypotheses are vacuous) and arbitrary `a : ℕ` (reduced
modulo `n + 1`). Disjointness is stated for one-block outputs under `Channel.deletion 1 n` via
`Channel.outputs_deletion_one_of_length_le`; arbitrary concatenations (`Channel.IsCorrecting`) are
intentionally outside the claim.

## Main definitions

* `vtChecksum`: the 1-based weighted checksum `∑_{i=1}^{|x|} i x_i` of a binary word (`false` =
  `0`, `true` = `1`).
* `vtCode`: the binary Varshamov-Tenengolts code `VT_a(n)` of length-`n` words whose checksum is
  congruent to `a` modulo `n + 1`.
* `vtDeficiency`: the least nonnegative residue modulo `n + 1` of `a - vtChecksum y`.
* `vtInsertPos`: the earliest index `j ≤ y.length` such that `(y.take j).count c = k`.
* `vtDecodeDeletion`: the computable single-deletion decoder for `VT_a(n)` on a length-`(n - 1)`
  received word.
* `vtDecode`: the one-block decoder for `VT_a(n)` handling unchanged words of length `n` and
  single-deletion outputs separately.

## Main results

* `vtChecksum_eq_sum_fin`: `vtChecksum x = ∑ i : Fin x.length, if x[i] then i.val + 1 else 0`.
* `vtChecksum_eraseIdx`: exact 1-based checksum drop under deleting a single bit at index `i`.
* `insertIdx_eq_of_count_take_not_eq`: run-invariance of inserting a bit `b` at any two indices
  preceded by the same number of `!b` bits.
* `vtDecodeDeletion_eraseIdx`: `vtDecodeDeletion n a (x.eraseIdx i) = x` for every `x ∈ vtCode n a`
  and every valid index `i < x.length`.
* `vtDecode_eraseIdx`: `vtDecode n a (x.eraseIdx i) = x` for every `x ∈ vtCode n a` and
  `i : ℕ`.
* `vtDecode_eq_of_mem_outputs_deletion`: `vtDecode n a y = x` for every finite one-block output
  `y` of `x ∈ vtCode n a` under `Channel.deletion 1 n`.
* `disjoint_outputs_deletion_vtCode`: distinct codewords in `vtCode n a` have disjoint output sets
  under `Channel.deletion 1 n`.
* `exists_mul_ncard_vtCode_ge`: `∃ a < n + 1, 2 ^ n ≤ (n + 1) * (vtCode n a).ncard`.

## References

* [R. R. Varshamov and G. M. Tenengolts, *Codes which correct single asymmetric
  errors*][VarshamovTenengolts1965]
* [V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and
  reversals*][Levenshtein1966]
* [N. J. A. Sloane, *On Single-Deletion-Correcting Codes*][Sloane2002]
-/

public section

namespace Cslib.Language

/-- The Varshamov-Tenengolts weighted checksum `∑_{i=1}^{|x|} i x_i` of a binary word `x`
(`false` = `0`, `true` = `1`), defined recursively via the shift law
`vtChecksum (b :: xs) = (if b then 1 else 0) + vtChecksum xs + xs.count true`.
See `vtChecksum_eq_sum_fin` for the explicit 1-based sum identity. -/
@[expose] def vtChecksum : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then 1 else 0) + vtChecksum xs + xs.count true

/-- The binary Varshamov-Tenengolts code `VT_a(n)` [Sloane2002, §2, Definition 2.1]: words of
length `n` whose weighted checksum is congruent to `a` modulo `n + 1`. -/
@[expose] def vtCode (n a : ℕ) : Set (List Bool) :=
  {x : List Bool | x.length = n ∧ vtChecksum x % (n + 1) = a % (n + 1)}

/-- The least nonnegative residue modulo `n + 1` of `a - vtChecksum y` for a received word `y`.
Computes `(a % (n + 1) + (n + 1) - vtChecksum y % (n + 1)) % (n + 1)` without `ℕ` underflow. -/
@[expose] def vtDeficiency (n a : ℕ) (y : List Bool) : ℕ :=
  (a % (n + 1) + (n + 1) - vtChecksum y % (n + 1)) % (n + 1)

/-- The earliest index `j ≤ y.length` such that `(y.take j).count c = k` (returning `y.length`
when `k > y.count c`). -/
@[expose] def vtInsertPos (c : Bool) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, a :: ys => 1 + vtInsertPos c (if a == c then k else k + 1) ys

/-- Single-deletion decoder for `VT_a(n)` on a length-`(n - 1)` word `y` [Sloane2002, §2,
Decoding algorithm; Levenshtein1966]: branches on `d ≤ w` (where `w = y.count true` and
`d = vtDeficiency n a y`) to decide whether `false` or `true` was deleted, then reinserts that
bit at the computable position `vtInsertPos`. -/
@[expose] def vtDecodeDeletion (n a : ℕ) (y : List Bool) : List Bool :=
  let w := y.count true
  let d := vtDeficiency n a y
  if d ≤ w then
    y.insertIdx (vtInsertPos true (w - d) y) false
  else
    y.insertIdx (vtInsertPos false (d - (w + 1)) y) true

/-- One-block decoder for `VT_a(n)` under at most one deletion: returns unchanged words of length
`n` directly and applies `vtDecodeDeletion` otherwise. -/
@[expose] def vtDecode (n a : ℕ) (y : List Bool) : List Bool :=
  if y.length = n then y else vtDecodeDeletion n a y

/-! ### Weighted checksum algebra -/

/-- Membership characterization for `vtCode`. -/
@[simp, scoped grind =]
theorem mem_vtCode {n a : ℕ} {x : List Bool} :
    x ∈ vtCode n a ↔ x.length = n ∧ vtChecksum x % (n + 1) = a % (n + 1) :=
  Iff.rfl

instance (n a : ℕ) (x : List Bool) : Decidable (x ∈ vtCode n a) :=
  inferInstanceAs (Decidable (x.length = n ∧ vtChecksum x % (n + 1) = a % (n + 1)))

/-- The checksum of the empty word is `0`. -/
@[simp, scoped grind =]
theorem vtChecksum_nil : vtChecksum [] = 0 := rfl

/-- Recursive step of `vtChecksum` on `b :: xs`. -/
@[simp, scoped grind =]
theorem vtChecksum_cons (b : Bool) (xs : List Bool) :
    vtChecksum (b :: xs) = (if b then 1 else 0) + vtChecksum xs + xs.count true :=
  rfl

/-- Concatenation law for `vtChecksum`: shifting `v` right by `u.length` increases the weight of
each `true` bit in `v` by `u.length`. -/
@[simp, scoped grind =]
theorem vtChecksum_append (u v : List Bool) :
    vtChecksum (u ++ v) = vtChecksum u + vtChecksum v + u.length * v.count true := by
  induction u with
  | nil => simp
  | cons b us ih =>
    simp [ih, List.count_append, Nat.succ_mul]
    omega

private theorem count_true_eq_sum_fin (x : List Bool) :
    x.count true = ∑ i : Fin x.length, if x[i] then 1 else 0 := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    cases b <;> simp [ih, Nat.add_comm]

/-- Explicit 1-based sum formula for `vtChecksum` [Sloane2002, §2, Definition 2.1]:
`vtChecksum x = ∑ i : Fin x.length, if x[i] then i.val + 1 else 0`. -/
theorem vtChecksum_eq_sum_fin (x : List Bool) :
    vtChecksum x = ∑ i : Fin x.length, if x[i] then i.val + 1 else 0 := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ, vtChecksum_cons, ih, count_true_eq_sum_fin]
    have hsplit : (∑ i : Fin xs.length, if xs[i.val] then i.val + 1 + 1 else 0) =
        (∑ i : Fin xs.length, if xs[i.val] then i.val + 1 else 0) +
          ∑ i : Fin xs.length, if xs[i.val] then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases xs[i.val] <;> simp
    simp only [Fin.getElem_fin, Fin.val_zero, Nat.zero_add, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ, hsplit]
    omega

/-- Exact checksum shift under inserting bit `b` at index `j ≤ y.length`. -/
theorem vtChecksum_insertIdx {y : List Bool} {j : ℕ} (hj : j ≤ y.length) (b : Bool) :
    vtChecksum (y.insertIdx j b) =
      vtChecksum y + (if b then j + 1 else 0) + (y.drop j).count true := by
  have hy : vtChecksum y =
      vtChecksum (y.take j) + vtChecksum (y.drop j) + j * (y.drop j).count true := by
    have h := congrArg vtChecksum (List.take_append_drop j y).symm
    rw [vtChecksum_append, List.length_take_of_le hj] at h
    exact h
  rw [List.insertIdx_eq_take_append_cons_drop b hj, vtChecksum_append, vtChecksum_cons,
    List.length_take_of_le hj, hy]
  cases b <;> simp [Nat.mul_add] <;> omega

private theorem drop_eraseIdx_self {α : Type*} {x : List α} {i : ℕ} :
    (x.eraseIdx i).drop i = x.drop (i + 1) := by
  by_cases hi : i < x.length
  · rw [List.eraseIdx_eq_take_drop_succ, List.drop_append_of_le_length (by simp [hi.le])]
    simp
  · rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt hi),
      List.drop_eq_nil_of_le (Nat.le_of_not_lt hi), List.drop_eq_nil_of_le (by omega)]

/-- Exact 1-based checksum drop under deleting the bit at index `i < x.length`. -/
theorem vtChecksum_eraseIdx {x : List Bool} {i : ℕ} (hi : i < x.length) :
    vtChecksum x = vtChecksum (x.eraseIdx i) + (if x[i] then i + 1 else 0) +
      (x.drop (i + 1)).count true := by
  have hiy : i ≤ (x.eraseIdx i).length := by
    rw [List.length_eraseIdx_of_lt hi]
    omega
  have hins := vtChecksum_insertIdx hiy x[i]
  rw [List.insertIdx_eraseIdx_getElem hi, drop_eraseIdx_self] at hins
  exact hins

/-! ### Deficiency formulas -/

private theorem vtDeficiency_of_add_lt {n a Δ : ℕ} {x y : List Bool}
    (hx : vtChecksum x % (n + 1) = a % (n + 1))
    (hadd : vtChecksum x = vtChecksum y + Δ) (hΔ : Δ < n + 1) :
    vtDeficiency n a y = Δ := by
  unfold vtDeficiency
  rw [← hx, hadd, Nat.add_mod]
  set ry := vtChecksum y % (n + 1)
  have hry : ry < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  rw [Nat.mod_eq_of_lt hΔ]
  by_cases hlt : ry + Δ < n + 1
  · rw [Nat.mod_eq_of_lt hlt, show ry + Δ + (n + 1) - ry = Δ + (n + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hΔ]
  · have hmod : (ry + Δ) % (n + 1) = ry + Δ - (n + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show ry + Δ - (n + 1) + (n + 1) - ry = Δ by omega, Nat.mod_eq_of_lt hΔ]

/-- Deleting a `false` bit at index `i` from `x ∈ vtCode n a` yields deficiency equal to the
number of `true` bits strictly to the right of `i` [Sloane2002, §2, Decoding algorithm]. -/
@[scoped grind =]
theorem vtDeficiency_eraseIdx_false {n a : ℕ} {x : List Bool} (hx : x ∈ vtCode n a)
    {i : ℕ} (hi : i < x.length) (hb : x[i] = false) :
    vtDeficiency n a (x.eraseIdx i) = ((x.eraseIdx i).drop i).count true := by
  have hsum := vtChecksum_eraseIdx hi
  rw [hb, ← drop_eraseIdx_self] at hsum
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsum
  have hlt : ((x.eraseIdx i).drop i).count true < n + 1 := by
    have h1 := List.count_le_length (a := true) (l := (x.eraseIdx i).drop i)
    have h2 : (x.eraseIdx i).length = n - 1 := by
      rw [List.length_eraseIdx_of_lt hi, hx.1]
    simp only [List.length_drop, h2] at h1
    omega
  exact vtDeficiency_of_add_lt hx.2 hsum hlt

/-- Deleting a `true` bit at index `i` from `x ∈ vtCode n a` yields deficiency
`w + 1 + L₀`, where `w` is the Hamming weight of `x.eraseIdx i` and `L₀` is the number of `false`
bits preceding `i` [Sloane2002, §2, Decoding algorithm]. -/
@[scoped grind =]
theorem vtDeficiency_eraseIdx_true {n a : ℕ} {x : List Bool} (hx : x ∈ vtCode n a)
    {i : ℕ} (hi : i < x.length) (hb : x[i] = true) :
    vtDeficiency n a (x.eraseIdx i) =
      (x.eraseIdx i).count true + 1 + ((x.eraseIdx i).take i).count false := by
  have hxlen : x.length = n := hx.1
  set y := x.eraseIdx i with hy_def
  have hylen : y.length = n - 1 := by
    rw [hy_def, List.length_eraseIdx_of_lt hi, hxlen]
  have hiy : i ≤ y.length := by omega
  have hdrop : y.drop i = x.drop (i + 1) := drop_eraseIdx_self
  have hw : y.count true = (y.take i).count true + (y.drop i).count true := by
    rw [← List.count_append, List.take_append_drop]
  have htake : (y.take i).count false + (y.take i).count true = i := by
    rw [List.count_false_add_count_true, List.length_take_of_le hiy]
  have hsum : vtChecksum x = vtChecksum y + (y.count true + 1 + (y.take i).count false) := by
    have h := vtChecksum_eraseIdx hi
    rw [← hy_def, hb, ← hdrop] at h
    simp only [↓reduceIte] at h
    omega
  have hlt : y.count true + 1 + (y.take i).count false < n + 1 := by
    have h1 := List.count_le_length (a := true) (l := y.drop i)
    simp only [List.length_drop] at h1
    omega
  exact vtDeficiency_of_add_lt hx.2 hsum hlt

/-! ### Run invariance and computable insertion index -/

/-- Run invariance for binary bit insertion: if two valid insertion positions `i, j ≤ y.length` are
preceded by the same number of `!b` bits, then every bit between `i` and `j` equals `b`, so
inserting `b` at `i` and inserting `b` at `j` produce the same word. -/
theorem insertIdx_eq_of_count_take_not_eq {y : List Bool} {b : Bool} {i j : ℕ}
    (hi : i ≤ y.length) (hj : j ≤ y.length)
    (h : (y.take i).count (!b) = (y.take j).count (!b)) :
    y.insertIdx i b = y.insertIdx j b := by
  have aux : ∀ {i j : ℕ}, i ≤ j → j ≤ y.length →
      (y.take i).count (!b) = (y.take j).count (!b) → y.insertIdx i b = y.insertIdx j b := by
    intro i j hij hj h
    set p := y.take i
    set m := (y.drop i).take (j - i)
    set s := y.drop j
    have htake : y.take j = p ++ m := by
      have := List.take_add (l := y) (i := i) (j := j - i)
      rwa [Nat.add_sub_cancel' hij] at this
    have hdrop : y.drop i = m ++ s := by
      rw [← List.take_append_drop (j - i) (y.drop i), List.drop_drop, Nat.add_sub_cancel' hij]
    have hm0 : m.count (!b) = 0 := by
      have := congrArg (List.count (!b)) htake
      rw [List.count_append] at this
      omega
    have hmrep : m = List.replicate m.length b := by
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun c hc => ?_⟩
      have hne : c ≠ !b := fun hcb => by
        rw [List.count_eq_zero] at hm0
        exact hm0 (hcb ▸ hc)
      cases b <;> cases c <;> simp_all
    rw [List.insertIdx_eq_take_append_cons_drop b (hij.trans hj),
      List.insertIdx_eq_take_append_cons_drop b hj, htake, hdrop, hmrep]
    have hcomm : b :: List.replicate m.length b = List.replicate m.length b ++ [b] := by
      rw [← List.replicate_succ, List.replicate_succ']
    change p ++ (b :: (List.replicate m.length b ++ s)) =
      (p ++ List.replicate m.length b) ++ b :: s
    rw [← List.cons_append, hcomm, List.append_assoc, List.append_assoc]
    rfl
  rcases le_total i j with hij | hji
  · exact aux hij hj h
  · exact (aux hji hi h.symm).symm

/-- `vtInsertPos c k y` never exceeds `y.length`. -/
theorem vtInsertPos_le_length (c : Bool) (k : ℕ) (y : List Bool) :
    vtInsertPos c k y ≤ y.length := by
  induction y generalizing k with
  | nil => cases k <;> simp [vtInsertPos]
  | cons a ys ih =>
    cases k with
    | zero => simp [vtInsertPos]
    | succ k =>
      simp only [vtInsertPos, List.length_cons]
      have := ih (if a == c then k else k + 1)
      omega

scoped grind_pattern vtInsertPos_le_length => vtInsertPos c k y

/-- Whenever `k ≤ y.count c`, the prefix of `y` of length `vtInsertPos c k y` contains exactly `k`
occurrences of `c`. -/
@[scoped grind =]
theorem count_take_vtInsertPos {c : Bool} {k : ℕ} {y : List Bool} (hk : k ≤ y.count c) :
    (y.take (vtInsertPos c k y)).count c = k := by
  induction y generalizing k with
  | nil =>
    simp only [List.count_nil, Nat.le_zero] at hk
    subst hk
    simp [vtInsertPos]
  | cons a ys ih =>
    cases k with
    | zero => simp [vtInsertPos]
    | succ k =>
      simp only [vtInsertPos, Nat.add_comm 1, List.take_succ_cons, List.count_cons]
      by_cases hac : a == c
      · simp only [hac, ↓reduceIte]
        have hk' : k ≤ ys.count c := by
          simp only [List.count_cons, hac, ↓reduceIte] at hk
          omega
        rw [ih hk']
      · simp only [hac, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hk' : k + 1 ≤ ys.count c := by
          simp only [List.count_cons, hac, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hk
          exact hk
        exact ih hk'

/-! ### Single-deletion recovery and one-block channel disjointness -/

/-- Exact single-deletion recovery for `vtDecodeDeletion` [Levenshtein1966; Sloane2002, §2,
Decoding algorithm]: for every codeword `x ∈ vtCode n a` and every deletion index `i < x.length`,
`vtDecodeDeletion n a (x.eraseIdx i) = x`. -/
@[scoped grind =]
theorem vtDecodeDeletion_eraseIdx {n a : ℕ} {x : List Bool} (hx : x ∈ vtCode n a)
    {i : ℕ} (hi : i < x.length) :
    vtDecodeDeletion n a (x.eraseIdx i) = x := by
  set y := x.eraseIdx i
  have hiy : i ≤ y.length := by
    rw [show y = x.eraseIdx i from rfl, List.length_eraseIdx_of_lt hi]
    omega
  have hw : y.count true = (y.take i).count true + (y.drop i).count true := by
    rw [← List.count_append, List.take_append_drop]
  cases hb : x[i] with
  | false =>
    have hd : vtDeficiency n a y = (y.drop i).count true := vtDeficiency_eraseIdx_false hx hi hb
    have hle : vtDeficiency n a y ≤ y.count true := by omega
    unfold vtDecodeDeletion
    simp only [hle, ↓reduceIte]
    have hsub : y.count true - vtDeficiency n a y = (y.take i).count true := by omega
    rw [hsub]
    have hcnt : (y.take (vtInsertPos true ((y.take i).count true) y)).count (!false) =
        (y.take i).count (!false) := by
      simpa using count_take_vtInsertPos (c := true) (y := y) (k := (y.take i).count true)
        (by omega)
    rw [insertIdx_eq_of_count_take_not_eq (vtInsertPos_le_length _ _ _) hiy hcnt, ← hb]
    exact List.insertIdx_eraseIdx_getElem hi
  | true =>
    have hd : vtDeficiency n a y = y.count true + 1 + (y.take i).count false :=
      vtDeficiency_eraseIdx_true hx hi hb
    have hgt : ¬ vtDeficiency n a y ≤ y.count true := by omega
    unfold vtDecodeDeletion
    simp only [hgt, ↓reduceIte]
    have hsub : vtDeficiency n a y - (y.count true + 1) = (y.take i).count false := by omega
    rw [hsub]
    have hle_false : (y.take i).count false ≤ y.count false := by
      have : y.count false = (y.take i).count false + (y.drop i).count false := by
        rw [← List.count_append, List.take_append_drop]
      omega
    have hcnt : (y.take (vtInsertPos false ((y.take i).count false) y)).count (!true) =
        (y.take i).count (!true) := by
      simpa using count_take_vtInsertPos (c := false) (y := y) (k := (y.take i).count false)
        hle_false
    rw [insertIdx_eq_of_count_take_not_eq (vtInsertPos_le_length _ _ _) hiy hcnt, ← hb]
    exact List.insertIdx_eraseIdx_getElem hi

/-- Unchanged words of length `n` are returned directly by `vtDecode`. -/
@[simp, scoped grind =]
theorem vtDecode_of_length_eq {n a : ℕ} {y : List Bool} (hy : y.length = n) :
    vtDecode n a y = y := by
  simp [vtDecode, hy]

/-- `vtDecode` recovers every codeword `x ∈ vtCode n a` after erasing index `i` (covering both
valid single deletions `i < x.length` and the unchanged case `x.length ≤ i`). -/
@[scoped grind =]
theorem vtDecode_eraseIdx {n a : ℕ} {x : List Bool} (hx : x ∈ vtCode n a) (i : ℕ) :
    vtDecode n a (x.eraseIdx i) = x := by
  by_cases hi : i < x.length
  · have hne : (x.eraseIdx i).length ≠ n := by
      have hxlen : x.length = n := hx.1
      rw [List.length_eraseIdx_of_lt hi]
      omega
    simp [vtDecode, hne, vtDecodeDeletion_eraseIdx hx hi]
  · rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt hi)]
    exact vtDecode_of_length_eq hx.1

/-- One-block recovery under `Channel.deletion 1 n`: every finite output of a single codeword
`x ∈ vtCode n a` decodes back to `x`. -/
theorem vtDecode_eq_of_mem_outputs_deletion {n a : ℕ} {x y : List Bool}
    (hx : x ∈ vtCode n a) (hy : WordSchema.fin y ∈ (Channel.deletion 1 n).outputs (.fin x)) :
    vtDecode n a y = x := by
  rw [Channel.outputs_deletion_one_of_length_le hx.1.le] at hy
  rcases hy with h | ⟨i, _, h⟩
  · cases h
    exact vtDecode_of_length_eq hx.1
  · cases h
    exact vtDecode_eraseIdx hx i

/-- Distinct codewords in `vtCode n a` have pairwise disjoint one-block output sets under
`Channel.deletion 1 n`. -/
theorem disjoint_outputs_deletion_vtCode {n a : ℕ} {u v : List Bool}
    (hu : u ∈ vtCode n a) (hv : v ∈ vtCode n a) (huv : u ≠ v) :
    Disjoint ((Channel.deletion 1 n).outputs (.fin u))
      ((Channel.deletion 1 n).outputs (.fin v)) := by
  refine Set.disjoint_left.mpr fun z hzu hzv => ?_
  cases z with
  | inf s =>
    rw [Channel.outputs_deletion_one_of_length_le hu.1.le] at hzu
    rcases hzu with h | ⟨_, _, h⟩ <;> cases h
  | fin y =>
    exact huv ((vtDecode_eq_of_mem_outputs_deletion hu hzu).symm.trans
      (vtDecode_eq_of_mem_outputs_deletion hv hzv))

/-! ### Finiteness and pigeonhole lower bound -/

/-- Every Varshamov-Tenengolts code `vtCode n a` is finite. -/
theorem finite_vtCode (n a : ℕ) : (vtCode n a).Finite :=
  (List.finite_length_eq Bool n).subset fun _ h => h.1

/-- Elementary division-free pigeonhole lower bound on Varshamov-Tenengolts code size: some
residue class `a < n + 1` satisfies `2 ^ n ≤ (n + 1) * (vtCode n a).ncard`. (This is the
existential pigeonhole counterpart of [Sloane2002, §2, Optimality, eq. (10), p. 7], which
specializes to `a = 0` via Corollary 2.3(iii), eq. (9).) -/
theorem exists_mul_ncard_vtCode_ge (n : ℕ) :
    ∃ a < n + 1, 2 ^ n ≤ (n + 1) * (vtCode n a).ncard := by
  have hS : {w : List Bool | w.length = n}.Finite := List.finite_length_eq Bool n
  set s := hS.toFinset
  set t := Finset.range (n + 1)
  set f : List Bool → ℕ := fun w => vtChecksum w % (n + 1)
  have hs_card : s.card = 2 ^ n := by
    rw [← Set.ncard_eq_toFinset_card _ hS]
    simpa using Cslib.ForMathlib.List.ncard_setOf_length_eq Bool n
  have hf : ∀ w ∈ s, f w ∈ t := fun w _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos n))
  have ht : t.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image t (fun b => (s.filter fun w => f w = b).card) ht
  have ha_lt : a < n + 1 := Finset.mem_range.mp ha
  have hle : 2 ^ n ≤ (n + 1) * (s.filter fun w => f w = a).card := by
    calc 2 ^ n = s.card := hs_card.symm
      _ = ∑ b ∈ t, (s.filter fun w => f w = b).card := Finset.card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _b ∈ t, (s.filter fun w => f w = a).card := Finset.sum_le_sum fun b hb => hmax b hb
      _ = (n + 1) * (s.filter fun w => f w = a).card := by simp [t]
  have hcoe : ((s.filter fun w => f w = a : Finset (List Bool)) : Set (List Bool)) =
      vtCode n a := by
    ext w
    simp [s, f, mem_vtCode, Nat.mod_eq_of_lt ha_lt]
  refine ⟨a, ha_lt, ?_⟩
  rwa [← hcoe, Set.ncard_coe_finset]

end Cslib.Language
