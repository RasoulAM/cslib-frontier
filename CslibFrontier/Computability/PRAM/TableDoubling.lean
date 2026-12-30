/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.TableStage
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling

/-!
# Pointer doubling on tables

A round of pointer doubling on a table of values and a table of pointers replaces every
value by its combination with the value its pointer names, and every pointer by the
pointer of its pointer. Both are read before the round, so a round is one stage of two
fills (`doubleStage`).

For distinct tables, consider a common prefix closed under the pointers. After `R` rounds
the pointer of `x` in this prefix is `2 ^ R` steps along the pointers. The value of `x` is
`Cslib.FunctionalGraph.Doubling.window` of the original values over the `2 ^ R` entries
`x, P[x], P[P[x]], …`. With the minimum this is the least of them
(`Doubling.isLeast_window_min`). The machine safety results cover every row of two
equal-length tables and require the indices to fit a word.

## Main definitions

* `Cslib.PRAM.TableTerm.min`: the smaller of two terms.
* `Cslib.PRAM.doubleStage`: one round of pointer doubling.

## Main results

* `Cslib.PRAM.stagesView_doubleStage_ptr`, `Cslib.PRAM.stagesView_doubleStage`: the
  pointers and the values after `R` rounds.
* `Cslib.PRAM.stagesSafe_doubleStage`: stage safety from pointer closure, safety of the
  combined term in every round and bounds on resources.
* `Cslib.PRAM.stagesSafe_doubleStage_min`: the minimum needs no further data bounds.
-/

public section

namespace Cslib.PRAM

open WordRAM (Fits)
open Cslib.FunctionalGraph

variable {w : ℕ} {ι : Type*} {len : ι → ℕ}

namespace TableTerm

/-- The smaller of two terms. -/
@[expose] def min (s t : TableTerm ι) : TableTerm ι :=
  ite (lt s t) s t

theorem den_min (ρ : ι → ℕ → ℕ) (s t : TableTerm ι) :
    (min s t).den ρ = Min.min (s.den ρ) (t.den ρ) := by
  change (if (if s.den ρ < t.den ρ then 1 else 0) = 0 then t.den ρ else s.den ρ) = _
  rcases Nat.lt_or_ge (s.den ρ) (t.den ρ) with h | h
  · simp only [h, ↓reduceIte, one_ne_zero]
    exact (Nat.min_eq_left h.le).symm
  · simp only [Nat.not_lt.2 h, ↓reduceIte]
    exact (Nat.min_eq_right h).symm

theorem safe_min {ρ : ι → ℕ → ℕ} {s t : TableTerm ι} (hs : s.Safe len w ρ)
    (ht : t.Safe len w ρ) : (min s t).Safe len w ρ := by
  refine ⟨⟨hs, ht⟩, ?_⟩
  split_ifs
  exacts [ht, hs]

/-- New value of a row in a pointer-doubling round. -/
@[expose] def doubleValue (op : TableTerm ι → TableTerm ι → TableTerm ι) (val ptr : ι)
    (x : ℕ) : TableTerm ι :=
  op (.get val (.lit x)) (.get val (.get ptr (.lit x)))

end TableTerm

/-- One round of pointer doubling on the values `val` along the pointers `ptr`: `val[x]`
becomes `op val[x] val[ptr[x]]` and `ptr[x]` becomes `ptr[ptr[x]]`, both read before the
round. -/
@[expose] def doubleStage (len : ι → ℕ) (op : TableTerm ι → TableTerm ι → TableTerm ι)
    (val ptr : ι) : List (Fill len) :=
  [⟨val, fun x => TableTerm.doubleValue op val ptr x⟩,
    ⟨ptr, fun x => .get ptr (.get ptr (.lit x))⟩]

variable {op : TableTerm ι → TableTerm ι → TableTerm ι} {val ptr : ι} {N : ℕ}

private theorem nodup_doubleStage (hne : val ≠ ptr) :
    ((doubleStage len op val ptr).map Fill.table).Nodup := by
  simpa [doubleStage] using hne

/-- After `R` rounds of pointer doubling, `ptr[x]` is `2 ^ R` steps along the pointers.
It is enough that the first `N` entries are closed under the pointers. -/
theorem stagesView_doubleStage_ptr (hne : val ≠ ptr) (hptr : N ≤ len ptr) {ρ : ι → ℕ → ℕ}
    (hρ : ∀ x < N, ρ ptr x < N) (R : ℕ) {x : ℕ} (hx : x < N) :
    stagesView ρ (List.replicate R (doubleStage len op val ptr)) ptr x = (ρ ptr)^[2 ^ R] x := by
  induction R generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ', stagesView_append]
    refine (stageView_of_mem _ (nodup_doubleStage hne)
      (List.mem_cons_of_mem _ List.mem_cons_self) ⟨x, hx.trans_le hptr⟩).trans ?_
    change stagesView ρ _ ptr (stagesView ρ _ ptr x) = _
    rw [ih hx, ih (Set.MapsTo.iterate (s := Set.Iio N) hρ (2 ^ r) hx),
      ← Function.iterate_add_apply, pow_succ, Nat.mul_two]

/-- **Pointer doubling.** After `R` rounds, `val[x]` combines the first values at the
`2 ^ R` entries `x, ptr[x], ptr[ptr[x]], …`. The law for `op` is needed only on the two
lookups used for rows in the prefix. -/
theorem stagesView_doubleStage {f : ℕ → ℕ → ℕ}
    (hop : ∀ (σ : ι → ℕ → ℕ) (x : ℕ), x < N →
      (TableTerm.doubleValue op val ptr x).den σ =
        f (σ val x) (σ val (σ ptr x)))
    (hne : val ≠ ptr) (hval : N ≤ len val) (hptr : N ≤ len ptr) {ρ : ι → ℕ → ℕ}
    (hρ : ∀ x < N, ρ ptr x < N) (R : ℕ) {x : ℕ} (hx : x < N) :
    stagesView ρ (List.replicate R (doubleStage len op val ptr)) val x =
      Doubling.window f (ρ ptr) (ρ val) R x := by
  induction R generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ', stagesView_append]
    refine (stageView_of_mem _ (nodup_doubleStage hne) List.mem_cons_self
      ⟨x, hx.trans_le hval⟩).trans ?_
    rw [hop _ _ hx]
    rw [ih hx, stagesView_doubleStage_ptr hne hptr hρ r hx,
      ih (Set.MapsTo.iterate (s := Set.Iio N) hρ (2 ^ r) hx)]
    rfl

/-- For two distinct tables of length `N`, check the pointer range, index width and
resource bounds. In each round the combined term must be safe when its arguments are. -/
theorem stagesSafe_doubleStage {L steps registers : ℕ} (hne : val ≠ ptr)
    (hval : len val = N) (hptr : len ptr = N) (hL : N + N ≤ L) (hN : N ≤ 2 ^ w)
    (hsteps : 5 ≤ steps) (hregisters : 2 ≤ registers) {ρ : ι → ℕ → ℕ}
    (hρ : ∀ x < N, ρ ptr x < N) (R : ℕ)
    (hop : ∀ r < R, ∀ x : Fin (len val),
      (TableTerm.get val (.lit x)).Safe len w
          (stagesView ρ (List.replicate r (doubleStage len op val ptr))) →
        (TableTerm.get val (.get ptr (.lit x))).Safe len w
          (stagesView ρ (List.replicate r (doubleStage len op val ptr))) →
        (TableTerm.doubleValue op val ptr x).Safe len w
          (stagesView ρ (List.replicate r (doubleStage len op val ptr))))
    (hbound : ∀ x : Fin (len val),
      (TableTerm.doubleValue op val ptr x).steps ≤ steps ∧
        (TableTerm.doubleValue op val ptr x).registers ≤ registers) :
    StagesSafe w L steps registers ρ (List.replicate R (doubleStage len op val ptr)) := by
  induction R with
  | zero => trivial
  | succ r ih =>
    have hjump (y : ℕ) (hy : y < N) :
        stagesView ρ (List.replicate r (doubleStage len op val ptr)) ptr y < N := by
      rw [stagesView_doubleStage_ptr hne hptr.ge hρ r hy]
      exact Set.MapsTo.iterate (s := Set.Iio N) hρ (2 ^ r) hy
    have hlit (y : ℕ) (hy : y < N) : Fits w y := lt_of_lt_of_le hy hN
    rw [List.replicate_succ']
    refine stagesSafe_append.2 ⟨ih fun k hk => hop k (hk.trans r.lt_succ_self),
      ⟨nodup_doubleStage hne, ?_, fun f hf x => ?_, fun f hf x => ?_, fun f hf x => ?_⟩, trivial⟩
    · simp [doubleStage, hval, hptr, hL]
    · rcases List.mem_pair.1 hf with rfl | rfl
      · have hx : x.val < N := hval ▸ x.isLt
        exact hop r r.lt_succ_self x ⟨hlit x hx, x.isLt⟩
          ⟨⟨hlit x hx, hx.trans_eq hptr.symm⟩, (hjump x hx).trans_eq hval.symm⟩
      · have hx : x.val < N := hptr ▸ x.isLt
        exact ⟨⟨hlit x hx, x.isLt⟩, (hjump x hx).trans_eq hptr.symm⟩
    · rcases List.mem_pair.1 hf with rfl | rfl
      · exact (hbound x).1
      · exact hsteps
    · rcases List.mem_pair.1 hf with rfl | rfl
      · exact (hbound x).2
      · exact hregisters

/-- For two distinct tables of length `N` with indices fitting a word, a minimum round
uses at most `N + N` lanes with terms bounded by 14 steps and 3 registers. Only the
pointers need to stay in range. -/
theorem stagesSafe_doubleStage_min {L steps registers : ℕ} (hne : val ≠ ptr)
    (hval : len val = N) (hptr : len ptr = N) (hL : N + N ≤ L) (hN : N ≤ 2 ^ w)
    (hsteps : 14 ≤ steps) (hregisters : 3 ≤ registers) {ρ : ι → ℕ → ℕ}
    (hρ : ∀ x < N, ρ ptr x < N) (R : ℕ) :
    StagesSafe w L steps registers ρ
      (List.replicate R (doubleStage len TableTerm.min val ptr)) :=
  stagesSafe_doubleStage hne hval hptr hL hN (by omega) (by omega) hρ R
    (fun _ _ _ => TableTerm.safe_min) fun _ => ⟨hsteps, hregisters⟩

end Cslib.PRAM
