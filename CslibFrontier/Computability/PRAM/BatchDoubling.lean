/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PRAM.TableBatch
public import CslibFrontier.Computability.PRAM.TableDoubling
public import CslibFrontier.Foundations.Combinatorics.FunctionalGraph.Doubling

/-!
# Window reductions inside batch programs

Both the pointer and accumulator are updated in place, so a fixed number
of columns suffices for an arbitrary number of rounds.
-/

public section

namespace Cslib.PRAM

theorem TableTerm.Computes.min {ι : Type*} {len : ι → ℕ} {w x y : ℕ}
    {ρ : ι → ℕ → ℕ} {e f : TableTerm ι}
    (h : e.Computes len w ρ x) (k : f.Computes len w ρ y) :
    (e.min f).Computes len w ρ (Min.min x y) :=
  ⟨TableTerm.safe_min h.1 k.1, by rw [TableTerm.den_min, h.2, k.2]⟩

namespace Batch

open Function FunctionalGraph.Doubling
open WordRAM (Fits)

variable {ι : Type*} {len : ι → ℕ} {n w t R : ℕ} {a b : ι} {ρ : ι → ℕ → ℕ}
  {op : TableTerm ι → TableTerm ι → TableTerm ι} {f : ℕ → ℕ → ℕ}

open TableTerm (doubleValue)

/-- A simultaneous accumulator and pointer update, with a lane per target row. -/
@[expose] def double (len : ι → ℕ) (op : TableTerm ι → TableTerm ι → TableTerm ι) (a b : ι) :
    List (Batch ι) :=
  [fill a (len a) (doubleValue op a b), fill b (len b) (fun i => .get b (.get b (.lit i)))]

/-- An in-place window reduction on two length-`n` columns. -/
@[expose] def reduce (n R : ℕ) (op : TableTerm ι → TableTerm ι → TableTerm ι) (a b : ι) :
    List (List (Batch ι)) :=
  List.replicate R (double (fun _ => n) op a b)

variable [DecidableEq ι]

/-- Replace accumulator and pointer columns with the results of `k` rounds. -/
@[expose] def reduced (ρ : ι → ℕ → ℕ) (a b : ι) (f : ℕ → ℕ → ℕ) (k : ℕ) : ι → ℕ → ℕ :=
  update (update ρ a (window f (ρ b) (ρ a) k)) b ((ρ b)^[2 ^ k])

private theorem reduced_val (ne : a ≠ b) (k : ℕ) :
    reduced ρ a b f k a = window f (ρ b) (ρ a) k := by
  rw [reduced, update_of_ne ne, update_self]

private theorem reduced_ptr (k : ℕ) :
    reduced ρ a b f k b = (ρ b)^[2 ^ k] := by rw [reduced, update_self]

private theorem reduce_spec (ne : a ≠ b) (ha : len a = n) (hb : len b = n)
    (width : n ≤ 2 ^ w) (closed : ∀ i < n, ρ b i < n)
    (ptrSteps : 5 ≤ t) (eval : ∀ k < R, ∀ i < n,
      let V := reduced ρ a b f k
      (TableTerm.get a (.lit i)).Computes len w V (V a i) →
      (TableTerm.get a (.get b (.lit i))).Computes len w V (V a (V b i)) →
      (doubleValue op a b i).Produces len w t 3 V (f (V a i) (V a (V b i)))) :
    Run len w (n + n) t 3 ρ (reduce n R op a b) (reduced ρ a b f R) := by
  have e : ρ = reduced ρ a b f 0 := by
    simp [reduced, window, update_eq_self]
  have code : reduce n R op a b = (List.range R).map (fun _ =>
      double (fun _ => n) op a b) := by
    rw [List.map_const', List.length_range, reduce]
  rw [code]
  conv => enter [6]; rw [e]
  refine Run.range (view := reduced ρ a b f) fun k hk => ?_
  let V := reduced ρ a b f k
  have ptr (i : ℕ) (hi : i < n) : V b i < n := by
    rw [show V b = _ from reduced_ptr k]
    exact Set.MapsTo.iterate (s := Set.Iio n) closed _ hi
  have lit (i : ℕ) (hi : i < n) := TableTerm.Computes.lit (len := len) (ρ := V)
    (show Fits w i from hi.trans_le width)
  refine pair ne ha hb width le_rfl ?_ ?_ ?_
  · intro c ca cb
    simp only [reduced, update_of_ne cb, update_of_ne ca]
  · intro i hi
    have p := (lit _ hi).get (a := b) (hi.trans_eq hb.symm)
    obtain ⟨ev, cost⟩ := eval k hk i hi ((lit _ hi).get (hi.trans_eq ha.symm))
      (p.get ((ptr _ hi).trans_eq ha.symm))
    refine ⟨ev.congr ?_, cost⟩
    rw [reduced_val ne, reduced_val ne, reduced_ptr]
    rfl
  · intro i hi
    have p := (lit _ hi).get (a := b) (hi.trans_eq hb.symm)
    refine ⟨(p.get (a := b) ((ptr _ hi).trans_eq hb.symm)).congr ?_,
      ptrSteps, Nat.le_of_ble_eq_true rfl⟩
    dsimp only [V]
    rw [reduced_ptr, reduced_ptr, pow_succ, Nat.mul_two, iterate_add_apply]

/-- The minimum only selects existing words. -/
theorem reduce_min (ne : a ≠ b) (ha : len a = n) (hb : len b = n)
    (width : n ≤ 2 ^ w) (closed : ∀ i < n, ρ b i < n) (R : ℕ) :
    Run len w (n + n) 14 3 ρ (reduce n R TableTerm.min a b) (reduced ρ a b min R) := by
  apply reduce_spec ne ha hb width closed (by decide)
  intro k _ i _ V left right
  exact ⟨left.min right, le_rfl, le_rfl⟩

/-- Sums of natural numbers grow with each doubling. It suffices to
check that the final sum fits at every slot. -/
theorem reduce_sum (ne : a ≠ b) (ha : len a = n) (hb : len b = n)
    (width : n ≤ 2 ^ w) (closed : ∀ i < n, ρ b i < n)
    (fits : ∀ i < n, Fits w (window (· + ·) (ρ b) (ρ a) R i)) :
    Run len w (n + n) 8 3 ρ (reduce n R (.bin .add) a b) (reduced ρ a b (· + ·) R) := by
  apply reduce_spec ne ha hb width closed (by decide)
  intro k hk i hi V left right
  have fit : Fits w (V a i + V a (V b i)) := by
    dsimp only [V]
    rw [reduced_val ne, reduced_ptr]
    have mono : Monotone fun j => window (· + ·) (ρ b) (ρ a) j i :=
      monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
    exact (fits i hi).of_le (mono hk)
  exact ⟨left.bin (op := .add) right fit, le_rfl, le_rfl⟩

end Batch

end Cslib.PRAM
