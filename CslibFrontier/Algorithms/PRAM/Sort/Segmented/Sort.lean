/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Geometry
public import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Pipeline
import CslibFrontier.Algorithms.PRAM.Sort.Segmented.Representatives

/-!
# Segmented sorting by backward links

A common program, depending just on `D` and `R`, sorts disjoint sequences of
length at most `2 ^ R` in arbitrary physical slots. The input is one key, one
logical position and one backward link per slot. Each real key carries its slot
modulo `D`. A link at position zero can lead to any slot in the array.
The machine allocates no padding. The output at each slot is the head,
the count from that key to the end (inclusive), and the two neighbors
in the sorted segment. A missing neighbor has key zero.

## Main results

* `sort_spec` is the composable table trace, from any contents of the scratch.
* `program_spec` supplies a bounded-word execution in `6 + 16 * R` barriers
  on at most `D * (3 * R + 4)` lanes. The layout has `15 * D * (R + 1)` cells.
-/

public section

namespace Cslib.PRAM.Segmented

open Algorithms.Cole.Segmented
open WordRAM (Fits)

variable {D R w P M : ℕ} {A : Layout D R} {S : Image}

/-- Columns in storage order. -/
def names (R : ℕ) : List (Column R) := fields ×ˢ List.finRange (R + 1)

theorem mem_names (a : Column R) : a ∈ names R :=
  List.mem_product.2 ⟨mem_fields _, List.mem_finRange _⟩

theorem length_names (R : ℕ) : (names R).length = 15 * (R + 1) := by
  rw [names, List.length_product, List.length_finRange]
  rfl

/-- Assign the geometry of every block and run the pipeline. -/
def sort (D R : ℕ) : List (List (Batch (Column R))) :=
  [Geometry.start D R] ++
    (List.range R).map (Geometry.jump D R) ++ [Geometry.sendAll D R] ++ pipeline D R

theorem sort_length (D R : ℕ) : (sort D R).length = 6 + 16 * R := by
  simp [sort, pipeline_length]
  omega

/-- The three inputs referred to by their addresses. -/
@[expose] def Input (ρ : Column R → ℕ → ℕ) (A : Layout D R) : Prop :=
  Source (fun a h => ρ (col a h)) A

/-- All four output words refer to the original slot's segment. -/
@[expose] def Sorted (A : Layout D R) (σ : Column R → ℕ → ℕ) : Prop :=
  ∀ p i, i < D → σ (col (.work p) R) i = part p (A.all R (A.node R i)) (A.key i)

private theorem sort_trace (W : Width D w) (pow : Fits w (2 ^ R)) (H : Source S A) :
    Trace D R w S (sort D R) (state A (3 * R)) := by
  have jumps : Trace D R w (Geometry.prepared S A 0)
      ((List.range R).map (Geometry.jump D R)) (Geometry.prepared S A R) :=
    Batch.Run.range (view := fun k => view (Geometry.prepared S A k))
      (fun _ hk => Geometry.jump_spec W H hk)
  let B := Geometry.prepared S A R
  have run := pipeline_spec W A (fun p => B (.work p)) (fun p => B (.sent p))
    (fun b => B (.cut b)) (B .cross)
  exact (((Geometry.begin_spec W pow H).run.append jumps).append
    (Geometry.sendAll_spec W A S).run).append run

/-- Sort correctly from an arbitrary initial view satisfying the layout contract. -/
theorem sort_spec {ρ : Column R → ℕ → ℕ} (W : Width D w) (pow : Fits w (2 ^ R))
    (H : Input ρ A) :
    Batch.Run (rows D) w (lanes D R) mergeSteps mergeRegs ρ
      (sort D R) (view (state A (3 * R))) := by
  let B : Image := fun a h => ρ (col a h)
  have eq : view B = ρ := by
    funext ⟨a, k⟩
    have he : (col a k : Column R) = (a, k) :=
      Prod.ext rfl (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt)))
    exact congrArg ρ he
  exact eq ▸ sort_trace (S := B) W pow H

theorem sorted_state (A : Layout D R) : Sorted A (view (state A (3 * R))) :=
  fun p i _ => (congrFun (lookup _ _ le_rfl) i).trans (root A p i)

private theorem size_of_tables (T : Tables (ι := Column R) (rows D) M) :
    15 * (R + 1) * D ≤ M := by
  let cell (x : Fin (names R).length × Fin D) := (T.block ((names R).get x.1)).cell x.2
  have nodup : (names R).Nodup := nodup_fields.product (List.nodup_finRange _)
  have inj : Function.Injective cell := by
    intro x y eq
    obtain ⟨same, slot⟩ := T.cell_eq_iff.mp eq
    exact Prod.ext (nodup.get_inj_iff.mp same) (Fin.ext slot)
  simpa only [Fintype.card_prod, Fintype.card_fin, length_names] using
    Fintype.card_le_of_injective cell inj

/-- A concrete segmented sort in the supplied columns. A key already witnesses that
`2 ^ R` fits when the input is nonempty. On an empty input no expression is evaluated. -/
theorem program_spec {ρ : Column R → ℕ → ℕ} {T : Tables (rows D) M}
    {memory : Memory M w} (H : Input ρ A) (capacity : lanes D R ≤ P)
    (width : M ≤ 2 ^ w) (holds : T.Holds ρ memory) :
    (T.batches (sort D R) : Program P).FramedSpec .crew memory
      (⋃ bs ∈ sort D R, T.targets bs)
      (traceLimit (6 + 16 * R) (lanes D R) M)
      (fun after => ∃ σ, T.Holds σ after ∧ Sorted A σ) := by
  have run : Batch.Run (rows D) w (lanes D R) mergeSteps mergeRegs ρ
      (sort D R) (view (state A (3 * R))) := by
    rcases Nat.eq_zero_or_pos D with rfl | pos
    · have big := Nat.lt_two_pow_self (n := max 4 (2 ^ R))
      have W : Width 0 (max 4 (2 ^ R)) :=
        ⟨WordRAM.fits_zero _, (le_max_left ..).trans_lt big⟩
      exact (sort_spec W ((le_max_right ..).trans_lt big) H).of_zero_lanes
    have space : 15 * D ≤ 2 ^ w := (Nat.mul_le_mul_right D
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R))).trans ((size_of_tables T).trans width)
    have W : Width D w := ⟨by unfold Fits; omega, by unfold Fits; omega⟩
    have fit : Fits w (A.key 0) := by
      rw [← H.key 0 pos, ← holds _ ⟨0, pos⟩]
      exact (memory _).property
    exact sort_spec W (fit.of_le (A.lower _ pos)) H
  exact (Tables.batches_spec capacity width holds run .crew (sort_length D R).le).mono
    subset_rfl le_rfl (fun _ h => ⟨_, h, sorted_state A⟩)

end Cslib.PRAM.Segmented
