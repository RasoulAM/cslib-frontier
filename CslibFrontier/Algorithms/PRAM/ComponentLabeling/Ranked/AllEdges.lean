/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.PRAM.Sort.ColeHeads
public import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.Storage
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.ParallelEdges
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.Ranked.SortSpace
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# A ranked graph program with loops and parallel records

The first stable sort generates the enable flags of the ranked graph
machine. Its scratch is a prefix of the adjacency workspace. The original
order of the endpoint arrays is preserved, including the loop slots.
-/

public section

namespace Cslib.PRAM.ComponentLabeling.Ranked

open WordRAM (Fits)
open Algorithms.ChongHanLam.Dyadic (height)

variable {n m M P H w : ℕ} {memory : Memory M w} {T : Tables (size n m H) M}
  {lv rv : Fin m → Fin n} {ends : Fin m → Sym2 (Fin n)} {U : Set (Fin M)}

/-- Both endpoint arrays in rank order. -/
@[expose] def Endpoints (T : Tables (size n m H) M) (lv rv : Fin m → Fin n)
    (memory : Memory M w) : Prop :=
  (∀ e : Fin m, (memory ((T.block (.inl .left)).cell e)).val = lv e) ∧
    ∀ e : Fin m, (memory ((T.block (.inl .right)).cell e)).val = rv e

private def orderedPair (n : ℕ) (x y : Expr) : Expr :=
  .bin .add (.bin .add (.bin .mul x (.literal n)) y) (.literal 1)

private def keyCode (T : Tables (size n m H) M) (e : Fin m) : Expr :=
  let x := Expr.readAt ((T.block (.inl .left)).cell e)
  let y := Expr.readAt ((T.block (.inl .right)).cell e)
  .select (.equal x y) (.literal 0)
    (.select (.less x y) (orderedPair n x y) (orderedPair n y x))

private theorem orderedPair_eval {x y : Fin n} {a b : Expr} (hn : Fits w n)
    (hnn : Fits w (n * n)) (ha : Evaluates memory a x.val 2 1)
    (hb : Evaluates memory b y.val 2 1) :
    Evaluates memory (orderedPair n a b) (x.val * n + y.val + 1) 9 2 := by
  have fit := hnn.of_le (List.mul_add_lt_sq x.isLt y.isLt)
  have one := hn.of_le (Nat.zero_lt_of_lt x.isLt)
  have h := ha.bin (op := .mul) (.literal memory hn) (fit.of_le (by
    rw [WordRAM.BinOp.eval]
    omega))
  have v := h.bin (op := .add) hb (fit.of_le (Nat.le_succ _))
  exact v.bin (op := .add) (.literal memory one) fit

private theorem key_eval (hw : bits n m ≤ w) (addr : M ≤ 2 ^ w) (data : Endpoints T lv rv memory)
    (e : Fin m) : Evaluates memory (keyCode T e) (key lv rv e) 21 2 := by
  have hn := (radix_fit hw).of_le (show n ≤ radix n m by have := size_le n m; unfold radix; omega)
  have hnn : Fits w (n * n) := (pair_lt hw).trans_le base_le
  have one := hn.of_le (Nat.zero_lt_of_lt (lv e).isLt)
  have left := Evaluates.readAt memory ((T.block (.inl .left)).cell e) (Fin.val_lt_of_le _ addr)
  have right := Evaluates.readAt memory ((T.block (.inl .right)).cell e) (Fin.val_lt_of_le _ addr)
  rw [data.1] at left
  rw [data.2] at right
  unfold keyCode key pair
  refine (left.equal right one).select (t₂ := 15) (r₂ := 2) ?_
  by_cases eq : (lv e).val = (rv e).val
  · simp only [eq, ↓reduceIte, one_ne_zero]
    exact (Evaluates.literal _ (Nat.two_pow_pos w)).mono (by decide) (by decide)
  · simp only [eq, ↓reduceIte]
    refine (left.less right).select (t₂ := 9) (r₂ := 2) ?_
    rcases lt_or_ge (lv e).val (rv e).val with lt | ge
    · simp only [lt, ↓reduceIte, one_ne_zero, min_eq_left lt.le, max_eq_right lt.le]
      exact orderedPair_eval hn hnn left right
    · simp only [Nat.not_lt.2 ge, ↓reduceIte, min_eq_right ge, max_eq_left ge]
      exact orderedPair_eval hn hnn right left

/-- Produce the flags of the reduced graph. -/
private def enable (T : Tables (size n m H) M) : Program P :=
  Cole.headProgram (edgeScratch T) (T.block (.inl .mark)) (keyCode T) (n * n)

/-- One program for every multigraph in rank order, including disabled loops. -/
def allEdges (T : Tables (size n m H) M) : Program P := (enable T).seq (program T)

/-- Time and storage of enabling, marking and labeling. -/
@[expose] def allLimit (n m M : ℕ) : Usage :=
  (Cole.headLimit m M 21 2).thenDo (limit n m (height n m) M)

/-- Only the enable column and sorting scratch are modified by the prefix. -/
private def enableCells (T : Tables (size n m H) M) : Set (Fin M) :=
  Set.range (T.block (.inl .scratch)).cell ∪ Set.range (T.block (.inl .mark)).cell

private theorem enable_spec (hw : bits n m ≤ w) (hp : workers n m ≤ P)
    (addr : M ≤ 2 ^ w) (data : Endpoints T lv rv memory) :
    (enable T : Program P).FramedSpec .crew memory (enableCells T) (Cole.headLimit m M 21 2)
      (fun out => Input lv rv (Cole.heads (key lv rv)) (T.read out)) := by
  have pack : n * n * Cole.padded m + Cole.padded m ≤ 2 ^ w :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (pair_lt hw))) _).trans
      (packing hw)
  refine (Cole.headProgram_spec (edgeScratch T) (T.block (.inl .mark)) memory
    (edge_workers hp) addr pack (key_le lv rv) 21 2 (key_eval hw addr data)).mono
    (Set.union_subset_union_left _ (edgeScratch_subset T)) le_rfl
    (fun _ done => done) |>.withFrame.map ?_
  rintro out ⟨frame, flags⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have dis : Disjoint (enableCells T) (Set.range (T.block (.inl .left)).cell) :=
      Disjoint.union_left (T.disjoint (by simp)) (T.disjoint (by simp))
    rw [← data.1 e, ← frame.eqOn dis ⟨e, rfl⟩]
    exact (T.holds_read out _ _).symm
  · have dis : Disjoint (enableCells T) (Set.range (T.block (.inl .right)).cell) :=
      Disjoint.union_left (T.disjoint (by simp)) (T.disjoint (by simp))
    rw [← data.2 e, ← frame.eqOn dis ⟨e, rfl⟩]
    exact (T.holds_read out _ _).symm
  · have h := (T.holds_read out (.inl .mark) e).symm.trans (flags e)
    rw [h]
    exact Nat.one_ne_zero.ite_ne_right_iff

/-- Mark precisely the forest slots and give flat labels for the full graph. -/
theorem allEdges_spec {T : Tables (size n m (height n m)) M}
    (hw : bits n m ≤ w) (hp : workers n m ≤ P) (addr : M ≤ 2 ^ w)
    (within : ∀ a, Set.range (T.block a).cell ⊆ U)
    (edge : ∀ e, ends e = s(lv e, rv e)) (data : Endpoints T lv rv memory) :
    (allEdges T : Program P).FramedSpec .crew memory U (allLimit n m M)
      (Output T ends Finset.univ) := by
  refine (enable_spec hw hp addr data).seqWithin
    (Set.union_subset (within _) (within _)) ?_
  intro mem input
  refine (program_spec (bounds hw hp addr) within (graph_heads edge) (T.holds_read mem)
    input).map ?_
  rintro out ⟨marks, lab, read, flat, same⟩
  exact ⟨fun e => by rw [marks e, forest_heads edge], lab, read, flat,
    fun x y => (same x y).trans (joins_heads edge)⟩

theorem allLimit_time (n m M : ℕ) : (allLimit n m M).time ≤ 629000 * logSize n m := by
  have depth : Nat.clog 2 m ≤ logSize n m := Nat.clog_mono_right _ (by omega)
  have := log_pos n m
  have := limit_time n m M
  simp only [allLimit, Usage.thenDo, Cole.headLimit, Cole.permutationLimit_time]
  omega

theorem permutation_space (n m M t : ℕ) :
    (Cole.permutationLimit m M t 2).liveWords ≤ M + registers n m := by
  have le : 112 * Cole.padded m ≤ registers n m :=
    (Nat.mul_le_mul_left _ (edge_padded n m)).trans (le_max_left ..)
  apply Cole.permutationLimit_space _ _ _ _ (by omega)
  rw [Cole.bankSize, Nat.pow_succ]
  change 56 * (Cole.padded m * 2) ≤ _
  omega

theorem allLimit_space (n m M : ℕ) :
    (allLimit n m M).liveWords ≤ M + registers n m := by
  have := permutation_space n m M 21
  have := limit_space n m M
  have := linear_le n m
  simp only [allLimit, Usage.thenDo, Cole.headLimit, max_le_iff]
  omega

end Cslib.PRAM.ComponentLabeling.Ranked
