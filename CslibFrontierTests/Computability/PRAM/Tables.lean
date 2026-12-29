/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PRAM.TableDoubling

/-!
# Tables in shared memory: stages of fills

Three tables of two entries in a memory of six words, an instance of `Cslib.PRAM.Tables`.
The first stage fills two tables from the third, the second stage copies one of them
back, and `Cslib.PRAM.Tables.stages_spec` gives the memory afterwards. The terms use
every constructor. Two boundaries of `TableTerm.Safe` are checked: an unsafe arm that is
not selected, and an equality test on words of no bits.

Doubling tests cover aliased tables and indices that do not fit a word. The last
example checks the values, pointers and resource bounds after `R` minimum rounds.

This is a client of the table stages until a library module uses them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PRAM.Tables

open Cslib.PRAM Cslib.WordRAM Cslib.FunctionalGraph

/-- Table `a` in words `2 * a` and `2 * a + 1`. -/
def threeTables : Tables (fun _ : Fin 3 => 2) 6 where
  block a := ⟨2 * a.val, by omega⟩
  disjoint a b hab := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact Block.cells_disjoint_of_before (by change 2 * a.val + 2 ≤ 2 * b.val; omega)
    · exact (Block.cells_disjoint_of_before (by change 2 * b.val + 2 ≤ 2 * a.val; omega)).symm

/-- Entry `x` of table 1 becomes entry `x` of table 0 plus one. -/
def succFill : Fill (fun _ : Fin 3 => 2) :=
  ⟨1, fun x => .bin .add (.get 0 (.lit x)) (.lit 1)⟩

/-- Entry `x` of table 2 becomes 5 if entry `x` of table 0 is zero, and otherwise whether
that entry is one. -/
def flagFill : Fill (fun _ : Fin 3 => 2) :=
  ⟨2, fun x => .ite (.lt (.get 0 (.lit x)) (.lit 1)) (.lit 5) (.eq (.get 0 (.lit x)) (.lit 1))⟩

/-- Table 0 becomes table 1. -/
def copyFill : Fill (fun _ : Fin 3 => 2) :=
  ⟨0, fun x => .get 1 (.lit x)⟩

example {w P : ℕ} {memory : Memory 6 w} (width : 6 ≤ 2 ^ w) (lanes : 4 ≤ P)
    {ρ : Fin 3 → ℕ → ℕ} (holds : threeTables.Holds ρ memory)
    (fits : ∀ x : Fin 2, Fits w (ρ 0 x + 1)) (rule : WriteRule) :
    ∃ out, (threeTables.stages [[succFill, flagFill], [copyFill]] : Program P).run rule memory =
        some out ∧
      (∀ x : Fin 2, (out.memory (threeTables.block 0 |>.cell x)).val = ρ 0 x + 1) ∧
      out.usage.time ≤ 32 := by
  have small (k : ℕ) (hk : k < 6) : Fits w k := lt_of_lt_of_le hk width
  have index (x : Fin 2) : (TableTerm.get (0 : Fin 3) (.lit x)).Safe (fun _ => 2) w ρ :=
    ⟨small x (by omega), x.isLt⟩
  have first : StageSafe w 4 13 3 ρ [succFill, flagFill] := by
    refine ⟨by decide, by decide, fun f hf x => ?_, fun f hf x => ?_, fun f hf x => ?_⟩
    · rcases List.mem_pair.1 hf with rfl | rfl
      · exact ⟨index x, small 1 (by decide), fits x⟩
      · refine ⟨⟨index x, small 1 (by decide)⟩, ?_⟩
        split_ifs
        exacts [⟨index x, small 1 (by decide), small 1 (by decide)⟩, small 5 (by decide)]
    · rcases List.mem_pair.1 hf with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    · rcases List.mem_pair.1 hf with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have second : StageSafe w 4 13 3 (stageView ρ [succFill, flagFill]) [copyFill] := by
    refine ⟨by decide, by decide, fun f hf x => ?_, fun f hf x => ?_, fun f hf x => ?_⟩
    · obtain rfl := List.mem_singleton.1 hf
      exact ⟨small x (by omega), x.isLt⟩
    · obtain rfl := List.mem_singleton.1 hf
      exact Nat.le_of_ble_eq_true rfl
    · obtain rfl := List.mem_singleton.1 hf
      exact Nat.le_of_ble_eq_true rfl
  obtain ⟨out, run, -, cost, final⟩ := threeTables.stages_spec (P := P)
    [[succFill, flagFill], [copyFill]] lanes width holds ⟨first, second, trivial⟩ rule
  refine ⟨out, run, fun x => (final 0 x).trans ?_, cost.1⟩
  exact (stageView_of_mem _ (by decide) (List.mem_singleton_self copyFill) x).trans
    (stageView_of_mem ρ (by decide) (List.mem_cons_self (a := succFill)) x)

-- An unsafe arm that is not selected does not make a term unsafe.
example {w : ℕ} {ρ : Fin 3 → ℕ → ℕ} :
    (TableTerm.ite (.lit 0) (.get 2 (.lit 7)) (.lit 0)).Safe (fun _ : Fin 3 => 2) w ρ :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩

-- The result one of an equality test fits no word of no bits.
example {ρ : Fin 3 → ℕ → ℕ} :
    ¬(TableTerm.eq (.lit 0) (.lit 0)).Safe (fun _ : Fin 3 => 2) 0 ρ :=
  fun h => Nat.lt_irrefl 1 h.2.2

-- Aliasing still creates two fills. The view takes the first, so the second fails
-- to square the pointer at row 1. The stage also violates exclusive destinations.
private def flipView (_ : Unit) (x : ℕ) : ℕ := 1 - x

private def aliased := doubleStage (fun _ => 2) TableTerm.min () ()

example : aliased.length = 2 ∧ stageView flipView aliased () 1 = 0 ∧
    flipView () (flipView () 1) = 1 ∧ ¬ StageSafe 2 4 20 3 flipView aliased := by
  refine ⟨rfl, ?_, rfl, fun h => ?_⟩
  · simp [aliased, doubleStage, stageView, TableTerm.den_min, TableTerm.den, flipView]
  · simpa [aliased, doubleStage] using h.apart

-- Every pointer is in range, but literal index 1 does not fit a zero-bit word.
example : let ρ : Bool → ℕ → ℕ := fun _ _ => 0
    (∀ x < 2, ρ true x < 2) ∧
      ¬ StageSafe 0 4 20 3 ρ (doubleStage (fun _ => 2) TableTerm.min false true) := by
  refine ⟨fun _ _ => Nat.zero_lt_succ 1, fun h => ?_⟩
  have hp := h.safe _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨1, by decide⟩
  exact (Nat.lt_irrefl 1) hp.1.1

-- Doubling the values of table 0 along the pointers of table 1.
example {w P : ℕ} {memory : Memory 6 w} (width : 6 ≤ 2 ^ w) (lanes : 4 ≤ P)
    {ρ : Fin 3 → ℕ → ℕ} (holds : threeTables.Holds ρ memory) (hρ : ∀ x < 2, ρ 1 x < 2)
    (R : ℕ) (rule : WriteRule) :
    ∃ out, (threeTables.stages (List.replicate R (doubleStage _ TableTerm.min 0 1)) :
        Program P).run rule memory = some out ∧
      out.usage ≤ ⟨R * 23, R * 89, 22⟩ ∧
      ∀ x : Fin 2, (out.memory (threeTables.block 1 |>.cell x)).val = (ρ 1)^[2 ^ R] x ∧
        IsLeast ((fun k => ρ 0 ((ρ 1)^[k] x)) '' Set.Iio (2 ^ R))
          (out.memory (threeTables.block 0 |>.cell x)).val := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨out, run, -, cost, final⟩ := threeTables.stages_spec (P := P) _ lanes width holds
    (stagesSafe_doubleStage_min (N := 2) hne rfl rfl le_rfl
      (le_trans (by decide) width) le_rfl le_rfl hρ R) rule
  refine ⟨out, run, by simpa using cost, fun x => ⟨?_, ?_⟩⟩
  · rw [final 1 x, stagesView_doubleStage_ptr hne le_rfl hρ R x.isLt]
  rw [final 0 x, stagesView_doubleStage (op := TableTerm.min) (f := min)
    (fun σ _ _ => TableTerm.den_min σ _ _) hne le_rfl le_rfl hρ R x.isLt]
  exact Doubling.isLeast_window_min _ _ R _

end CslibFrontierTests.PRAM.Tables
