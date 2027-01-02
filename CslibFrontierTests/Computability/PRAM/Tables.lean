/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PRAM.BatchDoubling
import CslibFrontier.Computability.PRAM.TableAssignment

/-!
# Tables in shared memory, fills and guarded stores

Three tables of two entries in a memory of six words, an instance of `Cslib.PRAM.Tables`.
The first stage fills two tables from the third, the second stage copies one of them
back, and `Cslib.PRAM.Tables.batches_spec` gives the memory afterwards. The terms use
every constructor. Two boundaries of `TableTerm.Safe` are checked: an unsafe arm that is
not selected, and an equality test on words of no bits.

A guarded scatter leaves a hole untouched and skips two invalid stores.
Doubling tests cover aliased tables and indices that do not fit a word. The last
example checks the values, pointers and resource bounds after `R` minimum rounds.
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
private def succTerm (x : ℕ) : TableTerm (Fin 3) :=
  .bin .add (.get 0 (.lit x)) (.lit 1)

/-- Entry `x` of table 2 becomes 5 if entry `x` of table 0 is zero, and otherwise whether
that entry is one. -/
private def flagTerm (x : ℕ) : TableTerm (Fin 3) :=
  .ite (.lt (.get 0 (.lit x)) (.lit 1)) (.lit 5) (.eq (.get 0 (.lit x)) (.lit 1))

/-- Table 0 becomes table 1. -/
private def copyTerm (x : ℕ) : TableTerm (Fin 3) := .get 1 (.lit x)

example {w P : ℕ} {memory : Memory 6 w} (width : 6 ≤ 2 ^ w) (lanes : 4 ≤ P)
    {ρ : Fin 3 → ℕ → ℕ} (holds : threeTables.Holds ρ memory)
    (fits : ∀ x : Fin 2, Fits w (ρ 0 x + 1)) (rule : WriteRule) :
    ∃ out, (threeTables.batches [[Batch.fill 1 2 succTerm, Batch.fill 2 2 flagTerm],
        [Batch.fill 0 2 copyTerm]] : Program P).run rule memory = some out ∧
      (∀ x : Fin 2, (out.memory (threeTables.block 0 |>.cell x)).val = ρ 0 x + 1) ∧
      out.usage.time ≤ 24 := by
  let σ := fun a x => if a = 1 then ρ 0 x + 1 else if a = 2 then (flagTerm x).den ρ else ρ a x
  have small (k : ℕ) (hk : k < 6) : Fits w k := lt_of_lt_of_le hk width
  have index (x : ℕ) (hx : x < 2) :
      (TableTerm.get (0 : Fin 3) (.lit x)).Safe (fun _ => 2) w ρ :=
    ⟨small x (by omega), hx⟩
  have two : 2 ≤ 2 ^ w := le_trans (by decide) width
  have first : Batch.Step (fun _ => 2) w 4 9 3 ρ
      [Batch.fill 1 2 succTerm, Batch.fill 2 2 flagTerm] σ := by
    refine Batch.pair (by decide) rfl rfl two le_rfl ?_ ?_ ?_
    · intro c h₁ h₂
      funext x
      simp [σ, h₁, h₂]
    · intro i hi
      exact ⟨⟨⟨index i hi, small 1 (by decide), fits ⟨i, hi⟩⟩, rfl⟩,
        Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    · intro i hi
      refine ⟨⟨⟨⟨index i hi, small 1 (by decide)⟩, ?_⟩, rfl⟩, le_rfl, Nat.le_of_ble_eq_true rfl⟩
      split_ifs
      exacts [⟨index i hi, small 1 (by decide), small 1 (by decide)⟩, small 5 (by decide)]
  have second : (Batch.fill 0 2 copyTerm).Effect (fun _ => 2) w 9 3 σ (σ 1) := by
    refine Batch.effect_fill rfl two fun x hx => ?_
    exact ⟨⟨⟨small x (by omega), hx⟩, rfl⟩, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  obtain ⟨out, run, -, cost, final⟩ := threeTables.batches_spec lanes width holds
    (.cons first (second.step (by decide)).run) rule (k := 2) le_rfl
  refine ⟨out, run, fun x => (final 0 x).trans ?_, cost.1⟩
  rw [show (Batch.fill 0 2 copyTerm).table = 0 from rfl, Function.update_self]
  rfl

-- An unsafe arm that is not selected does not make a term unsafe.
example {w : ℕ} {ρ : Fin 3 → ℕ → ℕ} :
    (TableTerm.ite (.lit 0) (.get 2 (.lit 7)) (.lit 0)).Safe (fun _ : Fin 3 => 2) w ρ :=
  ⟨Nat.two_pow_pos w, Nat.two_pow_pos w⟩

-- The result one of an equality test fits no word of no bits.
example {ρ : Fin 3 → ℕ → ℕ} :
    ¬(TableTerm.eq (.lit 0) (.lit 0)).Safe (fun _ : Fin 3 => 2) 0 ρ :=
  fun h => Nat.lt_irrefl 1 h.2.2

-- No processor evaluates the literal guard or index in an empty fill.
example : (Batch.fill () 0 (fun _ => .lit 7)).Effect (fun _ => 0) 0 0 0
    (fun _ _ => 0) (fun _ => 0) :=
  Batch.effect_fill rfl (Nat.zero_le _) fun _ hi => (Nat.not_lt_zero _ hi).elim

-- One row fits in zero-bit memory. The omitted guard would not fit.
example (T : Tables (fun _ : Unit => 1) 1) (m : Memory 1 0) (rule : WriteRule) :
    ∃ out, (T.batches [[Batch.fill () 1 (fun _ => .lit 0)]] : Program 1).run rule m = some out ∧
      out.usage ≤ ⟨4, 4, 3⟩ := by
  have e : (Batch.fill () 1 (fun _ => .lit 0)).Effect (fun _ => 1) 0 1 1 (T.read m) (fun _ => 0) :=
    Batch.effect_fill rfl le_rfl fun _ _ => ⟨.lit (by decide), le_rfl, le_rfl⟩
  obtain ⟨out, run, -, cost, -⟩ := T.batches_spec (P := 1) le_rfl le_rfl (T.holds_read m)
    (e.step le_rfl).run rule (k := 1) le_rfl
  exact ⟨out, run, cost⟩

-- Three lanes for two cells. Only lane zero runs its store. The other
-- addresses and values are outside even the three-bit word range.
private def masked : Batch (Fin 3) :=
  ⟨0, 3, fun i => ⟨.lit (1 - i.val), .lit (8 * i.val), .lit (7 + i.val)⟩⟩

example {memory : Memory 6 3} {ρ : Fin 3 → ℕ → ℕ} (holds : threeTables.Holds ρ memory)
    (rule : WriteRule) :
    ∃ out, (threeTables.batches [[masked]] : Program 3).run rule memory = some out ∧
      out.usage ≤ ⟨6, 16, 12⟩ ∧
      (out.memory (threeTables.block 0 |>.cell 0)).val = 7 ∧
      (out.memory (threeTables.block 0 |>.cell 1)).val = ρ 0 1 := by
  have active (i : Fin 3) (hi : masked.Active ρ i) : i = 0 := by
    change 1 - i.val ≠ 0 at hi
    omega
  have e : masked.Effect (fun _ => 2) 3 3 1 ρ (fun x => if x = 0 then 7 else ρ 0 x) := by
    refine ⟨fun i _ => ?_, fun i hi => ?_, fun i => ?_,
      fun i j hi hj _ => (active i hi).trans (active j hj).symm, fun i hi => ?_, fun x _ miss => ?_⟩
    · change 1 - i.val < 8
      omega
    · obtain rfl := active i hi
      exact ⟨show 0 < 8 by decide, show 0 < 2 by decide, show 7 < 8 by decide⟩
    · refine ⟨?_, le_rfl, le_rfl, le_rfl⟩
      simp only [masked, TableTerm.steps, TableTerm.offsetSteps]
      split <;> decide
    · obtain rfl := active i hi
      rfl
    · exact ite_eq_right (Ne.symm (miss (0 : Fin 3) Nat.one_ne_zero))
  obtain ⟨out, run, -, cost, final⟩ := threeTables.batches_spec (P := 3) le_rfl (by decide)
    holds (e.step le_rfl).run rule le_rfl
  rw [show masked.table = 0 from rfl] at final
  exact ⟨out, run, cost, by simpa using final 0 0, by simpa using final 0 1⟩

-- For aliased tables the minimum and the squared pointer disagree at row 1.
private def flipView (_ : Unit) (x : ℕ) : ℕ := 1 - x

example (σ : Unit → ℕ → ℕ) :
    (TableTerm.doubleValue TableTerm.min () () 1).den flipView = 0 ∧
    flipView () (flipView () 1) = 1 ∧
    ¬ Batch.Run (fun _ => 2) 2 4 14 3 flipView (Batch.reduce 2 1 TableTerm.min () ()) σ := by
  refine ⟨by decide, rfl, fun h => ?_⟩
  cases h with
  | cons h _ => simpa [Batch.double, Batch.fill] using h.apart

-- Every pointer is in range, but literal index 1 does not fit a zero-bit word.
example (σ : Bool → ℕ → ℕ) : let ρ : Bool → ℕ → ℕ := fun _ _ => 0
    (∀ x < 2, ρ true x < 2) ∧
      ¬ Batch.Run (fun _ => 2) 0 4 14 3 ρ (Batch.reduce 2 1 TableTerm.min false true) σ := by
  refine ⟨fun _ _ => Nat.zero_lt_succ 1, fun h => ?_⟩
  cases h with
  | cons h _ =>
    have hp := (h.writes _ List.mem_cons_self).store ⟨1, by decide⟩ Nat.one_ne_zero
    exact (Nat.lt_irrefl 1) hp.1

-- An eight-entry window reaches a zero self-loop after its first step.
-- Its largest sum is three, which fits in two bits even though eight does not.
example : let ρ : Bool → ℕ → ℕ := fun b i => if b then 1 else if i = 0 then 3 else 0
    Batch.Run (fun _ => 2) 2 4 8 3 ρ (Batch.reduce 2 3 (.bin .add) false true)
      (Batch.reduced ρ false true (· + ·) 3) ∧ ¬ Fits 2 (2 ^ 3) := by
  refine ⟨Batch.reduce_sum (by decide) rfl rfl (by decide)
    (fun _ _ => Nat.lt_succ_self 1) ?_, by decide⟩
  rintro (_ | _ | i) hi
  · decide
  · decide
  · omega

-- Doubling the values of table 0 along the pointers of table 1.
example {w P : ℕ} {memory : Memory 6 w} (width : 6 ≤ 2 ^ w) (lanes : 4 ≤ P)
    {ρ : Fin 3 → ℕ → ℕ} (holds : threeTables.Holds ρ memory) (hρ : ∀ x < 2, ρ 1 x < 2)
    (R : ℕ) (rule : WriteRule) :
    ∃ out, (threeTables.minima 0 1 R : Program P).run rule memory = some out ∧
      out.usage ≤ ⟨R * 17, R * 65, 22⟩ ∧
      ∀ x : Fin 2, (out.memory (threeTables.block 1 |>.cell x)).val = (ρ 1)^[2 ^ R] x ∧
        IsLeast ((fun k => ρ 0 ((ρ 1)^[k] x)) '' Set.Iio (2 ^ R))
          (out.memory (threeTables.block 0 |>.cell x)).val := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨out, run, -, cost, final⟩ := threeTables.min_spec holds hne rfl rfl lanes width hρ R rule
  refine ⟨out, run, cost, fun x => ⟨?_, ?_⟩⟩
  · rw [final 1 x, Function.update_self]
  rw [final 0 x, Function.update_of_ne hne, Function.update_self]
  exact Doubling.isLeast_window_min _ _ R _

end CslibFrontierTests.PRAM.Tables
