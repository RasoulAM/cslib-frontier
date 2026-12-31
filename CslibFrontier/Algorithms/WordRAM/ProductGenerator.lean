/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.ProductGenerator

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Computing a binary Kronecker generator

For [GuruswamiRudraSudan2025, Exercise 2.20], concatenate the two matrices
in memory. The output follows them, in lexicographic order on pairs of
input positions. Each bit occupies a word.
-/

public section

namespace Cslib.WordRAM.ProductGenerator

open scoped Cslib.WordRAM

/-- Size of the first matrix in words. -/
abbrev rows : Fin 9 := 0
/-- Size of the second matrix in words. -/
abbrev cols : Fin 9 := 1
private abbrev pos : Fin 9 := 2
private abbrev limit : Fin 9 := 3
private abbrev base : Fin 9 := 4
private abbrev fstBit : Fin 9 := 5
private abbrev sndBit : Fin 9 := 6
private abbrev ptr : Fin 9 := 7
private abbrev one : Fin 9 := 8

private def body : Code .standard 9 := ram[
  ptr ← pos / cols; fstBit ← *ptr;
  ptr ← pos % cols; ptr ← rows + ptr; sndBit ← *ptr;
  fstBit ← fstBit * sndBit; ptr ← base + pos; *ptr ← fstBit;
  pos ← pos + one ]

/-- Compute the output size and address, then write one entry per iteration. -/
def program : Code .standard 9 := ram[
  limit ← rows * cols; base ← rows + cols; pos ← #0; one ← #1;
  while pos < limit do [ ⟪body⟫ ] ]

private theorem run {a b w : ℕ} (x : Data 9)
    (ha : x.regs rows = a) (hb : x.regs cols = b)
    (hw : Fits w (a + b + a * b)) (h1 : Fits w 1)
    (hm : ∀ i, i < a + b → x.mem i ≤ 1) :
    ∃ z, ExecWithin w program x z (11 * (a * b) + 6) ∧
      ∀ i, i < a * b → z.mem (a + b + i) = x.mem (i / b) * x.mem (a + i % b) := by
  have hs : Fits w (a + b) := by unfold Fits at *; omega
  have ht : Fits w (a * b) := by unfold Fits at *; omega
  wram_exec [program, ha, hb]
  let P (j : ℕ) (y : Data 9) : Prop :=
    y.regs limit = a * b ∧ y.regs rows = a ∧ y.regs cols = b ∧
    y.regs base = a + b ∧ y.regs one = 1 ∧
    (∀ i, i < a + b → y.mem i = x.mem i) ∧
    ∀ i, i < j → y.mem (a + b + i) = x.mem (i / b) * x.mem (a + i % b)
  refine WP.of_spec
    (ExecWithin.loop_count (N := a * b) (T := 9) P (fun _ hy => hy.1) ?_ ?_ ?_) ?_
  · rintro y ⟨hl, hra, hrb, hd, ho, hin, hout⟩ hi
    have hp : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hi)
    have hq := (Nat.div_lt_iff_lt_mul hp).mpr hi
    have hr := Nat.mod_lt (y.regs pos) hp
    have hf := hin (y.regs pos / b) (by omega)
    have hg := hin (a + y.regs pos % b) (by omega)
    have hv := Nat.mul_le_mul (hm (y.regs pos / b) (by omega))
      (hm (a + y.regs pos % b) (by omega))
    wram_exec [body, hra, hrb, hd, ho, hf, hg]
    dsimp only [P]
    wram_simp [hl, hra, hrb, hd, ho, hf, hg]
    constructor
    · intro i h
      simp only [Data.write, Data.set, Function.update_of_ne (by omega : i ≠ a + b+y.regs pos)]
      exact hin i h
    · intro i h
      simp only [Data.write, Data.set]
      by_cases he : i = y.regs pos
      · rw [he, Function.update_self]
      rw [Function.update_of_ne (by omega : a + b + i ≠ a + b+y.regs pos)]
      exact hout i (by omega)
  · wram_simp [Nat.zero_le]
  · dsimp only [P]; wram_simp [ha, hb]; simp
  · rintro y ⟨⟨_, _, _, _, _, _, hout⟩, _⟩
    exact ⟨by wram_simp; omega, hout⟩

open Matrix Kronecker

/-- With any fixed enumerations of the input cells, the binary Kronecker
generator takes at most eleven instructions per output cell plus six for setup
and termination. The output uses the corresponding enumeration of pairs. -/
theorem compute {ι κ σ τ : Type*} {a b w : ℕ}
    (G : Matrix ι σ Bool) (H : Matrix κ τ Bool)
    (e : Fin a ≃ ι × σ) (f : Fin b ≃ κ × τ) (x : Data 9)
    (ha : x.regs rows = a) (hb : x.regs cols = b)
    (hw : Fits w (a + b + a * b)) (h1 : Fits w 1)
    (hg : ∀ i : Fin a, x.mem i.val = (G (e i).1 (e i).2).toNat)
    (hh : ∀ j : Fin b, x.mem (a + j.val) = (H (f j).1 (f j).2).toNat) :
    ∃ z, ExecWithin w program x z (11 * (a * b) + 6) ∧
      ∀ (i : Fin a) (j : Fin b), z.mem (a + b+(i.val * b + j.val)) =
        ((G ⊗ₖ H) ((e i).1, (f j).1) ((e i).2, (f j).2)).toNat := by
  have hm (i : ℕ) (hi : i < a + b) : x.mem i ≤ 1 := by
    by_cases h : i < a
    · exact (hg ⟨i, h⟩).le.trans (Bool.toNat_le _)
    have ht := (hh ⟨i - a, by omega⟩).le.trans (Bool.toNat_le _)
    simpa [Nat.add_sub_of_le (by omega : a ≤ i)] using ht
  obtain ⟨z, hz, hout⟩ := run x ha hb hw h1 hm
  refine ⟨z, hz, fun i j => ?_⟩
  have hp := Nat.zero_le _ |>.trans_lt j.isLt
  have hl : i.val * b + j.val < a * b :=
    calc
      _ < (i.val+1)*b := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right b i.isLt
  rw [hout _ hl, Nat.mul_comm i.val b, Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt, hg, hh, kroneckerMap_apply]
  exact (by decide : ∀ u v : Bool, u.toNat * v.toNat = (u * v).toNat) _ _

end Cslib.WordRAM.ProductGenerator
