/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.AffineElimination
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Algorithms.LinearAlgebra.FieldElimination
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Affine elimination on the standard word RAM

[GuruswamiRudraSudan2025, Exercise 2.7] counts a field operation at unit cost.
We implement a fused subtraction of a scaled entry with a read-only table of
q⁴ words fixed by the field, independent of all matrix data. The table comes
first, followed by consecutive row-major tableaux. The machine retains each
stage, including the triangular equation used there.
-/

public section

namespace Cslib.WordRAM.FieldElimination

open Cslib.LinearAlgebra.AffineElimination

variable {F : Type*} [Field F] {q w n : ℕ}

/-- Lexicographic address of a field operation. -/
@[expose] def key (e : F ≃ Fin q) (a b c d : F) :=
  (((e a).val * q + (e b).val) * q + (e c).val) * q + (e d).val

/-- Fixed field data for the unit-cost model. Division by zero uses the field
convention 0, so an equation with no pivot and zero constant does nothing. -/
@[expose] def Table (e : F ≃ Fin q) (mem : ℕ → ℕ) : Prop :=
  ∀ a b c d, mem (key e a b c d) = (e (a - b / c * d)).val

private theorem digit {k u v : ℕ} (hu : u < k) (hv : v < q) : u * q + v < k * q :=
  calc
    _ < (u + 1) * q := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hu

omit [Field F] in
theorem key_lt (e : F ≃ Fin q) (a b c d : F) : key e a b c d < q ^ 4 := by
  rw [pow_succ, pow_succ, pow_succ, pow_one]
  exact digit (digit (digit (e a).isLt (e b).isLt) (e c).isLt) (e d).isLt

/-- The field table is realizable with one cell per quadruple. -/
theorem exists_table (e : F ≃ Fin q) : ∃ mem, Table e mem := by
  let read := fun i : ℕ => e.symm (⟨i % q, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt (e 0).isLt)⟩)
  refine ⟨fun i => (e (read (i / q / q / q) - read (i / q / q) / read (i / q) * read i)).val,
    fun a b c d => ?_⟩
  have hp : 0 < q := Nat.zero_le _ |>.trans_lt (e 0).isLt
  have hd (i : ℕ) (x : F) : (i * q + (e x).val) / q = i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hp, Nat.div_eq_of_lt (e x).isLt, Nat.add_zero]
  have hm (i : ℕ) (x : F) : read (i * q + (e x).val) = x := by
    dsimp only [read]
    simp [Nat.mul_comm i q, Nat.mod_eq_of_lt (e x).isLt]
  have hr (x : F) : read (e x).val = x := by simpa using hm 0 x
  simp only [key, hd, hm, hr]

/-- Field size. -/
abbrev radix : Fin 22 := 0
/-- Encoding of the field zero. -/
abbrev nilWord : Fin 22 := 1
/-- Number of unknowns. -/
abbrev vars : Fin 22 := 2
/-- Number of constraints. -/
abbrev count : Fin 22 := 3
/-- Total rows, including output rows. -/
abbrev rows : Fin 22 := 4
/-- Address of the active tableau. -/
abbrev base : Fin 22 := 5
/-- Number of distinct pivots. -/
abbrev rankReg : Fin 22 := 6
/-- Nonzero if an equation is inconsistent. -/
abbrev failed : Fin 22 := 7
private abbrev unitReg : Fin 22 := 8
private abbrev stride : Fin 22 := 9
private abbrev sizeReg : Fin 22 := 10
private abbrev index : Fin 22 := 11
private abbrev rowPtr : Fin 22 := 12
private abbrev pivot : Fin 22 := 13
private abbrev idx : Fin 22 := 14
private abbrev ptr : Fin 22 := 15
private abbrev tmp : Fin 22 := 16
private abbrev valA : Fin 22 := 17
private abbrev valB : Fin 22 := 18
private abbrev valC : Fin 22 := 19
private abbrev valD : Fin 22 := 20
private abbrev dest : Fin 22 := 21

variable [DecidableEq F]

private def scanBody : Code .standard 22 := ram[
  idx ← idx + unitReg; ptr ← rowPtr + idx; tmp ← *ptr;
  if tmp = nilWord then [ ⟪.skip⟫ ] else [ pivot ← idx ] ]

private def findPivot : Code .standard 22 := ram[
  pivot ← #0; idx ← #0; while idx < vars do [ ⟪scanBody⟫ ] ]

private theorem find_exec (e : F ≃ Fin q) (a : Row F n) (x : Data 22)
    (hn : x.regs vars = n) (hu : x.regs unitReg = 1) (hz : x.regs nilWord = (e 0).val)
    (hw : Fits w (x.regs rowPtr + n))
    (ha : ∀ j, x.mem (x.regs rowPtr + j.val) = (e (a j)).val) :
    ∃ y, ExecWithin w findPivot x y (10 * n + 4) ∧ y.mem = x.mem ∧
      y.regs pivot = (scan a n).val := by
  wram_exec [findPivot]
  let P (k : ℕ) (y : Data 22) := y.mem = x.mem ∧ y.regs pivot = (scan a k).val
  wram_loop_count P limit n cost 8 [hn]
  · simp [scan]
  · intro k hk v m hi ⟨hm, hp⟩
    have hr : m (x.regs rowPtr + (k + 1)) = (e (a (Fin.succ ⟨k, hk⟩))).val :=
      hm ▸ ha (Fin.succ ⟨k, hk⟩)
    have he : (e (a (Fin.succ ⟨k, hk⟩))).val = (e 0).val ↔ a (Fin.succ ⟨k, hk⟩) = 0 :=
      Fin.val_inj.trans e.injective.eq_iff
    wram_exec [scanBody, hi, hu, hr, hz, he]
    · rename_i hc
      wram_simp [hm, hp, hi, hu, scan, dite_eq_left hk, he.mp hc]
    · rename_i hc
      wram_simp [hm, hp, hi, hu, scan, dite_eq_left hk, mt he.mpr hc, Fin.val_succ]
  · rintro v m _ ⟨hm, hp⟩
    exact ⟨by omega, hm, hp⟩

/-- One block of the row-major history. -/
@[expose] def Block (e : F ≃ Fin q) (B : ℕ → Row F n) (r : ℕ) (mem : ℕ → ℕ) (b : ℕ) :=
  ∀ i < r, ∀ j : Fin (n + 1), mem (b + i * (n + 1) + j.val) = (e (B i j)).val

private def lookup : Code .standard 22 := ram[
  ptr ← valA * radix; ptr ← ptr + valB; ptr ← ptr * radix; ptr ← ptr + valC;
  ptr ← ptr * radix; ptr ← ptr + valD; tmp ← *ptr ]

omit [DecidableEq F] in
private theorem lookup_exec (e : F ≃ Fin q) (a b c d : F) (x : Data 22)
    (hq : x.regs radix = q) (ht : Table e x.mem) (hw : Fits w (q ^ 4))
    (ha : x.regs valA = (e a).val) (hb : x.regs valB = (e b).val)
    (hc : x.regs valC = (e c).val) (hd : x.regs valD = (e d).val) :
    ∃ y, ExecWithin w lookup x y 7 ∧ y.mem = x.mem ∧ y.regs tmp = (e (a - b / c * d)).val := by
  have hp : 0 < q := Nat.zero_le _ |>.trans_lt (e 0).isLt
  have h := key_lt e a b c d
  have h1 := Nat.le_mul_of_pos_right ((e a).val * q + (e b).val) hp
  have h2 := Nat.le_mul_of_pos_right
    (((e a).val * q + (e b).val) * q + (e c).val) hp
  unfold key at h
  wram_exec [lookup, hq, ha, hb, hc, hd]
  wram_simp
  exact ht a b c d

private def writeBody : Code .standard 22 := ram[
  ptr ← base; tmp ← idx / stride; tmp ← tmp * stride; ptr ← ptr + tmp;
  tmp ← idx % stride; valD ← rowPtr + tmp; valD ← *valD;
  valA ← ptr + tmp; valA ← *valA; valB ← ptr + pivot; valB ← *valB;
  ⟪lookup⟫; ptr ← dest + idx; *ptr ← tmp; idx ← idx + unitReg ]

private def writeBlock : Code .standard 22 := ram[
  idx ← #0; while idx < sizeReg do [ ⟪writeBody⟫ ] ]

omit [DecidableEq F] in
private theorem write_exec (e : F ≃ Fin q) (B : ℕ → Row F n) (r k b : ℕ) (p : Fin (n + 1))
    (x : Data 22) (hk : k < r)
    (hq : x.regs radix = q) (hu : x.regs unitReg = 1) (hs : x.regs stride = n + 1)
    (hl : x.regs sizeReg = r * (n + 1)) (hb : x.regs base = b)
    (hd : x.regs dest = b + r * (n + 1)) (hr : x.regs rowPtr = b + k * (n + 1))
    (hp : x.regs pivot = p.val) (hc : x.regs valC = (e (B k p)).val)
    (ht : Table e x.mem) (ha : Block e B r x.mem b) (ho : q ^ 4 ≤ b)
    (hw : Fits w (b + r * (n + 1) + r * (n + 1))) :
    ∃ y, ExecWithin w writeBlock x y (r * (n + 1) * 23 + 3) ∧
      (∀ i < b + r * (n + 1), y.mem i = x.mem i) ∧
      Block e (fun i => reduce (B k) (B i) p) r y.mem (b + r * (n + 1)) := by
  let stop := b + r * (n + 1)
  let P (l : ℕ) (y : Data 22) :=
    (∀ i < stop, y.mem i = x.mem i) ∧
    ∀ i < r, ∀ j : Fin (n + 1), i * (n + 1) + j.val < l →
      y.mem (stop + i * (n + 1) + j.val) = (e (reduce (B k) (B i) p j)).val
  wram_exec [writeBlock]
  wram_loop_count P limit (r * (n + 1)) cost 21 [hl]
  · intro l h v m hi ⟨hm, hy⟩
    let i := l / (n + 1)
    let j : Fin (n + 1) := ⟨l % (n + 1), Nat.mod_lt _ (by omega)⟩
    have il : i < r := (Nat.div_lt_iff_lt_mul (Nat.succ_pos n)).mpr h
    have hj : i * (n + 1) + j.val = l := Nat.div_add_mod' _ _
    have hread (u : ℕ) (hu : u < r) (z : Fin (n + 1)) :
        m (b + u * (n + 1) + z.val) = (e (B u z)).val := by
      rw [hm _ (by have := digit hu z.isLt; unfold stop; omega), ha u hu]
    have ha' := hread i il j
    have hb' := hread i il p
    have hd' := hread k hk j
    have htab : Table e m := fun a c d f => (hm _ (by
      have := key_lt e a c d f; unfold stop; omega)).trans (ht a c d f)
    have hk' := digit hk j.isLt
    have hp' := digit il p.isLt
    dsimp only [i, j] at ha' hb' hd' hk' hp' hj
    wram_exec [writeBody, hi, hs, hb, hr, hp, ha', hb', hd']
    wram_call (lookup_exec e (B i j) (B i p) (B k p) (B k j) ..) framed
      [hq, hc, ha', hb', hd'] with v' m' ⟨hm', hv⟩
    · wram_exec [hd, hi, hu, hv]
      wram_simp [hm']
      simp only [Data.write, Data.set, Data.havoc_mem]
      constructor
      · intro u hlt
        rw [Function.update_of_ne (by unfold stop at hlt; omega : u ≠ b + r * (n + 1) + l)]
        exact hm u hlt
      · intro u hu' z hz
        by_cases he : u * (n + 1) + z.val = l
        · have hui : i = u := by
            unfold i
            rw [← he, Nat.mul_comm u, Nat.mul_add_div (Nat.succ_pos _),
              Nat.div_eq_of_lt z.isLt, Nat.add_zero]
          have hzj : j = z := by
            apply Fin.ext
            change l % (n + 1) = z.val
            rw [← he, Nat.mul_comm u, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
          rw [Nat.add_assoc stop, he, Function.update_self, hui, hzj]
          rfl
        rw [Function.update_of_ne (by unfold stop; omega :
          stop + u * (n + 1) + z.val ≠ b + r * (n + 1) + l)]
        exact hy u hu' z (by omega)
    all_goals rfl
  · rintro v m _ ⟨hm, hy⟩
    exact ⟨by omega, hm, fun i hi j => hy i hi j (digit hi j.isLt)⟩

private def flags : Code .standard 22 := ram[
  if pivot = idx then [
    if valC = nilWord then [ ⟪.skip⟫ ] else [ failed ← #1 ]
  ] else [ rankReg ← rankReg + unitReg ] ]

private theorem flags_exec (e : F ≃ Fin q) (A : ℕ → Row F n) (k : ℕ) (x : Data 22)
    (hz : x.regs nilWord = (e 0).val) (hu : x.regs unitReg = 1) (hi : x.regs idx = 0)
    (hp : x.regs pivot = (scan (equation A k) n).val)
    (hc : x.regs valC = (e (equation A k (scan (equation A k) n))).val)
    (hf : x.regs failed = 0 ↔ Consistent A k) (hr : x.regs rankReg = (pivots A k).card)
    (hw : Fits w (k + 1)) :
    ∃ y, ExecWithin w flags x y 8 ∧ y.mem = x.mem ∧
      (y.regs failed = 0 ↔ Consistent A (k + 1)) ∧ y.regs rankReg = (pivots A (k + 1)).card := by
  have hle := card_pivots_le A k
  by_cases h : scan (equation A k) n = 0
  · by_cases h0 : equation A k 0 = 0
    · wram_exec [flags, hp, hi, h, hc, h0, hz, Fin.val_zero]
      wram_simp [hf, hr, consistent_succ, h, h0, card_pivots_succ]; simp
    · have hn := mt (Fin.val_inj.trans e.injective.eq_iff).mp h0
      wram_exec [flags, hp, hi, h, hc, hz, Fin.val_zero, hn]
      wram_simp [hf, hr, consistent_succ, h, h0, card_pivots_succ]; simp
  · have hn : (scan (equation A k) n).val ≠ 0 := fun he => h (Fin.ext he)
    wram_exec [flags, hp, hi, hn, hr, hu]
    wram_simp [hf, hr, consistent_succ, h, hu, card_pivots_succ]; simp

private def iteration : Code .standard 22 := ram[
  rowPtr ← index * stride; rowPtr ← base + rowPtr; dest ← base + sizeReg;
  ⟪findPivot⟫; ptr ← rowPtr + pivot; valC ← *ptr; idx ← #0; ⟪flags⟫;
  ⟪writeBlock⟫; base ← dest; index ← index + unitReg ]

/-- A single uniform program. Supply radix, nilWord, vars, count, rows and
base in registers 0 through 5. The output block starts at the returned base. -/
def program : Code .standard 22 := ram[
  unitReg ← #1; stride ← vars + unitReg; sizeReg ← rows * stride;
  index ← #0; failed ← #0; rankReg ← #0;
  while index < count do [ ⟪iteration⟫ ] ]

/-- Instruction budget for m constraints, r total rows and n unknowns. -/
@[expose] def cost (m r n : ℕ) := m * (r * (n + 1) * 23 + 10 * n + 25) + 8

/-- Address of tableau k. -/
@[expose] def address (b r n k : ℕ) := b + k * (r * (n + 1))

/-- Enough bits for all addresses, including a complete final block. -/
@[expose] def room (b m r n : ℕ) := address b r n (m + 1) + n + 1

/-- The machine retains all triangular equations and computes the exact
consistency flag, the pivot count and the final observable rows. -/
theorem exec (e : F ≃ Fin q) (A : ℕ → Row F n) (m r b : ℕ) (x : Data 22)
    (hm : m ≤ r) (ho : q ^ 4 ≤ b) (hw : Fits w (room b m r n))
    (hq : x.regs radix = q) (hz : x.regs nilWord = (e 0).val)
    (hn : x.regs vars = n) (hc : x.regs count = m) (hr : x.regs rows = r)
    (hb : x.regs base = b) (ht : Table e x.mem) (ha : Block e A r x.mem b) :
    ∃ y, ExecWithin w program x y (cost m r n) ∧
      (y.regs failed = 0 ↔ Consistent A m) ∧ y.regs rankReg = (pivots A m).card ∧
      y.regs base = address b r n m ∧
      ∀ k ≤ m, Block e (stage A k) r y.mem (address b r n k) := by
  let s := r * (n + 1)
  have hsize : s ≤ (m + 1) * s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hrs : r ≤ s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change Fits w (b + (m + 1) * s + n + 1) at hw
  have hws : Fits w (r * (n + 1)) := hw.of_le (by change s ≤ _; omega)
  let P (k : ℕ) (y : Data 22) := (y.regs failed = 0 ↔ Consistent A k) ∧
    y.regs rankReg = (pivots A k).card ∧ y.regs base = address b r n k ∧
    Table e y.mem ∧ ∀ u ≤ k, Block e (stage A u) r y.mem (address b r n u)
  unfold cost
  wram_exec [program, hn, hr]
  wram_loop_count P limit m cost (r * (n + 1) * 23 + 10 * n + 23) [hc]
  · simp [Consistent, pivots, address, hb, ht, stage, ha]
  · intro k hk v mem hi ⟨hf, hRank, hBase, htab, hist⟩
    have hkr := hk.trans_le hm
    have hend := Nat.mul_le_mul_right s (show k + 2 ≤ m + 1 by omega)
    rw [Nat.add_mul, two_mul] at hend
    have hs : Fits w (address b r n k + s + s) :=
      hw.of_le (by change b + k * s + s + s ≤ _; omega)
    have hrow : k * (n + 1) + n < r * (n + 1) := digit hkr (Nat.lt_succ_self n)
    have hptr : Fits w (address b r n k + k * (n + 1) + n) :=
      hs.of_le (by unfold s; omega)
    have hbound : Fits w (k + 1) := hw.of_le (by omega)
    have hread := hist k le_rfl k hkr
    wram_exec [iteration, hi, hBase]
    wram_call (find_exec e (equation A k) ..) framed [hn, hz] with v₁ m₁ ⟨hm₁, hp⟩
    · wram_exec [hp, hm₁, hread]
      wram_call (flags_exec e A k ..) framed [hz, hf, hRank] with v₂ m₂ ⟨hm₂, hf', hr'⟩
      · wram_call (write_exec e (stage A k) r k (address b r n k) (scan (equation A k) n) ..)
          framed [hq, hn, hr, hBase, hp, hm₂, hm₁] with v₃ m₃ ⟨keep, out⟩
        · wram_exec [hi]
          wram_simp [hf', hr']
          have hadd : address b r n (k + 1) = address b r n k + r * (n + 1) := by
            simp [address, Nat.succ_mul, Nat.add_assoc]
          have hb' : b ≤ address b r n k := Nat.le_add_right _ _
          refine ⟨hadd.symm, fun a c d f => (keep _ (by
            have := key_lt e a c d f; omega)).trans (htab a c d f), ?_⟩
          intro u hu
          rcases Nat.eq_or_lt_of_le hu with he | hlt
          · rw [he, hadd]
            exact out
          have hu' : u ≤ k := Nat.le_of_lt_succ hlt
          have hl : address b r n u ≤ address b r n k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hu') _
          intro i hi' j
          rw [keep _ (by have := digit hi' j.isLt; omega), hist u hu' i hi']
        · exact hist k le_rfl
        · exact ho.trans (Nat.le_add_right _ _)
      · rfl
    · exact hread
  · rintro v mem _ ⟨hf, hRank, hBase, _, hist⟩
    exact ⟨le_rfl, hf, hRank, hBase, hist⟩

/-- Encoding for a run with m constraints and r rows in total. The field
table is fixed across all input sizes and matrices. -/
structure Input (e : F ≃ Fin q) (A : ℕ → Row F n) (m r : ℕ) (x : Data 22) : Prop where
  /-- Number of field elements. -/
  fieldSize : x.regs radix = q
  /-- Zero may have any label. -/
  zeroWord : x.regs nilWord = (e 0).val
  /-- Coefficients following the constant. -/
  unknowns : x.regs vars = n
  /-- Equations to enforce. -/
  constraints : x.regs count = m
  /-- Total rows including requested outputs. -/
  total : x.regs rows = r
  /-- Input follows the table. -/
  start : x.regs base = q ^ 4
  /-- Read-only field operations. -/
  table : Table e x.mem
  /-- Unprocessed affine rows. -/
  data : Block e A r x.mem (q ^ 4)

omit [DecidableEq F] in
/-- All input matrices admit the layout. -/
theorem exists_input (e : F ≃ Fin q) (A : ℕ → Row F n) (m r : ℕ) :
    ∃ x, Input e A m r x := by
  obtain ⟨t, ht⟩ := exists_table e
  let mem (i : ℕ) := if i < q ^ 4 then t i else
    let j := i - q ^ 4
    (e (A (j / (n + 1)) ⟨j % (n + 1), Nat.mod_lt _ (by omega)⟩)).val
  let regs (i : Fin 22) := match i.val with
    | 0 => q
    | 1 => (e 0).val
    | 2 => n
    | 3 => m
    | 4 => r
    | _ => q ^ 4
  refine ⟨⟨regs, mem⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro a b c d
    change mem _ = _
    simpa only [mem, key_lt e a b c d, ite_true] using ht a b c d
  · intro i _ j
    change mem _ = _
    have h : ¬q ^ 4 + i * (n + 1) + j.val < q ^ 4 := by omega
    simp only [mem, h, ite_false]
    simp [Nat.add_assoc, Nat.mul_comm i (n + 1), Nat.mul_add_div (Nat.succ_pos n),
      Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]

/-- A compact solution description in the returned memory. The k-th saved
equation is row k of block k. The final block holds a simultaneous particular
answer in column zero for every requested observable. -/
theorem solve {e : F ≃ Fin q} {A : ℕ → Row F n} {m r : ℕ} {x : Data 22}
    (input : Input e A m r x) (hm : m ≤ r) (hw : Fits w (room (q ^ 4) m r n)) :
    ∃ y, ExecWithin w program x y (cost m r n) ∧
      (y.regs failed = 0 ↔ ∃ z, Solves A m z) ∧
      y.regs rankReg = (pivots A m).card ∧
      (∀ k < m, ∀ j : Fin (n + 1),
        y.mem (address (q ^ 4) r n k + k * (n + 1) + j.val) = (e (equation A k j)).val) ∧
      (y.regs failed = 0 → ∃ z, Solves A m z ∧ ∀ i < r,
        y.mem (y.regs base + i * (n + 1)) = (e (eval (A i) z)).val) := by
  obtain ⟨y, hy, hf, hr, hb, hist⟩ := exec e A m r _ x hm le_rfl hw input.fieldSize
    input.zeroWord input.unknowns input.constraints input.total input.start input.table input.data
  refine ⟨y, hy, hf.trans (consistent_iff ..), hr,
    fun k hk j => hist k hk.le k (hk.trans_le hm) j, fun h => ?_⟩
  obtain ⟨z, hz, _, he⟩ := extend_solution (hf.mp h) 0
  refine ⟨z, hz, fun i hi => ?_⟩
  rw [hb, he, eval_split, dotProduct_zero, add_zero]
  exact hist m le_rfl i hi 0


section Triangular

open Matrix Finset
omit [DecidableEq F]

private def rowTerm (a z : Fin n → F) (j : ℕ) : F :=
  if h : j < n then a ⟨j, h⟩ * z ⟨j, h⟩ else 0

private theorem row_sum {A : Matrix (Fin n) (Fin n) F} {b z : Fin n → F}
    (ht : A.BlockTriangular id) (hz : A *ᵥ z = b) (i : Fin n) :
    b i = A i i * z i + ∑ j ∈ Ico (i.val + 1) n, rowTerm (A i) z j := by
  have hl : ∑ j ∈ range i.val, rowTerm (A i) z j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [rowTerm, dite_eq_left (hj'.trans i.isLt), ht (show id (⟨j, _⟩ : Fin n) < id i from hj'),
      zero_mul]
  rw [← hz, ← show rowTerm (A i) z i.val = A i i * z i by simp [rowTerm],
    ← sum_eq_sum_Ico_succ_bot i.isLt, sum_Ico_eq_sub _ i.isLt.le, hl, sub_zero,
    ← Fin.sum_univ_eq_sum_range]
  simp [rowTerm, mulVec, dotProduct]

private def dotBody : Code .standard 22 := ram[
  ptr ← rowPtr + idx; valB ← *ptr; ptr ← dest + idx; valD ← *ptr;
  ⟪lookup⟫; valA ← tmp; idx ← idx + unitReg ]

private def dotLoop : Code .standard 22 := ram[ while idx < vars do [ ⟪dotBody⟫ ] ]

private theorem dot_exec (e : F ≃ Fin q) (a z : Fin n → F) (i : Fin n) (x : Data 22)
    (hq : x.regs radix = q) (ht : Table e x.mem) (hw : Fits w (q ^ 4))
    (hc : x.regs valC = (e 1).val) (hu : x.regs unitReg = 1)
    (hn : x.regs vars = n) (hi : x.regs idx = i.val + 1)
    (ha : x.regs valA =
      (e (a i * z i + ∑ j ∈ Ico (i.val + 1) n, rowTerm a z j)).val)
    (hr : ∀ j : Fin n, x.mem (x.regs rowPtr + j.val) = (e (a j)).val)
    (hz : ∀ j : Fin n, i < j → x.mem (x.regs dest + j.val) = (e (z j)).val)
    (h1 : Fits w (x.regs rowPtr + n)) (h2 : Fits w (x.regs dest + n)) :
    ∃ y, ExecWithin w dotLoop x y (n * 15 + 2) ∧ y.mem = x.mem ∧
      y.regs valA = (e (a i * z i)).val := by
  let acc (k : ℕ) := a i * z i + ∑ j ∈ Ico k n, rowTerm a z j
  let P (k : ℕ) (y : Data 22) := i.val < k ∧ y.mem = x.mem ∧ y.regs valA = (e (acc k)).val
  unfold dotLoop
  wram_loop_count P limit n cost 13 [hn, hi]
  · exact ⟨by omega, ha⟩
  · intro k hk v m hidx ⟨hl, hm, hv⟩
    have hb := hr ⟨k, hk⟩
    have hd := hz ⟨k, hk⟩ hl
    have he : acc k - a ⟨k, hk⟩ / 1 * z ⟨k, hk⟩ = acc (k + 1) := by
      unfold acc
      rw [sum_eq_sum_Ico_succ_bot hk, rowTerm, dite_eq_left hk, div_one]
      abel
    wram_exec [dotBody, hidx, hm, hb, hd]
    wram_call (lookup_exec e (acc k) (a ⟨k, hk⟩) 1 (z ⟨k, hk⟩) ..) framed
      [hq, hc, hv, hm, hb, hd, he] with v' m' ⟨hm', hv'⟩
    wram_exec [hu, hidx, hv']
    wram_simp [hm', he]
    exact Nat.lt_succ_of_lt hl
  · rintro v m _ ⟨_, hm, hv⟩
    exact ⟨by omega, hm, by simpa [acc] using hv⟩

private def triangularStep : Code .standard 22 := ram[
  idx ← index + unitReg; pivot ← vars - idx; idx ← pivot + unitReg;
  rowPtr ← pivot * vars; rowPtr ← base + rowPtr;
  ptr ← dest + pivot; valA ← *ptr; valC ← count;
  ⟪dotLoop⟫;
  valD ← valA; valA ← nilWord; valB ← rows; ptr ← rowPtr + pivot; valC ← *ptr;
  ⟪lookup⟫; ptr ← dest + pivot; *ptr ← tmp; index ← index + unitReg ]

/-- Overwrite the right side in descending row order. Registers 3 and 4
supply the labels of 1 and -1, respectively. -/
def triangular : Code .standard 22 := ram[
  unitReg ← #1; index ← #0; dest ← vars * vars; dest ← base + dest;
  while index < vars do [ ⟪triangularStep⟫ ] ]

/-- Exercise 2.7(2). A row-major upper triangular matrix followed by its
right side is solved in place in quadratic time. -/
theorem triangular_exec (e : F ≃ Fin q) (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F)
    (ht : A.BlockTriangular id) (hd : ∀ i, A i i ≠ 0)
    (x : Data 22) (hq : x.regs radix = q) (hz : x.regs nilWord = (e 0).val)
    (hp : x.regs count = (e 1).val) (hm : x.regs rows = (e (-1)).val)
    (hn : x.regs vars = n) (hb : x.regs base = q ^ 4)
    (hw : Fits w (q ^ 4 + n * n + n + 1)) (tab : Table e x.mem)
    (hA : ∀ i j : Fin n, x.mem (q ^ 4 + i.val * n + j.val) = (e (A i j)).val)
    (hB : ∀ i : Fin n, x.mem (q ^ 4 + n * n + i.val) = (e (b i)).val) :
    ∃ y, ExecWithin w triangular x y (n * (n * 15 + 27) + 6) ∧
      ∃ z, A *ᵥ z = b ∧ ∀ i : Fin n, y.mem (q ^ 4 + n * n + i.val) = (e (z i)).val := by
  let z := LinearAlgebra.backSubstitute A b
  have hs : A *ᵥ z = b := LinearAlgebra.mulVec_backSubstitute A b ht hd
  let d := q ^ 4 + n * n
  let P (k : ℕ) (y : Data 22) :=
    (∀ a < d + (n - k), y.mem a = x.mem a) ∧
    ∀ j : Fin n, n - k ≤ j.val → y.mem (d + j.val) = (e (z j)).val
  wram_exec [triangular, hn, hb]
  wram_loop_count P limit n cost (n * 15 + 25) [hn]
  · intro k hk v mem hidx ⟨keep, done⟩
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hl : i.val = n - (k + 1) := rfl
    have ht' : Table e mem := fun a b c f =>
      (keep _ (by have := key_lt e a b c f; unfold d; omega)).trans (tab a b c f)
    have hr (j : Fin n) : mem (q ^ 4 + i.val * n + j.val) = (e (A i j)).val :=
      (keep _ (by have := digit i.isLt j.isLt; unfold d; omega)).trans (hA i j)
    have hu (j : Fin n) (h : i < j) : mem (d + j.val) = (e (z j)).val :=
      done j (by omega)
    have hv : mem (d + i.val) = (e (b i)).val :=
      (keep _ (by omega)).trans (hB i)
    have hle := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hle
    have he : (0 : F) - -1 / A i i * (A i i * z i) = z i := by
      rw [neg_div, neg_mul, zero_sub, neg_neg, one_div, inv_mul_cancel_left₀ (hd i)]
    have hb' := row_sum ht hs i
    have hii := hr i
    dsimp only [d, i] at hv hii hle
    wram_exec [triangularStep, hidx, hn, hb, hp, hv]
    wram_call (dot_exec e (A i) z i ..) framed [hq, hn, hb', hp] with v₁ m₁ ⟨hm₁, ha⟩
    · wram_exec [ha, hz, hm, hm₁, hii]
      wram_call (lookup_exec e 0 (-1) (A i i) (A i i * z i) ..) framed
        [hq, hm₁, he] with v₂ m₂ ⟨hm₂, hv₂⟩
      · wram_exec [hidx, hv₂]
        wram_simp [hm₂, hm₁]
        simp only [Data.set, Data.write, Data.havoc_mem]
        constructor
        · intro a h
          rw [Function.update_of_ne (by unfold d at h; omega : a ≠ q ^ 4 + n * n + (n - (k + 1)))]
          exact keep _ (by omega)
        · intro j hj
          by_cases hij : j = i
          · subst j
            exact Function.update_self ..
          rw [Function.update_of_ne (by unfold d; omega :
            d + j.val ≠ q ^ 4 + n * n + (n - (k + 1)))]
          exact done j (by omega)
      · rfl
    · rw [← hb']
  · rintro v mem _ ⟨_, done⟩
    exact ⟨le_rfl, z, hs, fun i => done i (by omega)⟩

end Triangular

end Cslib.WordRAM.FieldElimination
