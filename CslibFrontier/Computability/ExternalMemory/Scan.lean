/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.WordRAM
public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Certified Word-RAM linear array scan in the external-memory and ideal-cache models

This file implements a fixed 7-register standard-basis Word-RAM program (`scanProgram`) summing a
contiguous array `mem[base], mem[base + 1], …, mem[base + len - 1]`, and certifies on the **same**
`Cslib.WordRAM.TraceExec` witness:

1. **Exact functional correctness and read-only memory:** the accumulator register holds
   `∑ j ∈ Finset.range len, mem (base + j)`, input pointer and length survive unchanged, and memory
   is untouched (`y.mem = x.mem`).
2. **Exact Word-RAM instruction count:** `6 * len + 5` instructions (every constant setup,
   addition, load, and loop branch/jump charged under `WordRAM.TraceExec`, lifting directly to
   `WordRAM.Exec` via `TraceExec.exec`).
3. **Exact external-memory and ideal-cache I/O complexity:** for **every** `(M, B)` machine
   (`P : ExternalMemory.Params`, requiring only `0 < B ≤ M`, even a single-block cache `M = B`),
   both ideal-cache and LRU I/O counts agree on the emitted memory transcript and satisfy:
   * `idealIOCost P ∅ (traceBlocks P.blockSize ts) = lruIOCost P ∅ (traceBlocks P.blockSize ts)`,
   * `lruIOCost P ∅ (traceBlocks P.blockSize ts) ≤ (len + P.blockSize - 1) / P.blockSize + 1`
     (and `= 0` when `len = 0`),
   * `lruIOCost P ∅ (traceBlocks P.blockSize ts) = (len + P.blockSize - 1) / P.blockSize` when
     `base` is block-aligned (`P.blockSize ∣ base`).

## Main definitions

* `Cslib.ExternalMemory.Scan.scanBody`, `Cslib.ExternalMemory.Scan.scanProgram`: fixed
  7-register standard-basis Word-RAM linear array summing scan (with register indices in
  `Cslib.ExternalMemory.Scan.Reg`).
* `Cslib.ExternalMemory.Scan.scanTrace`: exact read-probe transcript emitted by `scanProgram`.

## Main results

* `Cslib.ExternalMemory.Scan.scanProgram_traceExec`: exact `WordRAM.TraceExec` witness with exact
  sum, read-only memory, `6 * len + 5` instructions, and `scanTrace` transcript.
* `Cslib.ExternalMemory.Scan.scanProgram_spec`: simultaneous Word-RAM instruction-count,
  functional-correctness, and external-memory / ideal-cache / LRU I/O theorem on a single
  `TraceExec` run.

## References

* [A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related
  Problems*][AggarwalVitter1988], Sections 1–2, pp. 1116–1117.
* [M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, *Cache-Oblivious
  Algorithms*][FrigoLeisersonProkopRamachandran1999], Section 1 ("Introduction"), Figure 1.
-/

public section

namespace Cslib.ExternalMemory.Scan

open Cslib.WordRAM Cslib.ExternalMemory

/-! ### Register layout -/

namespace Reg

/-- Base address of the array. -/
abbrev base : Fin 7 := 0
/-- Number of words to scan. -/
abbrev len : Fin 7 := 1
/-- Current loop offset `0 ≤ idx ≤ len`. -/
abbrev idx : Fin 7 := 2
/-- Scratch address register holding `base + idx`. -/
abbrev addr : Fin 7 := 3
/-- Scratch register holding the loaded word `mem[base + idx]`. -/
abbrev val : Fin 7 := 4
/-- Accumulator holding the running sum of scanned words. -/
abbrev acc : Fin 7 := 5
/-- Constant `1` used to increment `idx`. -/
abbrev one : Fin 7 := 6

end Reg

open Reg

/-- Loop body of the linear scan: computes `base + idx`, loads `mem[addr]`, adds it to `acc`, and
increments `idx`. Takes 4 instructions and emits 1 read probe. -/
@[expose] def scanBody : Code .standard 7 :=
  ram[ addr ← base + idx; val ← *addr; acc ← acc + val; idx ← idx + one ]

/-- Fixed 7-register standard-basis Word-RAM linear array-summing scan over `[base, base + len)`. -/
@[expose] def scanProgram : Code .standard 7 :=
  ram[ idx ← #0; acc ← #0; one ← #1; while idx < len do [ ⟪scanBody⟫ ] ]

/-- Exact memory-access transcript emitted by `scanProgram` on memory `mem` over
`[baseAddr, baseAddr + length)`. -/
@[expose] def scanTrace (mem : ℕ → ℕ) (baseAddr length : ℕ) : List Probe :=
  (List.range length).map fun j => Probe.read (baseAddr + j) (mem (baseAddr + j))

/-- The block sequence of `scanTrace` is precisely `contiguousBlocks`. -/
@[simp]
theorem traceBlocks_scanTrace (blockSize : ℕ) (mem : ℕ → ℕ) (baseAddr length : ℕ) :
    traceBlocks blockSize (scanTrace mem baseAddr length) =
      contiguousBlocks blockSize baseAddr length := by
  simp only [traceBlocks, scanTrace, contiguousBlocks, List.map_map, Function.comp_def,
    probeAddr_read]

private theorem traceExec_const {w : ℕ} {d : Fin 7} {v : ℕ} {x : Data 7} (hv : Fits w v) :
    TraceExec w (.op (.const (B := .standard) d v)) x (x.set d v) 1 [] :=
  TraceExec.op (by simp only [Op.eval_const, Data.put_of_fits hv])

private theorem traceExec_add {w : ℕ} {d i j : Fin 7} {x : Data 7}
    (hfit : Fits w (x.regs i + x.regs j)) :
    TraceExec w (.op (Op.bin .add d i j)) x (x.set d (x.regs i + x.regs j)) 1 [] :=
  TraceExec.op (by simp only [Op.eval_bin, BinOp.eval, Data.put_of_fits hfit])

private theorem traceExec_load {w : ℕ} {d a : Fin 7} {x : Data 7} :
    TraceExec w (.op (.load (B := .standard) d a)) x (x.set d (x.mem (x.regs a))) 1
      [.read (x.regs a) (x.mem (x.regs a))] :=
  TraceExec.op rfl

private theorem scanBody_traceExec {w : ℕ} {y : Data 7}
    (h1 : y.regs one = 1)
    (haddr : Fits w (y.regs base + y.regs idx))
    (hsum : Fits w (y.regs acc + y.mem (y.regs base + y.regs idx)))
    (hinc : Fits w (y.regs idx + 1)) :
    ∃ z, TraceExec w scanBody y z 4
        [.read (y.regs base + y.regs idx) (y.mem (y.regs base + y.regs idx))] ∧
      z.mem = y.mem ∧
      z.regs base = y.regs base ∧
      z.regs len = y.regs len ∧
      z.regs one = 1 ∧
      z.regs idx = y.regs idx + 1 ∧
      z.regs acc = y.regs acc + y.mem (y.regs base + y.regs idx) := by
  set y₁ := y.set addr (y.regs base + y.regs idx)
  set y₂ := y₁.set val (y₁.mem (y₁.regs addr))
  set y₃ := y₂.set acc (y₂.regs acc + y₂.regs val)
  set y₄ := y₃.set idx (y₃.regs idx + y₃.regs one)
  have h1s : TraceExec w (.op (Op.bin .add addr base idx)) y y₁ 1 [] := traceExec_add haddr
  have h2s : TraceExec w (.op (.load (B := .standard) val addr)) y₁ y₂ 1
      [.read (y.regs base + y.regs idx) (y.mem (y.regs base + y.regs idx))] := by
    simpa only [y₂, y₁, Data.set_regs, Data.set_mem, Function.update_self] using
      traceExec_load (w := w) (d := val) (a := addr) (x := y₁)
  have h3s : TraceExec w (.op (Op.bin .add acc acc val)) y₂ y₃ 1 [] := by
    refine traceExec_add ?_
    update_simp using hsum
  have h4s : TraceExec w (.op (Op.bin .add idx idx one)) y₃ y₄ 1 [] := by
    refine traceExec_add ?_
    update_simp
    rwa [h1]
  refine ⟨y₄, ?_, rfl, rfl, rfl, h1, ?_, rfl⟩
  · simpa only [scanBody, List.nil_append, List.append_nil] using
      TraceExec.seq h1s (TraceExec.seq h2s (TraceExec.seq h3s h4s))
  · change y.regs idx + y.regs one = y.regs idx + 1
    rw [h1]

/-- Exact `TraceExec` specification for `scanProgram`: executes in `6 * len + 5` Word-RAM
instructions, preserves memory, `base`, and `len`, computes the exact array sum in `acc`, and
emits `scanTrace x.mem (x.regs base) (x.regs len)`. -/
theorem scanProgram_traceExec {w : ℕ} (x : Data 7)
    (h1 : Fits w 1)
    (haddr : Fits w (x.regs base + x.regs len))
    (hsum : Fits w (∑ j ∈ Finset.range (x.regs len), x.mem (x.regs base + j))) :
    ∃ y, TraceExec w scanProgram x y (6 * x.regs len + 5)
        (scanTrace x.mem (x.regs base) (x.regs len)) ∧
      y.mem = x.mem ∧
      y.regs base = x.regs base ∧
      y.regs len = x.regs len ∧
      y.regs acc = ∑ j ∈ Finset.range (x.regs len), x.mem (x.regs base + j) := by
  set x₁ := x.set idx 0
  set x₂ := x₁.set acc 0
  set x₃ := x₂.set one 1
  have hs1 := traceExec_const (d := idx) (x := x) (by fits : Fits w 0)
  have hs2 := traceExec_const (d := acc) (x := x₁) (by fits : Fits w 0)
  have hs3 : TraceExec w (.op (.const (B := .standard) one 1)) x₂ x₃ 1 [] := traceExec_const h1
  let I (j : ℕ) (y : Data 7) : Prop :=
    y.mem = x.mem ∧ y.regs base = x.regs base ∧ y.regs len = x.regs len ∧ y.regs one = 1 ∧
      y.regs acc = ∑ i ∈ Finset.range j, x.mem (x.regs base + i)
  let trAt (j : ℕ) : List Probe := [.read (x.regs base + j) (x.mem (x.regs base + j))]
  have hloop := traceExec_loop_count (w := w) (N := x.regs len) (T := 4)
    (index := idx) (limit := len) (body := scanBody) I trAt (fun _ hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨hym, hyb, hyl, hyo, hya⟩ := hy
      have hle : ∑ i ∈ Finset.range (y.regs idx + 1), x.mem (x.regs base + i) ≤
          ∑ i ∈ Finset.range (x.regs len), x.mem (x.regs base + i) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_succ] at hle
      obtain ⟨z, hzb, hzm, hzb_r, hzl, hzo, hzi, hza⟩ :=
        scanBody_traceExec (w := w) hyo (by fits) (by rw [hya, hyb, hym]; fits) (by fits)
      refine ⟨z, ?_, ⟨hzm.trans hym, hzb_r.trans hyb, hzl.trans hyl, hzo, ?_⟩, hzi⟩
      · simpa only [trAt, hyb, hym] using hzb
      · rw [hza, hya, hyb, hym, Finset.sum_range_succ])
    (x := x₃) (Nat.zero_le _) ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨y, hyloop, ⟨hym, hyb, hyl, _, hya⟩, _⟩ := hloop
  refine ⟨y, ?_, hym, hyb, hyl, hya⟩
  have hfull := TraceExec.seq hs1 (TraceExec.seq hs2 (TraceExec.seq hs3 hyloop))
  have hidx0 : x₃.regs idx = 0 := rfl
  have htime : 1 + (1 + (1 + ((x.regs len - x₃.regs idx) * (4 + 2) + 2))) =
      6 * x.regs len + 5 := by
    omega
  have htr : [] ++ ([] ++ ([] ++ ((List.range (x.regs len - x₃.regs idx)).flatMap
      fun d => trAt (x₃.regs idx + d)))) = scanTrace x.mem (x.regs base) (x.regs len) := by
    simp only [hidx0, Nat.sub_zero, Nat.zero_add, List.nil_append, trAt, scanTrace]
    rw [← List.flatMap_singleton' (l := List.map _ _), List.flatMap_map]
  rw [htime, htr] at hfull
  exact hfull

/-- **Certified simultaneous Word-RAM and external-memory linear scan theorem:**
on the **same** `WordRAM.TraceExec` execution of `scanProgram` over `[base, base + n)`,
1. `y.mem = x.mem` and `y.regs acc = ∑ j < n, x.mem (base + j)` (exact sum correctness),
2. exact Word-RAM instruction count `6 * n + 5` (and `WordRAM.Exec` via `TraceExec.exec`),
3. for every `(M, B)` external-memory configuration `P : Params` (`0 < B ≤ M`),
   * ideal-cache and LRU I/O counts are equal on the emitted trace,
   * both are at most `⌈n / B⌉ + 1` (and `0` when `n = 0`), and
   * if `P.blockSize ∣ base`, both equal exactly `⌈n / B⌉`. -/
theorem scanProgram_spec {w : ℕ} (x : Data 7)
    (h1 : Fits w 1)
    (haddr : Fits w (x.regs base + x.regs len))
    (hsum : Fits w (∑ j ∈ Finset.range (x.regs len), x.mem (x.regs base + j))) :
    ∃ y ts, TraceExec w scanProgram x y (6 * x.regs len + 5) ts ∧
      y.mem = x.mem ∧
      y.regs acc = ∑ j ∈ Finset.range (x.regs len), x.mem (x.regs base + j) ∧
      ∀ P : Params,
        idealIOCost P ∅ (traceBlocks P.blockSize ts) =
            lruIOCost P ∅ (traceBlocks P.blockSize ts) ∧
          lruIOCost P ∅ (traceBlocks P.blockSize ts) ≤
            (x.regs len + P.blockSize - 1) / P.blockSize + 1 ∧
          (P.blockSize ∣ x.regs base →
            lruIOCost P ∅ (traceBlocks P.blockSize ts) =
              (x.regs len + P.blockSize - 1) / P.blockSize) := by
  obtain ⟨y, htr, hym, _, _, hya⟩ := scanProgram_traceExec x h1 haddr hsum
  refine ⟨y, scanTrace x.mem (x.regs base) (x.regs len), htr, hym, hya, fun P => ?_⟩
  rw [traceBlocks_scanTrace]
  have hmono := pairwise_le_contiguousBlocks P.blockSize (x.regs base) (x.regs len)
  exact ⟨by rw [idealIOCost_empty_of_pairwise_le P hmono, lruIOCost_empty_of_pairwise_le P hmono],
    lruIOCost_contiguousBlocks_le P ∅ (x.regs base) (x.regs len),
    fun hdvd => lruIOCost_empty_contiguousBlocks_of_dvd P hdvd (x.regs len)⟩

end Cslib.ExternalMemory.Scan
