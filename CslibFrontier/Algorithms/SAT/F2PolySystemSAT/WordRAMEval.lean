/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Basic
public import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.Probabilistic
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Algorithms.SAT.F2PolySystemSAT.WordRAMFMT
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LPTWY Word-RAM Register File, Frame Invariant, and Core Evaluation Subroutines

Register layout (`LptwyReg`), contiguous scratch-memory base addresses (`lptwyValsBase` through
`lptwyVotesBase`), immutable execution frame (`LptwyFrame`), and verified deterministic evaluation
subroutines on `Code .standard 38`:

1. `popcountCode`: computes `#(maskSet n₁ xMask)` into `lCnt` in `6 * n₁ + 5` instructions.
2. `evalSysCode`: evaluates all `m` polynomials of `sys` at `(xReg, yReg)`, writing values to
   `lptwyValsBase sys` and `sys.solutionIndicator` to `fAcc` in `15 * sys.syntaxSize + 5`
   instructions (`evalSysCode_spec`).
3. `evalFRCode`: evaluates the `r`-fold isolating product `F_R` from `lptwyRBase sys` and
   `lptwyValsBase sys` into `fAcc` in `9 * (r * m) + 10 * r + 5` instructions (`evalFRCode_spec`).

## Main definitions

* `Cslib.Algorithms.SAT.LptwyInternal.LptwyFrame`: immutable register and input-memory frame
  preserved throughout the LPTWY Word-RAM program.
* `Cslib.Algorithms.SAT.LptwyInternal.LptwyRandMem`,
  `Cslib.Algorithms.SAT.LptwyInternal.EvalSysPost`,
  `Cslib.Algorithms.SAT.LptwyInternal.EvalFRPost`: `Prop`-valued memory and postcondition
  structures for the LPTWY evaluation subroutines.
* `Cslib.Algorithms.SAT.LptwyInternal.popcountCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.evalSysCode`,
  `Cslib.Algorithms.SAT.LptwyInternal.evalFRCode`: deterministic evaluation subroutines.

## Main results

* `Cslib.Algorithms.SAT.LptwyInternal.popcountCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.evalSysCode_spec`,
  `Cslib.Algorithms.SAT.LptwyInternal.evalFRCode_spec`: exact functional and instruction-count
  specifications of the three core evaluation subroutines.
* `Cslib.Algorithms.SAT.LptwyInternal.lptwy_xLoop_spec`: shared `xReg ∈ [0, 2 ^ n₁)` loop driver.

## Implementation notes

* All 21 frame registers occupy indices `0..20`, allowing subroutines that only touch higher
  scratch registers to preserve `LptwyFrame` via a single index bound (`LptwyFrame.of_delimit`).
* `WordRAMSubroutines` publicly imports this module while `WordRAMProgram` imports
  `WordRAMSubroutines` privately, keeping internal Word-RAM register assignments and subroutines out
  of the public API of `CslibFrontier.Algorithms.SAT.F2PolySystemSAT`.
-/

public section

namespace Cslib.Algorithms.SAT.LptwyInternal

open Cslib Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Cslib.WordRAM Cslib.WordRAM.Block Finset
open scoped BigOperators

attribute [local wram_arith] F2PolySystem.syntaxSize lptwyWordBound lptwyWordRAMTime

/-! ### Register File, Memory Layout, and Immutable Execution Frame -/

/-! #### Register file (`LptwyReg`)

Named register indices for the 38-register LPTWY Word-RAM program. Registers `0..20` hold the
immutable execution frame (`LptwyFrame`); registers `21..37` hold loop indices and scratch. -/
namespace LptwyReg
/-- Constant `0`. -/
abbrev zero : Fin 38 := 0
/-- Constant `1`. -/
abbrev one : Fin 38 := 1
/-- Number of variables `n`. -/
abbrev nReg : Fin 38 := 2
/-- Degree bound `d`. -/
abbrev dReg : Fin 38 := 3
/-- Number of polynomial equations `m`. -/
abbrev mReg : Fin 38 := 4
/-- Number of independent amplification rounds `reps`. -/
abbrev repsReg : Fin 38 := 5
/-- Prefix dimension `n₁ = n - lptwyBlock n d`. -/
abbrev n1Reg : Fin 38 := 6
/-- Suffix block dimension `n₂ = lptwyBlock n d`. -/
abbrev n2Reg : Fin 38 := 7
/-- Prefix table size `2 ^ n₁`. -/
abbrev powN1 : Fin 38 := 8
/-- Suffix table size `2 ^ n₂`. -/
abbrev powN2 : Fin 38 := 9
/-- Number of random linear combinations `r = n₂ + 3`. -/
abbrev rReg : Fin 38 := 10
/-- Matrix entry count `r * m`. -/
abbrev rmReg : Fin 38 := 11
/-- Copy count per round `t = 2 * n₂ + 1`. -/
abbrev tReg : Fin 38 := 12
/-- Low-degree cutoff `K = (n₂ + 3) * d`. -/
abbrev kReg : Fin 38 := 13
/-- Verification candidate budget `B = 2 ^ (n₁ - n₂)`. -/
abbrev bReg : Fin 38 := 14
/-- Base address `5` of the encoded polynomial list. -/
abbrev sysBase : Fin 38 := 15
/-- Base address of the `m`-word polynomial evaluation buffer. -/
abbrev valsBase : Fin 38 := 16
/-- Base address of the `(r * m)`-word random matrix `R`. -/
abbrev rBase : Fin 38 := 17
/-- Base address of the `2 ^ n₂`-word random mask `G`. -/
abbrev gBase : Fin 38 := 18
/-- Base address of the `2 ^ n₁`-word FMT scratch table. -/
abbrev tblBase : Fin 38 := 19
/-- Base address of the `2 ^ n₁`-word prefix vote accumulator. -/
abbrev votesBase : Fin 38 := 20
/-- Current amplification round index `0 .. reps - 1`. -/
abbrev repIdx : Fin 38 := 21
/-- Final decision output register (`1` iff a verified solution was found). -/
abbrev foundReg : Fin 38 := 22
/-- Current copy index (or checked-candidate counter during verification). -/
abbrev copyIdx : Fin 38 := 23
/-- Current prefix assignment mask `xMask ∈ [0, 2 ^ n₁)`. -/
abbrev xReg : Fin 38 := 24
/-- Current suffix assignment mask `yMask ∈ [0, 2 ^ n₂)`. -/
abbrev yReg : Fin 38 := 25
/-- Partial-sum or solution-found accumulator across `y`. -/
abbrev sAcc : Fin 38 := 26
/-- Product accumulator for `solutionIndicator` or `isolatingProduct`. -/
abbrev fAcc : Fin 38 := 27
/-- Read cursor into encoded polynomials or matrix rows. -/
abbrev ptr : Fin 38 := 28
/-- Loop index for polynomials, matrix rows, or bit positions. -/
abbrev iReg : Fin 38 := 29
/-- Number of monomials in the current polynomial. -/
abbrev mLim : Fin 38 := 30
/-- Current monomial index. -/
abbrev mCnt : Fin 38 := 31
/-- Running XOR sum for the current polynomial or row dot product. -/
abbrev polyVal : Fin 38 := 32
/-- Number of literals in the current monomial (or bit-shift scratch). -/
abbrev lLim : Fin 38 := 33
/-- Current literal index / popcount accumulator. -/
abbrev lCnt : Fin 38 := 34
/-- Running conjunction value of the current monomial. -/
abbrev monoVal : Fin 38 := 35
/-- Scratch value register. -/
abbrev vVal : Fin 38 := 36
/-- Scratch memory address register. -/
abbrev addr : Fin 38 := 37
end LptwyReg

/-- Scratch-memory base address for the `m` polynomial evaluations. -/
abbrev lptwyValsBase {n m : ℕ} (sys : F2PolySystem n m) : ℕ := 5 + sys.syntaxSize
/-- Scratch-memory base address for the `(n₂ + 3) * m` random matrix `R`. -/
abbrev lptwyRBase {n m : ℕ} (sys : F2PolySystem n m) : ℕ := lptwyValsBase sys + m
/-- Scratch-memory base address for the `2 ^ n₂` random mask `G`. -/
abbrev lptwyGBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyRBase sys + (lptwyBlock n d + 3) * m
/-- Scratch-memory base address for the `2 ^ n₁` FMT table. -/
abbrev lptwyTblBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyGBase d sys + 2 ^ lptwyBlock n d
/-- Scratch-memory base address for the `2 ^ n₁` majority vote counts. -/
abbrev lptwyVotesBase {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m) : ℕ :=
  lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d)

attribute [local wram_arith] lptwyValsBase lptwyRBase lptwyGBase lptwyTblBase lptwyVotesBase

/-- Immutable register and input-memory frame preserved throughout `lptwyCode`. -/
structure LptwyFrame {n m : ℕ} (d reps : ℕ) (sys : F2PolySystem n m) (x : Data 38) : Prop where
  /-- `LptwyReg.zero` holds `0`. -/
  zero_eq : x.regs LptwyReg.zero = 0
  /-- `LptwyReg.one` holds `1`. -/
  one_eq : x.regs LptwyReg.one = 1
  /-- `LptwyReg.nReg` holds `n`. -/
  n_eq : x.regs LptwyReg.nReg = n
  /-- `LptwyReg.dReg` holds `d`. -/
  d_eq : x.regs LptwyReg.dReg = d
  /-- `LptwyReg.mReg` holds `m`. -/
  m_eq : x.regs LptwyReg.mReg = m
  /-- `LptwyReg.repsReg` holds `reps`. -/
  reps_eq : x.regs LptwyReg.repsReg = reps
  /-- `LptwyReg.n1Reg` holds `n - lptwyBlock n d`. -/
  n1_eq : x.regs LptwyReg.n1Reg = n - lptwyBlock n d
  /-- `LptwyReg.n2Reg` holds `lptwyBlock n d`. -/
  n2_eq : x.regs LptwyReg.n2Reg = lptwyBlock n d
  /-- `LptwyReg.powN1` holds `2 ^ (n - lptwyBlock n d)`. -/
  powN1_eq : x.regs LptwyReg.powN1 = 2 ^ (n - lptwyBlock n d)
  /-- `LptwyReg.powN2` holds `2 ^ lptwyBlock n d`. -/
  powN2_eq : x.regs LptwyReg.powN2 = 2 ^ lptwyBlock n d
  /-- `LptwyReg.rReg` holds `lptwyBlock n d + 3`. -/
  r_eq : x.regs LptwyReg.rReg = lptwyBlock n d + 3
  /-- `LptwyReg.rmReg` holds `(lptwyBlock n d + 3) * m`. -/
  rm_eq : x.regs LptwyReg.rmReg = (lptwyBlock n d + 3) * m
  /-- `LptwyReg.tReg` holds `2 * lptwyBlock n d + 1`. -/
  t_eq : x.regs LptwyReg.tReg = 2 * lptwyBlock n d + 1
  /-- `LptwyReg.kReg` holds `(lptwyBlock n d + 3) * d`. -/
  k_eq : x.regs LptwyReg.kReg = (lptwyBlock n d + 3) * d
  /-- `LptwyReg.bReg` holds `2 ^ (n - lptwyBlock n d - lptwyBlock n d)`. -/
  b_eq : x.regs LptwyReg.bReg = 2 ^ (n - lptwyBlock n d - lptwyBlock n d)
  /-- `LptwyReg.sysBase` holds `5`. -/
  sysBase_eq : x.regs LptwyReg.sysBase = 5
  /-- `LptwyReg.valsBase` holds `lptwyValsBase sys`. -/
  valsBase_eq : x.regs LptwyReg.valsBase = lptwyValsBase sys
  /-- `LptwyReg.rBase` holds `lptwyRBase sys`. -/
  rBase_eq : x.regs LptwyReg.rBase = lptwyRBase sys
  /-- `LptwyReg.gBase` holds `lptwyGBase d sys`. -/
  gBase_eq : x.regs LptwyReg.gBase = lptwyGBase d sys
  /-- `LptwyReg.tblBase` holds `lptwyTblBase d sys`. -/
  tblBase_eq : x.regs LptwyReg.tblBase = lptwyTblBase d sys
  /-- `LptwyReg.votesBase` holds `lptwyVotesBase d sys`. -/
  votesBase_eq : x.regs LptwyReg.votesBase = lptwyVotesBase d sys
  /-- Encoded polynomial list sits unmodified starting at address `5`. -/
  sys_mem : HoldsList 5 (encodePolys sys) x.mem

/-- Memory layout predicate bundling both the sampled random matrix `R` at `lptwyRBase sys` and the
sampled suffix mask `G` at `lptwyGBase d sys`. -/
structure LptwyRandMem {n m : ℕ} (d : ℕ) (sys : F2PolySystem n m)
    (rg : LptwyCopyRand (lptwyBlock n d) m) (mem : ℕ → ℕ) : Prop where
  /-- Row-major matrix `R` stored at `lptwyRBase sys`. -/
  r_mem : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
    mem (lptwyRBase sys + j.val * m + i.val) = (rg.fst j i).val
  /-- Suffix mask `G` stored at `lptwyGBase d sys`. -/
  g_mem : ∀ yIdx : Fin (2 ^ lptwyBlock n d),
    mem (lptwyGBase d sys + yIdx.val) =
      (rg.snd ((BitString.equivFin (lptwyBlock n d)).symm yIdx)).val

/-- Postcondition of `evalSysCode`: polynomial values at `lptwyValsBase sys`, exact solution
indicator in `fAcc`, memory framing outside `[valsBase, valsBase + m)`, and registers `< 27`
preserved. -/
structure EvalSysPost {n m : ℕ} (sys : F2PolySystem n m) (zBit : BitString n)
    (x y : Data 38) : Prop where
  /-- Each polynomial evaluation `(sys.polys i).eval zBit` is stored at `valsBase + i`. -/
  vals_mem : ∀ i : Fin m, y.mem (lptwyValsBase sys + i.val) = ((sys.polys i).eval zBit).val
  /-- `fAcc` holds `(sys.solutionIndicator zBit).val`. -/
  fAcc_eq : y.regs LptwyReg.fAcc = (sys.solutionIndicator zBit).val
  /-- Memory outside `[valsBase, valsBase + m)` is unchanged. -/
  mem_outside : ∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a
  /-- Registers `< 27` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i

/-- Postcondition of `evalFRCode`: memory untouched, exact `F_R` value in `fAcc`, and registers
`< 27` preserved. -/
structure EvalFRPost {n m : ℕ} (d : ℕ)
    (R : Matrix (Fin (lptwyBlock n d + 3)) (Fin m) (ZMod 2))
    (vals : Fin m → ZMod 2) (x y : Data 38) : Prop where
  /-- Memory is completely preserved. -/
  mem_eq : y.mem = x.mem
  /-- `fAcc` holds `(∏ j, (1 + ∑ i, R j i * vals i)).val`. -/
  fAcc_eq : y.regs LptwyReg.fAcc =
    (∏ j : Fin (lptwyBlock n d + 3), (1 + ∑ i : Fin m, R j i * vals i)).val
  /-- Registers `< 27` are unchanged. -/
  regs_lt : ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i

section FrameHelpers

variable {w n m d reps : ℕ}

/-- Frame preservation from register preservation on `< 21` and memory preservation below
`lptwyValsBase sys`. -/
theorem LptwyFrame.of_delimit {sys : F2PolySystem n m} {x y : Data 38}
    (hx : LptwyFrame d reps sys x)
    (hregs : ∀ i : Fin 38, i.val < 21 → y.regs i = x.regs i)
    (hmem : ∀ a, a < lptwyValsBase sys → y.mem a = x.mem a) :
    LptwyFrame d reps sys y := by
  struct_frame hx
  intro idx
  have hlt : 5 + idx.val < lptwyValsBase sys := by
    have hidx := idx.isLt
    simp only [length_encodePolys] at hidx
    wram_omega
  exact (hmem (5 + idx.val) hlt).trans (hx.sys_mem idx)

/-- Transport `LptwyRandMem` across any memory update agreeing on `[rBase, tblBase)`. -/
theorem LptwyRandMem.of_agree {sys : F2PolySystem n m}
    {rg : LptwyCopyRand (lptwyBlock n d) m} {mem mem' : ℕ → ℕ}
    (h : LptwyRandMem d sys rg mem)
    (hagree : ∀ a, lptwyRBase sys ≤ a → a < lptwyTblBase d sys → mem' a = mem a) :
    LptwyRandMem d sys rg mem' where
  r_mem j i := by
    have hlt : j.val * m + i.val < (lptwyBlock n d + 3) * m := by
      simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt j.isLt i.isLt
    exact (hagree _ (by omega) (by wram_omega)).trans (h.r_mem j i)
  g_mem yIdx := by
    have hlt := yIdx.isLt
    exact (hagree _ (by wram_omega) (by wram_omega)).trans (h.g_mem yIdx)

private theorem m_le_syntaxSize (sys : F2PolySystem n m) : m ≤ sys.syntaxSize := by
  wram_omega

private theorem zmod2_val_mul_one_add (a b : ZMod 2) :
    (a * (1 + b)).val = a.val &&& (b.val ^^^ 1) := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;> decide

private theorem fin_filter_ge_eq_insert {m idx : ℕ} (hidx : idx < m) :
    (Finset.univ.filter fun j : Fin m => idx ≤ j.val) =
      insert ⟨idx, hidx⟩ (Finset.univ.filter fun j : Fin m => idx + 1 ≤ j.val) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem notMem_fin_filter_ge_succ {m idx : ℕ} (hidx : idx < m) :
    (⟨idx, hidx⟩ : Fin m) ∉ Finset.univ.filter fun j : Fin m => idx + 1 ≤ j.val := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private def encodePolysSuffix {n m : ℕ} (sys : F2PolySystem n m) (idx : ℕ) : List ℕ :=
  ((List.finRange m).drop idx).flatMap fun j => encodePoly (sys.polys j)

/-- The end of the vote array fits inside `lptwyWordBound d reps sys`. -/
theorem votes_end_le_wordBound (d reps : ℕ) (sys : F2PolySystem n m) :
    lptwyVotesBase d sys + 2 ^ (n - lptwyBlock n d) + 1 ≤ lptwyWordBound d reps sys := by
  have hm := m_le_syntaxSize sys
  have hpow := two_pow_lptwyBlock_le_prefix n d
  wram_omega

/-- Ordering inequalities between the contiguous LPTWY scratch-memory regions. -/
theorem lptwy_bases_le (d : ℕ) (sys : F2PolySystem n m) :
    lptwyValsBase sys + m ≤ lptwyRBase sys ∧
      lptwyRBase sys + (lptwyBlock n d + 3) * m ≤ lptwyGBase d sys ∧
      lptwyGBase d sys + 2 ^ lptwyBlock n d ≤ lptwyTblBase d sys ∧
      lptwyTblBase d sys + 2 ^ (n - lptwyBlock n d) ≤ lptwyVotesBase d sys ∧
      1 ≤ 2 ^ lptwyBlock n d ∧ 1 ≤ 2 ^ (n - lptwyBlock n d) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.one_le_two_pow, Nat.one_le_two_pow⟩

/-- Shared driver for `xReg ∈ [0, 2 ^ n₁)` counting loops over prefix assignments. -/
theorem lptwy_xLoop_spec {T : ℕ} (sys : F2PolySystem n m)
    (body : Code .standard 38) (P : ℕ → Data 38 → Prop) (x : Data 38)
    (hframe : LptwyFrame d reps sys x)
    (hP0 : P 0 (x.set LptwyReg.xReg 0))
    (hlim : ∀ s k, P k s → s.regs LptwyReg.powN1 = 2 ^ (n - lptwyBlock n d))
    (hstep : ∀ s, P (s.regs LptwyReg.xReg) s → s.regs LptwyReg.xReg < 2 ^ (n - lptwyBlock n d) →
      ∃ y, ExecWithin w body s y T ∧ P (s.regs LptwyReg.xReg + 1) y ∧
        y.regs LptwyReg.xReg = s.regs LptwyReg.xReg + 1) :
    ∃ y, ExecWithin w
        (open LptwyReg in ram[xReg ← zero; ⟪.loop (.lt xReg powN1) body⟫]) x y
        ((T + 2) * 2 ^ (n - lptwyBlock n d) + 3) ∧ P (2 ^ (n - lptwyBlock n d)) y := by
  wram_exec [hframe.zero_eq]
  obtain ⟨y, hy, hPN, _⟩ := ExecWithin.loop_count (B := .standard) (w := w)
    (N := 2 ^ (n - lptwyBlock n d)) (T := T)
    (index := LptwyReg.xReg) (limit := LptwyReg.powN1) (body := body)
    (x := x.set LptwyReg.xReg 0) P (fun s hs => hlim s _ hs) hstep (Nat.zero_le _) hP0
  have hy' : ExecWithin w (.loop (.lt LptwyReg.xReg LptwyReg.powN1) body)
      (x.set LptwyReg.xReg 0) y ((T + 2) * 2 ^ (n - lptwyBlock n d) + 2) :=
    hy.mono (by
      simp only [Data.set_regs, Function.update_self, Nat.sub_zero]
      ring_nf
      omega)
  exact WP.of_spec ⟨y, hy', hPN⟩ fun y hPy => ⟨by omega, hPy⟩

end FrameHelpers

/-! ### Subroutine 1: `popcountCode` (Hamming Weight `#(maskSet n₁ xMask)`) -/

section Popcount

/-- Loop body of `popcountCode`: shifts `lLim` right by one bit and adds the LSB into `lCnt`. -/
@[expose] def popcountBody : Code .standard 38 :=
  open LptwyReg in ram[
  vVal ← lLim &&& one;
  lCnt ← lCnt + vVal;
  lLim ← lLim >>> one;
  iReg ← iReg + one ]

/-- Computes `#(maskSet n₁ xMask)` into `LptwyReg.lCnt`. -/
@[expose] def popcountCode : Code .standard 38 :=
  open LptwyReg in ram[
  lCnt ← zero;
  lLim ← xReg;
  iReg ← zero;
  ⟪.loop (.lt iReg n1Reg) popcountBody⟫ ]

private theorem popcountBody_preserves (i : Fin 38) (hi : i.val < 29) :
    popcountBody.Preserves i := by
  revert i hi
  decide +kernel

private theorem card_maskSet_succ (x j : ℕ) :
    #(Finset.univ.filter fun i : Fin (j + 1) => x.testBit i.val = true) =
      #(Finset.univ.filter fun i : Fin j => x.testBit i.val = true) + ((x >>> j) &&& 1) := by
  have hsplit :
      #(Finset.univ.filter fun i : Fin (j + 1) => x.testBit i.val = true) =
      ∑ i : Fin (j + 1), if x.testBit i.val = true then 1 else 0 :=
    Finset.card_filter _ _
  have hsplit' :
      #(Finset.univ.filter fun i : Fin j => x.testBit i.val = true) =
      ∑ i : Fin j, if x.testBit i.val = true then 1 else 0 :=
    Finset.card_filter _ _
  rw [hsplit, hsplit', Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.val_last, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem popcountLoop_spec {w n₁ xMask : ℕ} (s0 : Data 38)
    (ho : s0.regs LptwyReg.one = 1) (hn1 : s0.regs LptwyReg.n1Reg = n₁)
    (hi0 : s0.regs LptwyReg.iReg = 0) (hc0 : s0.regs LptwyReg.lCnt = 0)
    (hl0 : s0.regs LptwyReg.lLim = xMask)
    (hfit_n1 : Fits w n₁) (hfit_x : Fits w xMask) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.iReg LptwyReg.n1Reg) popcountBody) s0 y (6 * n₁ + 2) ∧
      y.mem = s0.mem ∧
      y.regs LptwyReg.lCnt = #(maskSet n₁ xMask) ∧
      ∀ i : Fin 38, i.val < 29 → y.regs i = s0.regs i := by
  -- Count set bits in `xMask` across bit positions `0 .. n₁ - 1` by shifting right each step.
  wram_loop_count
    (fun j s => s.mem = s0.mem ∧
      s.regs LptwyReg.lCnt = #(Finset.univ.filter fun i : Fin j => xMask.testBit i.val = true) ∧
      s.regs LptwyReg.lLim = xMask >>> j)
    limit n₁ cost 4 [hn1, hi0]
  · refine ⟨?_, by rw [hl0, Nat.shiftRight_zero]⟩
    rw [hc0, hi0]
    simp
  · intro j hjlt vr m hj_eq ⟨hsm, hsc, hsl⟩
    have hbit_le : (xMask >>> j) &&& 1 ≤ 1 := by
      rw [Nat.and_one_is_mod]
      omega
    have hcnt_le : #(Finset.univ.filter fun i : Fin j => xMask.testBit i.val = true) ≤ j := by
      calc _ ≤ #(Finset.univ : Finset (Fin j)) := Finset.card_filter_le _ _
        _ = j := by rw [Finset.card_univ, Fintype.card_fin]
    wram_exec (disch := first | assumption | fits | omega) [popcountBody, ho, hj_eq, hsc, hsl]
    refine ⟨by wram_simp, by wram_simp [hsm], ?_, ?_⟩
    · wram_simp
      exact (card_maskSet_succ xMask j).symm
    · wram_simp [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ]
  · intro vr m _ ⟨hym, hyc, _⟩
    refine ⟨by omega, hym, hyc, fun i hi => ?_⟩
    wram_simp [Data.havoc_regs_of_preserves (popcountBody_preserves i hi)]

/-- Specification of `popcountCode`: computes `#(maskSet n₁ xMask)` into `lCnt` in `6 * n₁ + 5`
instructions without touching memory or registers `< 29`. -/
theorem popcountCode_spec {w n₁ xMask : ℕ} (x : Data 38)
    (hz : x.regs LptwyReg.zero = 0) (ho : x.regs LptwyReg.one = 1)
    (hn1 : x.regs LptwyReg.n1Reg = n₁) (hx : x.regs LptwyReg.xReg = xMask)
    (hfit_n1 : Fits w n₁) (hfit_x : Fits w xMask) :
    ∃ y, ExecWithin w popcountCode x y (6 * n₁ + 5) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.lCnt = #(maskSet n₁ xMask) ∧
      ∀ i : Fin 38, i.val < 29 → y.regs i = x.regs i := by
  wram_exec (disch := first | assumption | fits | omega) [popcountCode, hz, hx]
  refine WP.of_spec (popcountLoop_spec _ (by wram_simp [ho]) (by wram_simp [hn1])
    (by wram_simp) (by wram_simp) (by wram_simp) hfit_n1 hfit_x) ?_
  intro y ⟨hym, hyc, hyregs⟩
  refine ⟨by omega, hym, hyc, fun i hi => (hyregs i hi).trans ?_⟩
  update_simp [LptwyReg.iReg, LptwyReg.lLim, LptwyReg.lCnt]

end Popcount

/-! ### Subroutine 2: `evalSysCode` (Polynomial System Evaluation at `(xReg, yReg)`) -/

section EvalSys

/-- Inner loop body evaluating one variable literal inside a monomial. -/
@[expose] def evalLitBody : Code .standard 38 :=
  open LptwyReg in ram[
  vVal ← *ptr;
  ptr ← ptr + one;
  if vVal < n1Reg then [
    vVal ← xReg >>> vVal
  ] else [
    addr ← vVal - n1Reg;
    vVal ← yReg >>> addr
  ];
  vVal ← vVal &&& one;
  monoVal ← monoVal &&& vVal;
  lCnt ← lCnt + one ]

/-- Middle loop body evaluating one monomial and XORing it into `polyVal`. -/
@[expose] def evalMonoBody : Code .standard 38 :=
  open LptwyReg in ram[
  lLim ← *ptr;
  ptr ← ptr + one;
  monoVal ← one;
  lCnt ← zero;
  ⟪.loop (.lt lCnt lLim) evalLitBody⟫;
  polyVal ← polyVal ^^^ monoVal;
  mCnt ← mCnt + one ]

/-- Outer loop body evaluating one polynomial, storing it at `valsBase + iReg`, and updating
`fAcc`. -/
@[expose] def evalPolyBody : Code .standard 38 :=
  open LptwyReg in ram[
  mLim ← *ptr;
  ptr ← ptr + one;
  polyVal ← zero;
  mCnt ← zero;
  ⟪.loop (.lt mCnt mLim) evalMonoBody⟫;
  addr ← valsBase + iReg;
  *addr ← polyVal;
  vVal ← polyVal ^^^ one;
  fAcc ← fAcc &&& vVal;
  iReg ← iReg + one ]

/-- Evaluates all `m` polynomials in `sys` at `(xReg, yReg)` into `valsBase` and `fAcc`. -/
@[expose] def evalSysCode : Code .standard 38 :=
  open LptwyReg in ram[
  ptr ← sysBase;
  iReg ← zero;
  fAcc ← one;
  ⟪.loop (.lt iReg mReg) evalPolyBody⟫ ]

private theorem evalLitBody_preserves (i : Fin 38) (hi : i.val < 34) (hnp : i ≠ LptwyReg.ptr) :
    evalLitBody.Preserves i := by
  revert i hi hnp
  decide +kernel

private theorem bit_of_splitJoin {n₁ n₂ n xMask yMask : ℕ} (hsplit : n₁ + n₂ = n)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂) (v : Fin n) :
    ((if v.val < n₁ then xMask >>> v.val else yMask >>> (v.val - n₁)) &&& 1) =
      (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
        ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩) v).toNat := by
  simp only [splitJoin]
  by_cases hlt : v.val < n₁
  · rw [ite_eq_left hlt, dite_eq_left hlt, equivFin_symm_apply, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (xMask / 2 ^ v.val) with hm | hm <;> simp [hm]
  · rw [ite_eq_right hlt, dite_eq_right hlt, equivFin_symm_apply, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (yMask / 2 ^ (v.val - n₁)) with hm | hm <;> simp [hm]

private theorem evalLitLoop_spec {w n₁ n₂ n xMask yMask p₀ : ℕ} (hsplit : n₁ + n₂ = n)
    (mono : List (Fin n)) (suffix : List ℕ) (x : Data 38)
    (ho : x.regs LptwyReg.one = 1) (hn1 : x.regs LptwyReg.n1Reg = n₁)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hptr : x.regs LptwyReg.ptr = p₀) (hlCnt : x.regs LptwyReg.lCnt = 0)
    (hlLim : x.regs LptwyReg.lLim = mono.length) (hmono : x.regs LptwyReg.monoVal = 1)
    (hmem : HoldsList p₀ (mono.map Fin.val ++ suffix) x.mem)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂)
    (hfit_ptr : Fits w (p₀ + mono.length)) (hfit_n : Fits w (n + 1))
    (hfit_xy : Fits w (max xMask yMask + 1)) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.lCnt LptwyReg.lLim) evalLitBody) x y
        (11 * mono.length + 2) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.ptr = p₀ + mono.length ∧
      y.regs LptwyReg.monoVal =
        (F2Poly.evalMono mono (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
          ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩))).val ∧
      ∀ i : Fin 38, i.val < 34 → i ≠ LptwyReg.ptr → y.regs i = x.regs i := by
  let zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
    ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
  -- Scan literals of `mono` sequentially, maintaining their conjunction in `monoVal`.
  wram_loop_count
    (fun j s => s.mem = x.mem ∧ s.regs LptwyReg.ptr = p₀ + j ∧
      s.regs LptwyReg.monoVal = (if (mono.take j).all (fun v => zBit v) then 1 else 0))
    limit mono.length cost 9 [hlLim, hlCnt, hptr, hmono, List.take_zero, List.all_nil]
  · intro j hjlt vr m hj_eq ⟨hsm, hsptr, hsmono⟩
    set v : Fin n := mono[j]
    have hv_mem : m (p₀ + j) = v.val := by
      rw [hsm]
      have hget := hmem.get j (by
        simp only [List.length_append, List.length_map]
        omega)
      have hj_map : j < (mono.map Fin.val).length := by
        simp only [List.length_map]
        exact hjlt
      rwa [List.getElem_append_left hj_map, List.getElem_map] at hget
    have hbit_eq := bit_of_splitJoin hsplit hxlt hylt v
    have htake_succ : (mono.take (j + 1)).all (fun u => zBit u) =
        ((mono.take j).all (fun u => zBit u) && zBit v) := by
      rw [List.take_succ_eq_append_getElem hjlt, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true]
    have hand_eq (b1 b2 : Bool) :
        ((if b1 = true then 1 else 0) &&& b2.toNat) =
          if (b1 && b2) = true then 1 else 0 := by cases b1 <;> cases b2 <;> decide
    by_cases hvn : v.val < n₁
    · have hxb : (xMask >>> v.val) &&& 1 = (zBit v).toNat := by
        simpa only [hvn, ↓reduceIte] using hbit_eq
      wram_exec (disch := first | assumption | fits | omega)
        [evalLitBody, ho, hn1, hx, hy, hj_eq, hsptr, hsmono, hv_mem, hvn, hxb]
      refine ⟨by wram_simp, by wram_simp [hsm], ?_, by wram_simp [htake_succ, hand_eq]⟩
      wram_simp
      omega
    · have hyb : (yMask >>> (v.val - n₁)) &&& 1 = (zBit v).toNat := by
        simpa only [hvn, ↓reduceIte] using hbit_eq
      wram_exec (disch := first | assumption | fits | omega)
        [evalLitBody, ho, hn1, hx, hy, hj_eq, hsptr, hsmono, hv_mem, hvn, hyb]
      refine ⟨by wram_simp, by wram_simp [hsm], ?_, by wram_simp [htake_succ, hand_eq]⟩
      wram_simp
      omega
  · intro vr m _ ⟨hym, hyptr, hymono⟩
    refine ⟨by omega, hym, hyptr, ?_, fun i hi hnp => ?_⟩
    · rw [hymono, List.take_length]
      unfold F2Poly.evalMono
      split_ifs <;> decide
    · wram_simp [Data.havoc_regs_of_preserves (evalLitBody_preserves i hi hnp)]

private theorem evalMonoBody_spec {w n₁ n₂ n xMask yMask p₀ : ℕ} (hsplit : n₁ + n₂ = n)
    (mono : List (Fin n)) (suffix : List ℕ) (acc0 : ZMod 2) (x : Data 38)
    (hz : x.regs LptwyReg.zero = 0) (ho : x.regs LptwyReg.one = 1)
    (hn1 : x.regs LptwyReg.n1Reg = n₁)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hptr : x.regs LptwyReg.ptr = p₀) (hacc : x.regs LptwyReg.polyVal = acc0.val)
    (hmlt : x.regs LptwyReg.mCnt < x.regs LptwyReg.mLim)
    (hmem_head : x.mem p₀ = mono.length)
    (hmem_tail : HoldsList (p₀ + 1) (mono.map Fin.val ++ suffix) x.mem)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂)
    (hfit_p : Fits w (p₀ + 1 + mono.length)) (hfit_lim : Fits w (x.regs LptwyReg.mLim))
    (hfit_n : Fits w (n + 1)) (hfit_xy : Fits w (max xMask yMask + 1)) :
    ∃ s2, ExecWithin w evalMonoBody x s2 (11 * mono.length + 8) ∧
      s2.mem = x.mem ∧
      s2.regs LptwyReg.ptr = p₀ + 1 + mono.length ∧
      s2.regs LptwyReg.polyVal =
        (acc0 + F2Poly.evalMono mono (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
          ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩))).val ∧
      s2.regs LptwyReg.mCnt = x.regs LptwyReg.mCnt + 1 ∧
      ∀ i : Fin 38, i.val < 31 → i ≠ LptwyReg.ptr → s2.regs i = x.regs i := by
  let zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
    ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
  wram_exec (disch := first | assumption | fits | omega) [evalMonoBody, hz, ho, hptr, hmem_head]
  refine WP.of_spec (evalLitLoop_spec (p₀ := p₀ + 1) hsplit mono suffix _
      (by wram_simp [ho]) (by wram_simp [hn1]) (by wram_simp [hx]) (by wram_simp [hy])
      (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
      (by simpa only [Data.set_mem] using hmem_tail) hxlt hylt (by fits) hfit_n hfit_xy)
    fun s1 ⟨hs1m, hs1ptr, hs1mono, hs1regs⟩ => ?_
  have hs1_poly : s1.regs LptwyReg.polyVal = acc0.val :=
    (hs1regs LptwyReg.polyVal (by decide) (by decide)).trans (by wram_simp [hacc])
  have hs1_mcnt : s1.regs LptwyReg.mCnt = x.regs LptwyReg.mCnt :=
    (hs1regs LptwyReg.mCnt (by decide) (by decide)).trans (by wram_simp)
  have hs1_one : s1.regs LptwyReg.one = 1 :=
    (hs1regs LptwyReg.one (by decide) (by decide)).trans (by wram_simp [ho])
  have hfit_xor : Fits w (acc0.val ^^^ (F2Poly.evalMono mono zBit).val) :=
    fits_zmod2_xor acc0 (F2Poly.evalMono mono zBit) (by fits)
  wram_exec (disch := first | assumption | fits | omega) [hs1_poly, hs1mono, hs1_mcnt, hs1_one]
  refine ⟨hs1m, by wram_simp [hs1ptr], ?_, by wram_simp, fun i hi hnp => ?_⟩
  · wram_simp [← zmod2_val_add_eq_xor]
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
    refine (hs1regs i (by omega) hnp).trans ?_
    simp (discharger := first | exact Nat.lt_of_lt_of_le hi <| by decide | exact hnp) only
      [set_regs_of_lt, Data.set_regs_of_ne]

private theorem evalMonoLoop_spec {w n₁ n₂ n xMask yMask : ℕ} (hsplit : n₁ + n₂ = n)
    (hxlt : xMask < 2 ^ n₁) (hylt : yMask < 2 ^ n₂) (hfit_n : Fits w (n + 1))
    (hfit_xy : Fits w (max xMask yMask + 1)) :
    ∀ (ms : List (List (Fin n))) (suffix : List ℕ) (p₀ : ℕ) (acc0 : ZMod 2) (x : Data 38),
      x.regs LptwyReg.zero = 0 → x.regs LptwyReg.one = 1 → x.regs LptwyReg.n1Reg = n₁ →
      x.regs LptwyReg.xReg = xMask → x.regs LptwyReg.yReg = yMask →
      x.regs LptwyReg.ptr = p₀ → x.regs LptwyReg.polyVal = acc0.val →
      x.regs LptwyReg.mCnt + ms.length = x.regs LptwyReg.mLim →
      HoldsList p₀ (ms.flatMap encodeMono ++ suffix) x.mem →
      Fits w (p₀ + (ms.flatMap encodeMono).length) →
      Fits w (x.regs LptwyReg.mLim) →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.mCnt LptwyReg.mLim) evalMonoBody) x y
          (10 * ms.length + 11 * (ms.map List.length).sum + 2) ∧
        y.mem = x.mem ∧
        y.regs LptwyReg.ptr = p₀ + (ms.flatMap encodeMono).length ∧
        y.regs LptwyReg.polyVal =
          (acc0 + (ms.map fun m => F2Poly.evalMono m
            (splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
              ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩))).sum).val ∧
        ∀ i : Fin 38, i.val < 31 → i ≠ LptwyReg.ptr → y.regs i = x.regs i
  | [], _, p₀, acc0, x, _, _, _, _, _, hptr, hacc, hm, _, _, _ => by
    have heq : x.regs LptwyReg.mCnt = x.regs LptwyReg.mLim := by
      simp only [List.length_nil, Nat.add_zero] at hm
      exact hm
    have hcond : ¬(Cond.lt LptwyReg.mCnt LptwyReg.mLim).Holds x := by
      rw [Cond.holds_lt, heq]
      exact lt_irrefl _
    exact ⟨x, (ExecWithin.loop_exit hcond).mono (by simp), rfl, by simpa using hptr,
      by simp only [List.map_nil, List.sum_nil, add_zero, hacc], fun _ _ _ => rfl⟩
  | mono :: rest, suffix, p₀, acc0, x, hz, ho, hn1, hx, hy, hptr, hacc, hm, hmem, hfit_p,
      hfit_lim => by
    set zBit := splitJoin hsplit ((BitString.equivFin n₁).symm ⟨xMask, hxlt⟩)
      ((BitString.equivFin n₂).symm ⟨yMask, hylt⟩)
    have hmlt : x.regs LptwyReg.mCnt < x.regs LptwyReg.mLim := by
      simp only [List.length_cons] at hm
      omega
    have hcond : (Cond.lt LptwyReg.mCnt LptwyReg.mLim).Holds x := hmlt
    have hmem_cons := holdsList_cons_iff.mp (by
      simpa only [List.flatMap_cons, encodeMono, List.cons_append] using hmem)
    have hmem_tail : HoldsList (p₀ + 1) (mono.map Fin.val ++ (rest.flatMap encodeMono ++ suffix))
        x.mem := by simpa only [List.append_assoc] using hmem_cons.right
    have hlen_split : ((mono :: rest).flatMap encodeMono).length =
        1 + mono.length + (rest.flatMap encodeMono).length := by
      simp only [List.flatMap_cons, List.length_append, encodeMono, List.length_cons,
        List.length_map]
      omega
    obtain ⟨s2, hs2_exec, hs2m, hs2ptr, hs2poly, hs2mcnt, hs2regs⟩ :=
      evalMonoBody_spec hsplit mono (rest.flatMap encodeMono ++ suffix) acc0 x hz ho hn1 hx hy
        hptr hacc hmlt hmem_cons.left hmem_tail hxlt hylt (by fits) hfit_lim hfit_n hfit_xy
    have hrest_mem :
        HoldsList (p₀ + 1 + mono.length) (rest.flatMap encodeMono ++ suffix) s2.mem := by
      rw [hs2m]
      simpa only [List.length_map, Nat.add_assoc] using (holdsList_append_iff.mp hmem_tail).right
    have hm' : s2.regs LptwyReg.mCnt + rest.length = s2.regs LptwyReg.mLim := by
      rw [hs2mcnt, hs2regs LptwyReg.mLim (by decide) (by decide)]
      simp only [List.length_cons] at hm
      omega
    obtain ⟨y, hy_exec, hym, hyptr, hypoly, hyregs⟩ := evalMonoLoop_spec hsplit hxlt hylt hfit_n
      hfit_xy rest suffix (p₀ + 1 + mono.length) (acc0 + F2Poly.evalMono mono zBit) s2
      ((hs2regs LptwyReg.zero (by decide) (by decide)).trans hz)
      ((hs2regs LptwyReg.one (by decide) (by decide)).trans ho)
      ((hs2regs LptwyReg.n1Reg (by decide) (by decide)).trans hn1)
      ((hs2regs LptwyReg.xReg (by decide) (by decide)).trans hx)
      ((hs2regs LptwyReg.yReg (by decide) (by decide)).trans hy)
      hs2ptr hs2poly hm' hrest_mem (by fits)
      ((hs2regs LptwyReg.mLim (by decide) (by decide)).symm ▸ hfit_lim)
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hym.trans hs2m,
      by omega, by rw [hypoly, List.map_cons, List.sum_cons, add_assoc],
      fun i hi hnp => (hyregs i hi hnp).trans (hs2regs i hi hnp)⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

section EvalSysMain

variable {w n m d reps : ℕ}

private theorem evalPolyBody_spec {xMask yMask idx p₀ : ℕ}
    (sys : F2PolySystem n m) (curPoly : F2Poly n) (restWords : List ℕ) (allZ : ZMod 2)
    (s : Data 38)
    (hs_z : s.regs LptwyReg.zero = 0) (hs_o : s.regs LptwyReg.one = 1)
    (hs_n1 : s.regs LptwyReg.n1Reg = n - lptwyBlock n d)
    (hs_x : s.regs LptwyReg.xReg = xMask) (hs_y : s.regs LptwyReg.yReg = yMask)
    (hs_vb : s.regs LptwyReg.valsBase = lptwyValsBase sys)
    (hptr : s.regs LptwyReg.ptr = p₀) (hiReg : s.regs LptwyReg.iReg = idx)
    (hfAcc : s.regs LptwyReg.fAcc = allZ.val) (hidx_lt : idx < m)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hmem : HoldsList p₀ (encodePoly curPoly ++ restWords) s.mem)
    (hpend : p₀ + (encodePoly curPoly).length + restWords.length = lptwyValsBase sys)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ s2, ExecWithin w evalPolyBody s s2 (15 * (encodePoly curPoly).length - 2) ∧
      s2.mem = Function.update s.mem (lptwyValsBase sys + idx)
        (curPoly.eval (lptwySplitBit hxlt hylt)).val ∧
      s2.regs LptwyReg.ptr = p₀ + (encodePoly curPoly).length ∧
      s2.regs LptwyReg.iReg = idx + 1 ∧
      s2.regs LptwyReg.fAcc = (allZ * (1 + curPoly.eval (lptwySplitBit hxlt hylt))).val ∧
      ∀ i : Fin 38, i.val < 27 → s2.regs i = s.regs i := by
  set n₂ := lptwyBlock n d
  set n₁ := n - n₂
  have hsplit : n₁ + n₂ = n := lptwyPrefix_add_block n d
  set zBit := lptwySplitBit hxlt hylt
  have hwb : lptwyWordBound d reps sys =
      4 * (sys.syntaxSize + 2 ^ n₁ + (n₂ + 3) * m + (n₂ + 3) * d + 2 * n + 18 * d + reps + 64) :=
    rfl
  have hm_le := m_le_syntaxSize sys
  have hpow := two_pow_lptwyBlock_le_prefix n d
  have hvb_def : lptwyValsBase sys = 5 + sys.syntaxSize := rfl
  have hcons := holdsList_cons_iff.mp (by simpa only [encodePoly, List.cons_append] using hmem)
  have hmem_head : s.mem p₀ = curPoly.monomials.length := hcons.left
  have hlen_p :
      (encodePoly curPoly).length = 1 + (curPoly.monomials.flatMap encodeMono).length := by
    simp only [encodePoly, List.length_cons]
    omega
  have hlen_p2 := length_encodePoly curPoly
  wram_exec (disch := first | assumption | fits | omega)
    [evalPolyBody, hs_z, hs_o, hptr, hmem_head]
  have hfit_xy : Fits w (max xMask yMask + 1) := by
    dsimp only [n₁, n₂] at hwb hpow
    fits
  refine WP.of_spec (evalMonoLoop_spec (w := w) hsplit hxlt hylt (by fits) hfit_xy
      curPoly.monomials restWords (p₀ + 1) 0 _
      (by wram_simp [hs_z]) (by wram_simp [hs_o]) (by wram_simp [hs_n1])
      (by wram_simp [hs_x]) (by wram_simp [hs_y]) (by wram_simp)
      (by
        wram_simp
        rfl)
      (by wram_simp)
      (by simpa only [Data.set_mem] using hcons.right) (by fits)
      (by
        wram_simp
        fits))
    fun s1 ⟨hs1m, hs1ptr, hs1poly, hs1regs⟩ => ?_
  have hs1_vb : s1.regs LptwyReg.valsBase = lptwyValsBase sys :=
    (hs1regs LptwyReg.valsBase (by decide) (by decide)).trans (by wram_simp [hs_vb])
  have hs1_i : s1.regs LptwyReg.iReg = idx :=
    (hs1regs LptwyReg.iReg (by decide) (by decide)).trans (by wram_simp [hiReg])
  have hs1_one : s1.regs LptwyReg.one = 1 :=
    (hs1regs LptwyReg.one (by decide) (by decide)).trans (by wram_simp [hs_o])
  have hs1_f : s1.regs LptwyReg.fAcc = allZ.val :=
    (hs1regs LptwyReg.fAcc (by decide) (by decide)).trans (by wram_simp [hfAcc])
  have hs1_poly' : s1.regs LptwyReg.polyVal = (curPoly.eval zBit).val := by
    simpa only [zero_add, F2Poly.eval, F2Poly.evalMono, zBit, lptwySplitBit] using hs1poly
  have hfit_flip : Fits w ((curPoly.eval zBit).val ^^^ 1) :=
    fits_zmod2_xor (curPoly.eval zBit) 1 (by fits [hwb])
  have hallZ_le := zmod2_val_le_one allZ
  wram_exec (disch := first | assumption | fits | omega) [hs1_vb, hs1_i, hs1_one, hs1_f, hs1_poly']
  refine ⟨?_, ?_, ?_, by wram_simp, ?_, fun i hi => ?_⟩
  · dsimp only [F2Poly.totalLiterals] at hlen_p2
    omega
  · simp only [Data.set_mem, Data.write_mem, hs1m]
  · wram_simp [hs1ptr]
    omega
  · wram_simp
    exact (zmod2_val_mul_one_add allZ (curPoly.eval zBit)).symm
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only
      [Data.write_regs, set_regs_of_lt]
    refine (hs1regs i (by omega) (fun heq => absurd (heq ▸ hi) (by decide))).trans ?_
    simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]

private theorem evalSysLoop_spec {xMask yMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∀ (rem idx p₀ : ℕ) (allZ : ZMod 2) (s : Data 38),
      idx + rem = m → s.regs LptwyReg.ptr = p₀ → s.regs LptwyReg.iReg = idx →
      s.regs LptwyReg.fAcc = allZ.val →
      (∀ i : Fin 38, i.val < 27 → s.regs i = x.regs i) →
      (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → s.mem a = x.mem a) →
      (∀ j : Fin m, j.val < idx →
        s.mem (lptwyValsBase sys + j.val) = ((sys.polys j).eval (lptwySplitBit hxlt hylt)).val) →
      HoldsList p₀ (encodePolysSuffix sys idx) s.mem →
      p₀ + (encodePolysSuffix sys idx).length = lptwyValsBase sys →
      ∃ y, ExecWithin w (.loop (.lt LptwyReg.iReg LptwyReg.mReg) evalPolyBody) s y
          (15 * (encodePolysSuffix sys idx).length + 2) ∧
        (∀ j : Fin m, y.mem (lptwyValsBase sys + j.val) =
          ((sys.polys j).eval (lptwySplitBit hxlt hylt)).val) ∧
        y.regs LptwyReg.fAcc =
          (allZ * ∏ j ∈ Finset.univ.filter (fun j : Fin m => idx ≤ j.val),
            (1 + (sys.polys j).eval (lptwySplitBit hxlt hylt))).val ∧
        (∀ a, ¬(lptwyValsBase sys ≤ a ∧ a < lptwyValsBase sys + m) → y.mem a = x.mem a) ∧
        ∀ i : Fin 38, i.val < 27 → y.regs i = x.regs i := by
  intro rem
  induction rem with
  | zero =>
    intro idx p₀ allZ s hidx _ hiReg hfAcc hsregs hsmout hsmvals _ _
    have him : idx = m := by omega
    have hcond : ¬(Cond.lt LptwyReg.iReg LptwyReg.mReg).Holds s := by
      rw [Cond.holds_lt, hiReg, him, (hsregs LptwyReg.mReg (by decide)).trans hframe.m_eq]
      exact lt_irrefl _
    have hempty : (Finset.univ.filter fun j : Fin m => idx ≤ j.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ => by
        have := j.isLt
        omega
    exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega),
      fun j => hsmvals j (by
        have := j.isLt
        omega),
      by rw [hempty, Finset.prod_empty, mul_one, hfAcc], hsmout, hsregs⟩
  | succ rem ih =>
    intro idx p₀ allZ s hidx hptr hiReg hfAcc hsregs hsmout hsmvals hmem_drop hpend
    have hidx_lt : idx < m := by omega
    have hcond : (Cond.lt LptwyReg.iReg LptwyReg.mReg).Holds s := by
      rw [Cond.holds_lt, hiReg, (hsregs LptwyReg.mReg (by decide)).trans hframe.m_eq]
      exact hidx_lt
    have hsuf : encodePolysSuffix sys idx =
        encodePoly (sys.polys ⟨idx, hidx_lt⟩) ++ encodePolysSuffix sys (idx + 1) := by
      have hlen : idx < (List.finRange m).length := by
        simp only [List.length_finRange]
        exact hidx_lt
      unfold encodePolysSuffix
      rw [List.drop_eq_getElem_cons hlen, List.flatMap_cons]
      simp only [List.getElem_finRange, Fin.cast_mk]
    have hlen_split : (encodePolysSuffix sys idx).length =
        (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length +
          (encodePolysSuffix sys (idx + 1)).length := by
      rw [hsuf, List.length_append]
    obtain ⟨s2, hs2_exec, hs2m, hs2ptr, hs2i, hs2f, hs2regs⟩ :=
      evalPolyBody_spec (d := d) (reps := reps) sys (sys.polys ⟨idx, hidx_lt⟩)
        (encodePolysSuffix sys (idx + 1)) allZ s
        ((hsregs LptwyReg.zero (by decide)).trans hframe.zero_eq)
        ((hsregs LptwyReg.one (by decide)).trans hframe.one_eq)
        ((hsregs LptwyReg.n1Reg (by decide)).trans hframe.n1_eq)
        ((hsregs LptwyReg.xReg (by decide)).trans hx)
        ((hsregs LptwyReg.yReg (by decide)).trans hy)
        ((hsregs LptwyReg.valsBase (by decide)).trans hframe.valsBase_eq)
        hptr hiReg hfAcc hidx_lt hxlt hylt (hsuf ▸ hmem_drop) (by omega) hw
    -- Advance through one polynomial, storing `P_idx(z)` and updating the product indicator.
    obtain ⟨y, hy_exec, hyvals, hyf, hyout, hyregs⟩ := ih (idx + 1)
      (p₀ + (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length)
      (allZ * (1 + (sys.polys ⟨idx, hidx_lt⟩).eval (lptwySplitBit hxlt hylt))) s2 (by omega)
      hs2ptr hs2i hs2f (fun i hi => (hs2regs i hi).trans (hsregs i hi))
      (fun a ha => by
        rw [hs2m, Function.update_of_ne (by omega)]
        exact hsmout a ha)
      (fun j hj => by
        rw [hs2m]
        by_cases hji : j.val = idx
        · have hjeq : j = ⟨idx, hidx_lt⟩ := Fin.ext hji
          subst hjeq
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne (by omega) _ _).trans (hsmvals j (by omega)))
      (fun j => by
        rw [hlen_split] at hpend
        have hjlt : j.val < (encodePolysSuffix sys (idx + 1)).length := j.isLt
        change s2.mem (p₀ + (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length + j.val) = _
        rw [hs2m, Function.update_of_ne (by omega)]
        exact (holdsList_append_iff.mp (hsuf ▸ hmem_drop)).right j)
      (by omega)
    refine ⟨y, (ExecWithin.loop_iter hcond hs2_exec hy_exec).mono ?_, hyvals, ?_, hyout, hyregs⟩
    · have hpos : 1 ≤ (encodePoly (sys.polys ⟨idx, hidx_lt⟩)).length := by
        simp only [encodePoly, List.length_cons]
        omega
      omega
    · rw [hyf, mul_assoc]
      congr 2
      rw [fin_filter_ge_eq_insert hidx_lt, Finset.prod_insert (notMem_fin_filter_ge_succ hidx_lt)]

/-- Specification of `evalSysCode`: evaluates all `m` polynomials in `sys` at
`lptwySplitBit hxlt hylt` within `15 * sys.syntaxSize + 5` instructions. -/
theorem evalSysCode_spec {xMask yMask : ℕ}
    (sys : F2PolySystem n m) (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hx : x.regs LptwyReg.xReg = xMask) (hy : x.regs LptwyReg.yReg = yMask)
    (hxlt : xMask < 2 ^ (n - lptwyBlock n d)) (hylt : yMask < 2 ^ lptwyBlock n d)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w evalSysCode x y (15 * sys.syntaxSize + 5) ∧
      EvalSysPost sys (lptwySplitBit hxlt hylt) x y := by
  have hsuf0 : encodePolysSuffix sys 0 = encodePolys sys := by
    simp only [encodePolysSuffix, List.drop_zero, encodePolys]
  wram_exec (disch := first | assumption | fits | omega)
    [evalSysCode, hframe.sysBase_eq, hframe.zero_eq, hframe.one_eq]
  refine WP.of_spec (evalSysLoop_spec sys x hframe hx hy hxlt hylt hw m 0 5 1 _ (by omega)
      (by wram_simp) (by wram_simp)
      (by
        wram_simp
        rfl)
      (fun i hi => by
        simp (discharger := exact Nat.lt_of_lt_of_le hi (by decide)) only [set_regs_of_lt])
      (fun _ _ => rfl) (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (by
        rw [hsuf0]
        exact hframe.sys_mem)
      (by
        rw [hsuf0]
        exact congrArg (5 + ·) (length_encodePolys sys)))
    fun y ⟨hyvals, hyf, hyout, hyregs⟩ =>
      ⟨by rw [hsuf0, length_encodePolys], ⟨hyvals, ?_, hyout, hyregs⟩⟩
  rw [hyf, Finset.filter_eq_self.mpr fun j _ => Nat.zero_le j.val, one_mul]
  rfl

end EvalSysMain

end EvalSys

/-! ### Subroutine 3: `evalFRCode` (Isolating Product `F_R` from `rBase` and `valsBase`) -/

section EvalFR

/-- Inner column loop body accumulating `row i * vals i` modulo `2`. -/
@[expose] def evalFRColBody : Code .standard 38 :=
  open LptwyReg in ram[
  addr ← ptr + lCnt;
  vVal ← *addr;
  addr ← valsBase + lCnt;
  lLim ← *addr;
  vVal ← vVal &&& lLim;
  polyVal ← polyVal ^^^ vVal;
  lCnt ← lCnt + one ]

/-- Outer row loop body computing one factor `1 + ∑_i R j i * vals i` and ANDing it into `fAcc`. -/
@[expose] def evalFRRowBody : Code .standard 38 :=
  open LptwyReg in ram[
  polyVal ← zero;
  lCnt ← zero;
  ⟪.loop (.lt lCnt mReg) evalFRColBody⟫;
  polyVal ← polyVal ^^^ one;
  fAcc ← fAcc &&& polyVal;
  ptr ← ptr + mReg;
  iReg ← iReg + one ]

/-- Evaluates the `r`-fold isolating product `F_R` into `LptwyReg.fAcc`. -/
@[expose] def evalFRCode : Code .standard 38 :=
  open LptwyReg in ram[
  fAcc ← one;
  ptr ← rBase;
  iReg ← zero;
  ⟪.loop (.lt iReg rReg) evalFRRowBody⟫ ]

private theorem evalFRColBody_preserves (i : Fin 38) (hi : i.val < 32) :
    evalFRColBody.Preserves i := by
  revert i hi
  decide +kernel

private theorem evalFRRowBody_preserves (i : Fin 38) (hi : i.val < 27) :
    evalFRRowBody.Preserves i := by
  revert i hi
  decide +kernel

private theorem evalFRColLoop_spec {w m p₀ vBase : ℕ}
    (row : Fin m → ZMod 2) (vals : Fin m → ZMod 2) (x : Data 38)
    (ho : x.regs LptwyReg.one = 1) (hm : x.regs LptwyReg.mReg = m)
    (hvb : x.regs LptwyReg.valsBase = vBase) (hptr : x.regs LptwyReg.ptr = p₀)
    (hpoly : x.regs LptwyReg.polyVal = 0) (hlCnt : x.regs LptwyReg.lCnt = 0)
    (hrow : ∀ i : Fin m, x.mem (p₀ + i.val) = (row i).val)
    (hvals : ∀ i : Fin m, x.mem (vBase + i.val) = (vals i).val)
    (hfit_p : Fits w (p₀ + m)) (hfit_v : Fits w (vBase + m)) (hfit_2 : Fits w 2) :
    ∃ y, ExecWithin w (.loop (.lt LptwyReg.lCnt LptwyReg.mReg) evalFRColBody) x y (9 * m + 2) ∧
      y.mem = x.mem ∧
      y.regs LptwyReg.polyVal = (∑ i : Fin m, row i * vals i).val ∧
      ∀ i : Fin 38, i.val < 32 → y.regs i = x.regs i := by
  let partDot (k : ℕ) : ZMod 2 :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), row i * vals i
  -- Accumulate the mod-2 inner product `∑_i row i * vals i` into `polyVal`.
  wram_loop_count
    (fun k s => s.mem = x.mem ∧ s.regs LptwyReg.polyVal = (partDot k).val)
    limit m cost 7 [hm, hlCnt]
  · rw [hpoly]
    simp only [partDot, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, ZMod.val_zero]
  · intro k hklt vr mem hk_eq ⟨hsm, hspoly⟩
    have hrk : mem (p₀ + k) = (row ⟨k, hklt⟩).val := hsm ▸ hrow ⟨k, hklt⟩
    have hvk : mem (vBase + k) = (vals ⟨k, hklt⟩).val := hsm ▸ hvals ⟨k, hklt⟩
    have hrow_le := zmod2_val_le_one (row ⟨k, hklt⟩)
    have hpart_le := zmod2_val_le_one (partDot k)
    wram_exec (disch := first | assumption | fits | omega)
      [evalFRColBody, ho, hvb, hptr, hk_eq, hspoly, hrk, hvk]
    refine ⟨by wram_simp, by wram_simp [hsm], ?_⟩
    wram_simp
    rw [← zmod2_val_mul_eq_and, ← zmod2_val_add_eq_xor]
    dsimp only [partDot]
    rw [Finset.filter_fin_lt_succ hklt, Finset.sum_insert (notMem_fin_filter_lt hklt), add_comm]
  · intro vr mem _ ⟨hym, hypoly⟩
    refine ⟨by omega, hym, by simpa only [partDot, fin_filter_lt_full] using hypoly, fun i hi => ?_⟩
    wram_simp [Data.havoc_regs_of_preserves (evalFRColBody_preserves i hi)]

private theorem evalFRRowBody_spec {w m p₀ vBase k : ℕ}
    (row : Fin m → ZMod 2) (vals : Fin m → ZMod 2) (acc : ZMod 2) (s : Data 38)
    (hsz : s.regs LptwyReg.zero = 0) (hso : s.regs LptwyReg.one = 1)
    (hsmr : s.regs LptwyReg.mReg = m) (hsvb : s.regs LptwyReg.valsBase = vBase)
    (hsptr : s.regs LptwyReg.ptr = p₀) (hsf : s.regs LptwyReg.fAcc = acc.val)
    (hsi : s.regs LptwyReg.iReg = k)
    (hrow : ∀ i : Fin m, s.mem (p₀ + i.val) = (row i).val)
    (hvals : ∀ i : Fin m, s.mem (vBase + i.val) = (vals i).val)
    (hfit_p : Fits w (p₀ + m)) (hfit_v : Fits w (vBase + m))
    (hfit_2 : Fits w 2) (hfit_k1 : Fits w (k + 1)) :
    ∃ s2, ExecWithin w evalFRRowBody s s2 (9 * m + 8) ∧
      s2.mem = s.mem ∧
      s2.regs LptwyReg.ptr = p₀ + m ∧
      s2.regs LptwyReg.iReg = k + 1 ∧
      s2.regs LptwyReg.fAcc = (acc * (1 + ∑ i : Fin m, row i * vals i)).val ∧
      ∀ i : Fin 38, i.val < 27 → s2.regs i = s.regs i := by
  wram_exec (disch := first | assumption | fits | omega) [evalFRRowBody, hsz]
  refine WP.of_spec (evalFRColLoop_spec row vals _ (by wram_simp [hso]) (by wram_simp [hsmr])
      (by wram_simp [hsvb]) (by wram_simp [hsptr]) (by wram_simp) (by wram_simp)
      (fun i => hrow i) (fun i => hvals i) hfit_p hfit_v hfit_2)
    fun s1 ⟨hs1m, hs1poly, hs1regs⟩ => ?_
  have hs1_o : s1.regs LptwyReg.one = 1 :=
    (hs1regs LptwyReg.one (by decide)).trans (by wram_simp [hso])
  have hs1_f : s1.regs LptwyReg.fAcc = acc.val :=
    (hs1regs LptwyReg.fAcc (by decide)).trans (by wram_simp [hsf])
  have hs1_ptr : s1.regs LptwyReg.ptr = p₀ :=
    (hs1regs LptwyReg.ptr (by decide)).trans (by wram_simp [hsptr])
  have hs1_m : s1.regs LptwyReg.mReg = m :=
    (hs1regs LptwyReg.mReg (by decide)).trans (by wram_simp [hsmr])
  have hs1_i : s1.regs LptwyReg.iReg = k :=
    (hs1regs LptwyReg.iReg (by decide)).trans (by wram_simp [hsi])
  -- Flip the row inner product (`1 + ∑ R_j_i * P_i(z)`) and multiply into `fAcc`.
  have hfit_flip : Fits w ((∑ i : Fin m, row i * vals i).val ^^^ 1) :=
    fits_zmod2_xor (∑ i : Fin m, row i * vals i) 1 (by fits)
  have hacc_le := zmod2_val_le_one acc
  wram_exec (disch := first | assumption | fits | omega)
    [hs1poly, hs1_o, hs1_f, hs1_ptr, hs1_m, hs1_i]
  refine ⟨hs1m, by wram_simp, by wram_simp, ?_, fun i hi => ?_⟩
  · wram_simp
    exact (zmod2_val_mul_one_add acc (∑ i : Fin m, row i * vals i)).symm
  · simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]
    refine (hs1regs i (by omega)).trans ?_
    simp (discharger := exact Nat.lt_of_lt_of_le hi <| by decide) only [set_regs_of_lt]

/-- Specification of `evalFRCode`: evaluates `F_R` from `rBase` and `valsBase` into `fAcc` within
`9 * (r * m) + 10 * r + 5` instructions. -/
theorem evalFRCode_spec {w n m d reps : ℕ} (sys : F2PolySystem n m)
    (R : Matrix (Fin (lptwyBlock n d + 3)) (Fin m) (ZMod 2)) (vals : Fin m → ZMod 2)
    (x : Data 38) (hframe : LptwyFrame d reps sys x)
    (hR : ∀ (j : Fin (lptwyBlock n d + 3)) (i : Fin m),
      x.mem (lptwyRBase sys + j.val * m + i.val) = (R j i).val)
    (hvals : ∀ i : Fin m, x.mem (lptwyValsBase sys + i.val) = (vals i).val)
    (hw : Fits w (lptwyWordBound d reps sys)) :
    ∃ y, ExecWithin w evalFRCode x y
        (9 * ((lptwyBlock n d + 3) * m) + 10 * (lptwyBlock n d + 3) + 5) ∧
      EvalFRPost d R vals x y := by
  let r := lptwyBlock n d + 3
  obtain ⟨hvb, hrb, hgb, htb, h2n2, h2n1⟩ := lptwy_bases_le d sys
  have hwend := votes_end_le_wordBound d reps sys
  have hblk_le := lptwyBlock_le n d
  let partProd (k : ℕ) : ZMod 2 :=
    ∏ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), (1 + ∑ i : Fin m, R j i * vals i)
  wram_exec (disch := first | assumption | fits | omega)
    [evalFRCode, hframe.one_eq, hframe.rBase_eq, hframe.zero_eq]
  -- Multiply `(1 + ⟨R_k, vals⟩)` across all `r = lptwyBlock n d + 3` rows of `R`.
  wram_loop_count
    (fun k s => s.mem = x.mem ∧ s.regs LptwyReg.ptr = lptwyRBase sys + k * m ∧
      s.regs LptwyReg.fAcc = (partProd k).val)
    limit r cost (9 * m + 8) [hframe.r_eq]
  · simp only [partProd, Nat.not_lt_zero, Finset.filter_false, Finset.prod_empty]
    exact ⟨by omega, rfl⟩
  · intro k hklt vr mem hk_eq ⟨hsm, hsptr, hsf⟩
    have hkm : k * m + m ≤ r * m := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right m (by omega)
    have hfit_p : Fits w (lptwyRBase sys + k * m + m) := by
      dsimp only [r] at hkm
      fits
    have hfit_2 : Fits w 2 := by
      dsimp only [lptwyWordBound] at hw
      fits
    have hfit_k1 : Fits w (k + 1) := by
      dsimp only [r] at hklt
      dsimp only [lptwyWordBound] at hw
      fits
    wram_call (evalFRRowBody_spec (w := w) (p₀ := lptwyRBase sys + k * m)
        (vBase := lptwyValsBase sys) (k := k) (R ⟨k, hklt⟩) vals (partProd k) _
        (by wram_simp [hframe.zero_eq]) (by wram_simp [hframe.one_eq])
        (by wram_simp [hframe.m_eq]) (by wram_simp [hframe.valsBase_eq])
        (by wram_simp [hsptr]) (by wram_simp [hsf]) (by wram_simp [hk_eq])
        (fun i => by
          wram_simp [hsm]
          simpa only [Nat.add_assoc] using hR ⟨k, hklt⟩ i)
        (fun i => by wram_simp [hsm, hvals i])
        hfit_p (by fits) hfit_2 hfit_k1)
      with s2 ⟨hs2m, hs2ptr, hs2i, hs2f, _⟩
    refine ⟨le_rfl, hs2i, by wram_simp [hs2m, hsm], ?_, ?_⟩
    · rw [hs2ptr]
      ring
    · rw [hs2f]
      dsimp only [partProd]
      rw [Finset.filter_fin_lt_succ hklt, Finset.prod_insert (notMem_fin_filter_lt hklt), mul_comm]
  · intro vr mem _ ⟨hym, _, hyf⟩
    refine ⟨?_, ⟨by wram_simp [hym], ?_, fun i hi => ?_⟩⟩
    · dsimp only [r]
      linarith
    · wram_simp [hyf, partProd, fin_filter_lt_full]
      rfl
    · have ⟨hne_f, hne_p, hne_i⟩ :
          i ≠ LptwyReg.fAcc ∧ i ≠ LptwyReg.ptr ∧ i ≠ LptwyReg.iReg := by
        revert i hi
        decide +kernel
      wram_simp [Data.havoc_regs_of_preserves (evalFRRowBody_preserves i hi),
        hne_f, hne_p, hne_i]

end EvalFR

end Cslib.Algorithms.SAT.LptwyInternal
