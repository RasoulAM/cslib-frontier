/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Model
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Program
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.PackExec
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.ButterflyExec
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Phase 8 unpack, caller-safe execution, and `ExecutesList` driver for `RectSignedButterfly`

Completes the `Cslib.WordRAM` rectangular signed-integer matrix multiplication butterfly by
proving Phase 8 (radix-10 Hamming-shell unpack), composing Phases 0–8 into the caller-safe
subroutine theorem `exec_rectSignedButterfly`, and wrapping `code` in the standalone flat
list-output program `rectMMProgram` (`executesList_rectMMProgram`), which computes the minimal
tensor level `rectLevelFor n` at runtime from the input dimensions `(n, d)`.

Both the caller-safe subroutine and the standalone `ExecutesList` driver are instantiated at
`level = rectLevelFor n` (`exec_rectSignedButterfly_of_nthRoot` and
`executesList_rectMMProgram_of_nthRoot`), giving an explicit
`O(n ^ 2 * (log₂ n + 1) ^ 2)` instruction bound for `2 ≤ n` and `d ≤ Nat.nthRoot 9 n + 1`.

## Main definitions

* `encodeRectMMInput`, `encodeRectMMOutput`: flat signed row-major input/output encodings
  (`[n, d, X₀₀, …, X_{n-1,d-1}, Y₀₀, …, Y_{d-1,n-1}]` and `[C₀₀, …, C_{n-1,n-1}]`).
* `rectMMProgram`: standalone deterministic (`Program.IsRandFree`), width-oblivious
  (`¬Program.ReadsWidth`) flat `Basis.standard` Word-RAM list-output program computing
  `rectLevelFor n` internally and multiplying `X * Y`.
* `driverFrame`: canonical `RectCallFrame` allocated by `rectMMProgram` at `level = rectLevelFor n`.

## Main results

* `exec_rectSignedButterfly`: caller-safe execution of `code` in `rectButterflyTime f.n f.level`
  instructions.
* `exec_rectSignedButterfly_of_nthRoot`: `O(n ^ 2 * (log₂ n + 1) ^ 2)` caller-safe specialization
  for `2 ≤ n`, `d ≤ Nat.nthRoot 9 n + 1`, and `f.level = rectLevelFor n`.
* `isRandFree_rectMMProgram`, `not_readsWidth_rectMMProgram`: determinism and width-obliviousness.
* `executesList_rectMMProgram`: end-to-end `ExecutesList` certificate for `rectMMProgram`.
* `executesList_rectMMProgram_of_nthRoot`: `O(n ^ 2 * (log₂ n + 1) ^ 2)` end-to-end `ExecutesList`
  certificate for `2 ≤ n` and `d ≤ Nat.nthRoot 9 n + 1`.

## References

* Original `Cslib.WordRAM` realization of the Schönhage rectangular matrix multiplication
  butterfly ([A. Schönhage, *Partial and total matrix multiplication*][Schonhage1981];
  [AlmanWilliams2026, Section 2]).
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Finset Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Tensor Cslib.Algorithms.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population prefixCount prefixCount_full exists_of_lt_prefixCount)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStages lsbStages_natAbs_le)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect (phiCoeff psiCoeff chiCoeff)
open Internal

/-! ### Phase 8: Base-10 Hamming-shell unpack -/

private theorem exec_unpackWriteCode {f : RectCallFrame} {w idx : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w) (hd : f.d ≤ 4 ^ f.level)
    (hs : HoldsSession f x) (hidx : idx < 10 ^ (10 * f.level)) (hxI : x.regs rI = idx)
    (hxWt : x.regs rWt = (SplitAcc.decode split10 (10 * f.level) idx).wt)
    (hxMask : x.regs rMask = (SplitAcc.decode split10 (10 * f.level) idx).mask)
    (hxI0 : x.regs rI0 = (SplitAcc.decode split10 (10 * f.level) idx).a)
    (hxJ0 : x.regs rQ = (SplitAcc.decode split10 (10 * f.level) idx).b)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : x.mem (f.scratchPtr + idx) =
      Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level)
        (fun t =>
          lsbStages 7 10 phiCoeff (10 * f.level)
            (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X)) t *
          lsbStages 7 10 psiCoeff (10 * f.level)
            (BandDigits.bandValue (10 * f.level) f.level f.n 0 true (matOfFin fun j q => Y q j)) t)
        idx)) :
    ∃ y, ExecWithin w unpackWriteCode x y 26 ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      (∀ (i j : Fin f.n),
        (SplitAcc.decode split10 (10 * f.level) idx).wt = f.level →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask <
          Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level) →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask /
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (SplitAcc.decode split10 (10 * f.level) idx).a = i.val →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) idx).mask %
          Nat.sqrt ((10 * f.level).choose f.level) * 3 ^ (9 * f.level) +
          (SplitAcc.decode split10 (10 * f.level) idx).b = j.val →
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ i j : Fin f.n,
        x.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j) →
        y.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j)) := by
  set L := 10 * f.level
  set s := Nat.sqrt ((10 * f.level).choose f.level)
  set p := 3 ^ (9 * f.level)
  set dec := SplitAcc.decode split10 L idx
  have hdecP := decode_split10_props L idx
  simp only at hdecP
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hout_le : f.outPtr + f.n * f.n ≤ widthEnv f := (le_widthEnv_basic f).2.1
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hfmta := fits_maskTbl_addr hw hdecP.2.1
  unfold unpackWriteCode
  by_cases hwt : dec.wt = f.level
  · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + dec.mask) =
        prefixCount (10 * f.level) f.level dec.mask :=
      maskTbl_read_eq hdecP.1.symm hwt hdecP.2.1 hmt
    by_cases hmr : prefixCount (10 * f.level) f.level dec.mask < s * s
    · obtain ⟨hs_ne0, hfdiv, hfmod, hfup, hfvp, hfi, _⟩ :=
        packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.2.1 hmr
      have hfj := (packLookup_prefix_fits hw hwt hdecP.2.2.2.1 hdecP.2.2.2.2.2.2 hmr).2.2.2.2.2.2
      set iV := prefixCount (10 * f.level) f.level dec.mask / s * p + dec.a
      set jV := prefixCount (10 * f.level) f.level dec.mask % s * p + dec.b
      by_cases hiV : iV < f.n
      · by_cases hjV : jV < f.n
        · obtain ⟨hlt_nn, hfin, hfinj, hfout⟩ := fits_mat_entry hw hout_le hiV hjV
          have hval_eq : x.mem (f.scratchPtr + idx) =
              Signed.encode (∑ q : Fin f.d, X ⟨iV, hiV⟩ q * Y q ⟨jV, hjV⟩) :=
            hbuf0.trans (congrArg Signed.encode
              (pureButterfly_eq_matmul X Y hd idx hwt hmr hiV hjV))
          wram_exec * [hxWt, hs.args.rLevel_eq, hwt, hs.rMaskTbl_eq, hxMask, hmt_eq, hs.rS2_eq,
            hmr, hs.rS_eq, hs_ne0, hs.rPow3_eq, hxI0, hxJ0, hs.args.rN_eq, hiV, hjV, hs.rBuf0_eq,
            hxI, hval_eq, hs.args.rOutPtr_eq]
          refine ⟨fun a ha => ?_, fun i j _ _ hiEq hjEq => ?_, fun i j hprev => ?_⟩
          · rw [Data.write_mem, Function.update_of_ne fun (heq : a = _) => ha (heq ▸
              Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlt_nn _⟩)]
            rfl
          · obtain rfl : i = ⟨iV, hiV⟩ := Fin.ext hiEq.symm
            obtain rfl : j = ⟨jV, hjV⟩ := Fin.ext hjEq.symm
            wram_simp [Nat.add_assoc]
          · by_cases hij : i.val * f.n + j.val = iV * f.n + jV
            · obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp
                (show i.val * f.n + j.val = (⟨iV, hiV⟩ : Fin f.n).val * f.n +
                  (⟨jV, hjV⟩ : Fin f.n).val from hij)
              wram_simp [Nat.add_assoc]
            · wram_simp [show f.outPtr + i.val * f.n + j.val ≠ f.outPtr + (iV * f.n + jV) by omega,
                hprev]
        · wram_exec * [hxWt, hs.args.rLevel_eq, hwt, hs.rMaskTbl_eq, hxMask, hmt_eq, hs.rS2_eq,
            hmr, hs.rS_eq, hs_ne0, hs.rPow3_eq, hxI0, hxJ0, hs.args.rN_eq, hiV, hjV]
          exact ⟨Modifies.refl _ _, fun _ j _ _ _ hjEq => absurd (hjEq ▸ j.isLt) hjV,
            fun _ _ hp => hp⟩
      · wram_exec * [hxWt, hs.args.rLevel_eq, hwt, hs.rMaskTbl_eq, hxMask, hmt_eq, hs.rS2_eq,
          hmr, hs.rS_eq, hs_ne0, hs.rPow3_eq, hxI0, hxJ0, hs.args.rN_eq, hiV]
        exact ⟨Modifies.refl _ _, fun i _ _ _ hiEq _ => absurd (hiEq ▸ i.isLt) hiV,
          fun _ _ hp => hp⟩
    · wram_exec * [hxWt, hs.args.rLevel_eq, hwt, hs.rMaskTbl_eq, hxMask, hmt_eq, hs.rS2_eq, hmr]
      exact ⟨Modifies.refl _ _, fun _ _ _ hmrIn _ _ => absurd hmrIn hmr, fun _ _ hp => hp⟩
  · wram_exec * [hxWt, hs.args.rLevel_eq, hwt]
    exact ⟨Modifies.refl _ _, fun _ _ hwtIn _ _ _ => absurd hwtIn hwt, fun _ _ hp => hp⟩

/-- Every valid coordinate pair `(i, j) : Fin n × Fin n` is hit by some radix-10 index
`idx0 < 10 ^ (10 * k)` with `wt = k`, `prefixCount < s * s`, and matching `(row, col)`. -/
private theorem exists_unpack_idx {n k : ℕ} (hn : n ≤ rectMMBlockSize k) (i j : Fin n) :
    let L := 10 * k
    let s := Nat.sqrt ((10 * k).choose k)
    let p := 3 ^ (9 * k)
    ∃ idx0 < 10 ^ L,
      (SplitAcc.decode split10 L idx0).wt = k ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask < s * s ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask / s * p +
        (SplitAcc.decode split10 L idx0).a = i.val ∧
      prefixCount L k (SplitAcc.decode split10 L idx0).mask % s * p +
        (SplitAcc.decode split10 L idx0).b = j.val := by
  intro L s p
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have hu_lt : i.val / p < s := Nat.div_lt_of_lt_mul (Nat.mul_comm s p ▸ lt_of_lt_of_le i.isLt hn)
  have hv_lt : j.val / p < s := Nat.div_lt_of_lt_mul (Nat.mul_comm s p ▸ lt_of_lt_of_le j.isLt hn)
  have hc_lt_s2 : i.val / p * s + j.val / p < s * s := by stride_omega [hu_lt, hv_lt]
  obtain ⟨m, hm_lt, hpop_m, hrank_m⟩ := exists_of_lt_prefixCount (L := L) (m := k)
    (by
      rw [prefixCount_full]
      exact lt_of_lt_of_le hc_lt_s2 (Nat.sqrt_le _))
  have hmod_lt (v : ℕ) : v % p < 3 ^ (L - population L m) := by
    simpa only [hpop_m, show L - k = 9 * k by omega] using Nat.mod_lt v hp_pos
  have hdec := decode_split10_pack L m (i.val % p) (j.val % p) hm_lt
    (hmod_lt i.val) (hmod_lt j.val)
  simp only at hdec
  refine ⟨QueryDigits.pack L m (i.val % p) (j.val % p), QueryDigits.pack_lt ..,
    hdec.1.trans hpop_m, by simpa only [hdec.2.1, hrank_m] using hc_lt_s2, ?_, ?_⟩
  · rw [hdec.2.1, hrank_m, Nat.mul_add_div_of_lt _ hv_lt, hdec.2.2.1, Nat.mul_comm,
      Nat.div_add_mod]
  · rw [hdec.2.1, hrank_m, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt, hdec.2.2.2,
      Nat.mul_comm, Nat.div_add_mod]

private theorem exec_phase8UnpackCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ)
    (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint (scratchBlock f).footprint)
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level))
    (hbuf0 : ∀ idx < 10 ^ (10 * f.level),
      x.mem (f.scratchPtr + idx) =
        Signed.encode (lsbStages 10 10 chiCoeff (10 * f.level)
          (fun t =>
            lsbStages 7 10 phiCoeff (10 * f.level)
              (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X)) t *
            lsbStages 7 10 psiCoeff (10 * f.level)
              (BandDigits.bandValue (10 * f.level) f.level f.n 0 true
                (matOfFin fun j q => Y q j)) t)
          idx)) :
    ∃ y, ExecWithin w phase8UnpackCode x y
        (80 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem y.mem ∧
      ∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j) := by
  let s := Nat.sqrt ((10 * f.level).choose f.level)
  let p := 3 ^ (9 * f.level)
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold phase8UnpackCode
  wram_exec *
  wram_loop_count (fun idx st => Modifies (Block.mk f.outPtr (f.n * f.n)).footprint x.mem st.mem ∧
      ∀ m < idx, ∀ i j : Fin f.n,
        (SplitAcc.decode split10 (10 * f.level) m).wt = f.level →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) m).mask < s * s →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) m).mask / s * p +
          (SplitAcc.decode split10 (10 * f.level) m).a = i.val →
        prefixCount (10 * f.level) f.level (SplitAcc.decode split10 (10 * f.level) m).mask % s * p +
          (SplitAcc.decode split10 (10 * f.level) m).b = j.val →
        st.mem (f.outPtr + i.val * f.n + j.val) = Signed.encode (∑ q : Fin f.d, X i q * Y q j))
    limit (10 ^ (10 * f.level)) cost (18 * (10 * f.level) + 46)
    [hs.rPow10_eq, Nat.zero_le, Modifies.refl]
  · intro idx hidxlt v m hI ⟨hmod, hdone⟩
    have hnotOut {a} (hs : a ∈ (scratchBlock f).footprint) :
        a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint := fun ho =>
      Finset.disjoint_left.mp hdisjOut ho hs
    wram_call (exec_decode10Code hw _ ..) framed [hidxlt, hI]
      with v1 m1 ⟨hm1, hWt, hMask, hI0, hQ⟩
    · wram_call (exec_unpackWriteCode X Y _ hw hd ..) framed [hidxlt, hWt, hMask, hI0, hQ]
        with v2 m2 ⟨hmod2, hhit2, hpres2⟩
      · wram_exec * [hI]
        refine ⟨by wram_simp, fun a ha => ?_, fun mm hmm i j hwtm hmrm him hjm => ?_⟩
        · simpa only [Data.set_mem, Data.havoc_mem, hmod2 a ha, hm1] using hmod a ha
        · rw [Data.set_mem, Data.set_mem, Data.havoc_mem]
          rcases eq_or_ne mm idx with rfl | hne
          · exact hhit2 i j hwtm hmrm him hjm
          · exact hpres2 i j (hm1.symm ▸ hdone mm (by omega) i j hwtm hmrm him hjm)
      · regs_frame
      · exact fun mm hmm => hm1.symm ▸ (hmod _ (hnotOut ((buf_subset_scratch f).2.2.2
          (Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hmm _⟩)))).trans
          (hmt mm hmm)
      · exact hm1.symm ▸ (hmod _ (hnotOut ((buf_subset_scratch f).1
          (Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidxlt _⟩)))).trans
          (hbuf0 idx hidxlt)
    · regs_frame
  · intro v m _ ⟨hmod, hdone⟩
    have h1 := (Nat.mul_le_mul_left (10 ^ (10 * f.level))
      (show 18 * (10 * f.level) + 46 + 2 ≤ 80 * (10 * f.level + 1) by omega)).trans_eq
      (by ring : _ = 80 * (10 * f.level + 1) * 10 ^ (10 * f.level))
    refine ⟨by omega, hmod, fun i j => ?_⟩
    obtain ⟨idx0, hlt, hwt0, hc0, hi0, hj0⟩ := exists_unpack_idx hn i j
    exact hdone idx0 hlt i j hwt0 hc0 hi0 hj0

/-! ### Main caller-safe execution theorem -/

private theorem widthEnv_butterfly_bounds (f : RectCallFrame) :
    3 ^ (10 * f.level) * f.maxAbsLeft ≤ widthEnv f ∧
    3 ^ (10 * f.level) * f.maxAbsRight ≤ widthEnv f ∧
    (3 ^ (10 * f.level) * f.maxAbsLeft) * (3 ^ (10 * f.level) * f.maxAbsRight) ≤ widthEnv f ∧
    10 ^ (10 * f.level) *
      (3 ^ (10 * f.level) * f.maxAbsLeft * (3 ^ (10 * f.level) * f.maxAbsRight)) ≤ widthEnv f := by
  set L := 10 * f.level
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have h3_le_7 : 3 ^ L ≤ 7 ^ L := Nat.pow_le_pow_left (by decide) L
  have hleafW : 7 ^ (2 * L) * 10 ^ L * (f.maxAbsLeft + 1) * (f.maxAbsRight + 1) ≤ widthEnv f :=
    (show 2 * L = 20 * f.level by ring) ▸ by wram_omega
  have h3sq : 3 ^ L * 3 ^ L ≤ 7 ^ (2 * L) :=
    (Nat.mul_le_mul h3_le_7 h3_le_7).trans_eq (by rw [← Nat.pow_add, Nat.two_mul])
  have h3L_le : 3 ^ L ≤ 7 ^ (2 * L) * 10 ^ L :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 3))).trans
      ((Nat.le_mul_of_pos_right _ h10_pos).trans (Nat.mul_le_mul_right _ h3sq))
  have hside (a : ℕ) (ha : a ≤ (f.maxAbsLeft + 1) * (f.maxAbsRight + 1)) :
      3 ^ L * a ≤ widthEnv f :=
    ((Nat.mul_le_mul h3L_le ha).trans_eq (by ring)).trans hleafW
  have hOutW : 10 ^ L * (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight)) ≤ widthEnv f :=
    ((by ring : _ = 3 ^ L * 3 ^ L * 10 ^ L * f.maxAbsLeft * f.maxAbsRight).le.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h3sq) (Nat.le_succ _))
        (Nat.le_succ _))).trans hleafW
  exact ⟨hside _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),
    hside _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),
    (Nat.le_mul_of_pos_left _ h10_pos).trans hOutW, hOutW⟩

private theorem rectButterfly_phase_time_le (_ k : ℕ) :
    let L := 10 * k
    (18 * L + 32) +
    ((26 * (L + 1) * 10 ^ L + 32) +
    ((60 * (L + 1) * 10 ^ L + 20) +
    ((60 * (L + 1) * 10 ^ L + 20) +
    ((40 * (L + 1) * 10 ^ L + 20) +
    ((40 * (L + 1) * 10 ^ L + 20) +
    ((30 * 10 ^ L + 12) +
    ((26 * (L + 1) * 10 ^ L + 20) +
    (80 * (L + 1) * 10 ^ L + 20)))))))) ≤ 400 * (L + 1) * 10 ^ L + 200 := by
  intro L
  have := (show 18 * L ≤ 18 * (L + 1) by omega).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := L) (by decide : 0 < 10))).trans_eq
      (Nat.mul_assoc ..))
  have := (Nat.mul_le_mul_right (10 ^ L) (by omega : 30 ≤ 30 * (L + 1))).trans_eq (Nat.mul_assoc ..)
  simp only [Nat.mul_assoc _ (L + 1) (10 ^ L)]
  omega

private theorem exec_rectSignedButterfly_tight {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (400 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 200) ∧
      HoldsRectArgs f y ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  set L := 10 * f.level
  let B := 10 ^ (10 * f.level)
  have h7le10 : 7 ^ (10 * f.level) ≤ B := pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  have hnot0 {a} (h : f.scratchPtr + B ≤ a) : a ∉ (buf0Block f).footprint :=
    Block.notMem_footprint (Or.inr h)
  have hnot1 {a} (h : a < f.scratchPtr + B ∨ f.scratchPtr + B + B ≤ a) :
      a ∉ (buf1Block f).footprint := Block.notMem_footprint h
  have hnot2 {a} (h : a < f.scratchPtr + 2 * B ∨ f.scratchPtr + 2 * B + B ≤ a) :
      a ∉ (buf2Block f).footprint := Block.notMem_footprint h
  have hsub := buf_subset_scratch f
  obtain ⟨hBaW, hBbW, hProdW, hOutW⟩ := widthEnv_butterfly_bounds f
  obtain ⟨y0, hy0, hy0m, hy0p⟩ := exec_setupCode hw x hregs
  obtain ⟨y1, hy1, hy1s, hy1mod, hy1mt⟩ := exec_phase1MaskCode hw y0 hy0p
  have hy1_modS : Modifies (scratchBlock f).footprint x.mem y1.mem := hy0m ▸ hy1mod.mono hsub.2.2.2
  obtain ⟨y2, hy2, hy2s, hy2mod, hy2b0⟩ := exec_phase2PackLeftCode X y1 hw hd hdisjLeft
    (fun i q => (hy1_modS _ (Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint)).trans
      (hX i q).2) hy1s hy1mt
  have hy2_modS := hy1_modS.trans_self (hy2mod.mono hsub.1)
  obtain ⟨y3, hy3, hy3s, hy3mod, hy3b2⟩ := exec_phase3PackRightCode Y y2 hw hd hdisjRight
    (fun q j => (hy2_modS _ (Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint)).trans
      (hY q j).2) hy2s (fun m hm => (hy2mod _ (hnot0 (by omega))).trans (hy1mt m hm))
  have hPackL (i) (_ : i < 7 ^ L) :=
    bandValue_matOfFin_natAbs_le f.level f.maxAbsLeft false X (fun a b => (hX a b).1) i
  have hPackR (i) (_ : i < 7 ^ L) := bandValue_matOfFin_natAbs_le f.level f.maxAbsRight true
    (fun j q => Y q j) (fun a b => (hY b a).1) i
  obtain ⟨y4, hy4, hy4s, hy4mod, hy4b0⟩ := exec_phase4LeftButterflyCode hw _ f.maxAbsLeft hPackL
    hBaW y3 hy3s fun idx hidx => (hy3mod _ (hnot2 (by omega))).trans (hy2b0 idx hidx)
  obtain ⟨y5, hy5, hy5s, hy5mod, hy5b2⟩ := exec_phase5RightButterflyCode hw _ f.maxAbsRight hPackR
    hBbW y4 hy4s fun idx hidx =>
      (hy4mod _ (Finset.notMem_union.mpr ⟨hnot0 (by omega), hnot1 (by omega)⟩)).trans
        (hy3b2 idx hidx)
  set leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L f.level f.n 0 false (matOfFin X))
  set rightOut := lsbStages 7 10 psiCoeff L
    (BandDigits.bandValue L f.level f.n 0 true (matOfFin fun j q => Y q j))
  have hLeftB (idx) (hidx : idx < 10 ^ L) :=
    lsbStages_natAbs_le 7 10 phiCoeff 3 (fun t _ => phiCoeff_rowL1 t) L L _ f.maxAbsLeft hPackL
      le_rfl idx (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  have hRightB (idx) (hidx : idx < 10 ^ L) :=
    lsbStages_natAbs_le 7 10 psiCoeff 3 (fun t _ => psiCoeff_rowL1 t) L L _ f.maxAbsRight hPackR
      le_rfl idx (by simpa only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] using hidx)
  obtain ⟨y6, hy6, hy6s, hy6mod, hy6b0⟩ := exec_phase6PointwiseMulCode hw y5 hy5s leftOut rightOut
    (3 ^ L * f.maxAbsLeft) (3 ^ L * f.maxAbsRight) hLeftB hRightB hBaW hBbW hProdW
    (fun idx hidx =>
      (hy5mod _ (Finset.notMem_union.mpr ⟨hnot2 (by omega), hnot1 (by omega)⟩)).trans
        (hy4b0 idx hidx)) hy5b2
  obtain ⟨y7, hy7, hy7s, hy7mod, hy7b0⟩ := exec_phase7OutButterflyCode hw y6 hy6s
    (fun t => leftOut t * rightOut t) (3 ^ L * f.maxAbsLeft * (3 ^ L * f.maxAbsRight))
    (fun idx hidx => Int.natAbs_mul (leftOut idx) (rightOut idx) ▸
      Nat.mul_le_mul (hLeftB idx hidx) (hRightB idx hidx))
    hOutW hy6b0
  have hy17 (a : ℕ) (h0 : a ∉ (buf0Block f).footprint) (h1 : a ∉ (buf1Block f).footprint)
      (h2 : a ∉ (buf2Block f).footprint) : y7.mem a = y1.mem a := by
    rw [hy7mod a h0, hy6mod a h0, hy5mod a (Finset.notMem_union.mpr ⟨h2, h1⟩),
      hy4mod a (Finset.notMem_union.mpr ⟨h0, h1⟩), hy3mod a h2, hy2mod a h0]
  obtain ⟨y8, hy8, hy8mod, hy8out⟩ := exec_phase8UnpackCode X Y y7 hw hn hd hdisjOut hy7s
    (fun m hm => (hy17 _ (hnot0 (by omega)) (hnot1 (by omega)) (hnot2 (by omega))).trans
      (hy1mt m hm)) hy7b0
  have hcode : ExecWithin w code x y8 (400 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 200) :=
    code_eq ▸ (hy0.seq <| hy1.seq <| hy2.seq <| hy3.seq <| hy4.seq <|
      hy5.seq <| hy6.seq <| hy7.seq hy8).mono (rectButterfly_phase_time_le f.n f.level)
  exact ⟨y8, hcode,
    holdsRectArgs_of_eq hregs fun r hr1 hr2 =>
      ExecWithin.regs_eq hcode (preserves_code_args r hr1 hr2),
    hy8out, fun a ha => by
      have ⟨haO, haS⟩ := Finset.notMem_union.mp ha
      rw [hy8mod a haO, hy17 a (fun h => haS (hsub.1 h)) (fun h => haS (hsub.2.1 h))
          (fun h => haS (hsub.2.2.1 h)),
        hy1_modS a haS]⟩

/-- Relocated caller-safe execution of `code` computing exact signed matrix multiplication
in `rectButterflyTime f.n f.level` instructions, preserving caller argument registers
`9..15` (`HoldsRectArgs f y`) and all memory outside
`outPtr.footprint ∪ scratchPtr.footprint`. -/
theorem exec_rectSignedButterfly {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn : f.n ≤ rectMMBlockSize f.level) (hd : f.d ≤ 4 ^ f.level)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (rectButterflyTime f.n f.level) ∧
      HoldsRectArgs f y ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  obtain ⟨y, hy, hargs, hout, hframe⟩ :=
    exec_rectSignedButterfly_tight f X Y x hn hd hdisjOut hdisjLeft hdisjRight hX hY hw hregs
  exact ⟨y, hy.mono (by
    unfold rectButterflyTime
    have h1 := Nat.mul_le_mul_right (10 ^ (10 * f.level))
      (Nat.mul_le_mul_right (10 * f.level + 1) (show 400 ≤ 1840 by decide))
    omega), hargs, hout, hframe⟩

/-- Composed `O(n ^ 2 * (log₂ n + 1) ^ 2)` caller-safe Word-RAM execution theorem at
`f.level = rectLevelFor f.n`, covering all `2 ≤ f.n` and `f.d ≤ Nat.nthRoot 9 f.n + 1`. -/
theorem exec_rectSignedButterfly_of_nthRoot {w : ℕ} (f : RectCallFrame)
    (X : Fin f.n → Fin f.d → ℤ) (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48)
    (hn2 : 2 ≤ f.n) (hd : f.d ≤ Nat.nthRoot 9 f.n + 1) (hlevel : f.level = rectLevelFor f.n)
    (hdisjOut : Disjoint (Block.mk f.outPtr (f.n * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint
      (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint)
    (hX : ∀ i q, (X i q).natAbs ≤ f.maxAbsLeft ∧
      x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hY : ∀ q j, (Y q j).natAbs ≤ f.maxAbsRight ∧
      x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hw : rectButterflyWidth f ≤ w) (hregs : HoldsRectArgs f x) :
    ∃ y : Data 48,
      ExecWithin w code x y (4 * 10 ^ 16 * f.n ^ 2 * (Nat.log 2 f.n + 1) ^ 2) ∧
      HoldsRectArgs f y ∧
      (∀ i j : Fin f.n,
        y.mem (f.outPtr + i.val * f.n + j.val) =
          Signed.encode (∑ q : Fin f.d, X i q * Y q j)) ∧
      (∀ a, a ∉ (Block.mk f.outPtr (f.n * f.n)).footprint ∪
        (Block.mk f.scratchPtr (rectButterflySpace f.n f.level)).footprint →
        y.mem a = x.mem a) := by
  obtain ⟨y, hy, hargs, hout, hframe⟩ := exec_rectSignedButterfly f X Y x
    (hlevel ▸ le_rectMMBlockSize_rectLevelFor f.n)
    (hd.trans (hlevel ▸ nthRoot_nine_add_one_le_four_pow_rectLevelFor hn2))
    hdisjOut hdisjLeft hdisjRight hX hY hw hregs
  exact ⟨y, hy.mono (hlevel ▸ rectButterflyTime_le_n_sq_log_sq (by omega)), hargs, hout, hframe⟩

/-! ### Runtime computation of `rectLevelFor n` -/

private theorem choose_mul_le_ten_pow {a k L : ℕ} (ha : a + 1 ≤ 10 * L) :
    a.choose k * (a + 1) ≤ 10 ^ (10 * L) :=
  (Nat.mul_le_mul ((Nat.choose_le_two_pow a k).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (ha.trans (Nat.lt_pow_self (by decide : 1 < 5)).le)).trans_eq (Nat.mul_pow 2 5 _).symm

/-- One level step `(k, 10k, 9k, C(10k,k), 3^(9k), blk_k) ↦ (k+1, …, blk_{k+1})`, reusing
`NatSqrt.program.rename phase1SqrtMap` on disjoint registers `{rVal, rS, rJ, rWt, rT1, rT2}`. -/
private def computeLevelStepCode : Code Basis.standard 48 := ram[
  rMaskTbl ← #0;
  while rMaskTbl < rBuf1 do [
    rL ← rL + rBuf0; rPow2 ← rPow2 + rBuf0;
    rPow7 ← rPow7 * rL; rPow7 ← rPow7 / rPow2;
    rMaskTbl ← rMaskTbl + rBuf0 ];
  rL ← rL + rBuf0; rLevel ← rLevel + rBuf0;
  rPow7 ← rPow7 * rL; rPow7 ← rPow7 / rLevel;
  rPow10 ← rPow10 * rBuf2;
  rVal ← rPow7;
  ⟪NatSqrt.program.rename phase1SqrtMap⟫;
  rPow3 ← rS * rPow10 ]

/-- Compute `rLevel := rectLevelFor rN` at runtime while preserving `rN`, `rD`, and memory. -/
private def computeLevelCode : Code Basis.standard 48 := ram[
  rLevel ← #0; rL ← #0; rPow2 ← #0; rPow7 ← #1; rPow10 ← #1; rPow3 ← #1;
  rBuf0 ← #1; rBuf1 ← #9; rBuf2 ← #19683;
  while rPow3 < rN do [ ⟪computeLevelStepCode⟫ ] ]

/-- Register invariant maintained across iterations `k ≤ rectLevelFor n` of `computeLevelCode`. -/
private structure LevelInv (n d k : ℕ) (mem0 : ℕ → ℕ) (s : Data 48) : Prop where
  mem_eq : s.mem = mem0
  rN_eq : s.regs rN = n
  rD_eq : s.regs rD = d
  rLevel_eq : s.regs rLevel = k
  rL_eq : s.regs rL = 10 * k
  rPow2_eq : s.regs rPow2 = 9 * k
  rPow7_eq : s.regs rPow7 = (10 * k).choose k
  rPow10_eq : s.regs rPow10 = 3 ^ (9 * k)
  rPow3_eq : s.regs rPow3 = rectMMBlockSize k
  rBuf0_eq : s.regs rBuf0 = 1
  rBuf1_eq : s.regs rBuf1 = 9
  rBuf2_eq : s.regs rBuf2 = 19683

private theorem exec_computeLevelStepCode {f : RectCallFrame} {w k : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hk : k < f.level) (x : Data 48)
    (hinv : LevelInv f.n f.d k x.mem x) :
    ∃ y, ExecWithin w computeLevelStepCode x y (5 * 10 ^ (10 * f.level) + 80) ∧
      LevelInv f.n f.d (k + 1) x.mem y := by
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hL_le : 10 * f.level ≤ 10 ^ (10 * f.level) := ten_mul_le_ten_pow f.level
  have h10_pos : 1 ≤ 10 ^ (10 * f.level) := Nat.pow_pos (by decide)
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold computeLevelStepCode
  wram_exec *
  wram_loop_count (fun j s => s.mem = x.mem ∧ s.regs rL = 10 * k + j ∧
      s.regs rPow2 = 9 * k + j ∧ s.regs rPow7 = (10 * k + j).choose k)
    limit 9 cost 5 [hinv.rBuf1_eq, hinv.rL_eq, hinv.rPow2_eq, hinv.rPow7_eq]
  · intro j hj v m hJ ⟨hm, hA, hB, hC⟩
    have hprod := choose_mul_le_ten_pow (a := 10 * k + j) (k := k) (L := f.level) (by omega)
    have hdiv_eq : (10 * k + j).choose k * (10 * k + j + 1) / (9 * k + j + 1) =
        (10 * k + (j + 1)).choose k := by
      rw [Nat.choose_mul_succ_eq, show 10 * k + j + 1 - k = 9 * k + j + 1 by omega,
        Nat.mul_div_cancel _ (by omega), Nat.add_assoc]
    have hcj1 : (10 * k + (j + 1)).choose k ≤ 10 ^ (10 * f.level) :=
      (Nat.choose_le_two_pow _ _).trans (pow_le_ten_pow_of_le (by decide) (by decide) (by omega))
    wram_exec * [hA, hB, hC, hJ, hinv.rBuf0_eq, hdiv_eq]
    exact ⟨by wram_simp, by wram_simp [hm], by wram_simp [Nat.add_assoc],
      by wram_simp [Nat.add_assoc], by wram_simp⟩
  · intro v m _ ⟨hm, hA, hB, hC⟩
    have hk10 : 10 * k + 9 + 1 = 10 * (k + 1) := by omega
    have hprod10 : (10 * k + 9).choose k * (10 * (k + 1)) ≤ 10 ^ (10 * f.level) :=
      hk10 ▸ choose_mul_le_ten_pow (a := 10 * k + 9) (k := k) (L := f.level) (by omega)
    have hdiv10 : (10 * k + 9).choose k * (10 * (k + 1)) / (k + 1) =
        (10 * (k + 1)).choose (k + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (10 * k + 9) k
      rw [Nat.mul_comm, hk10] at h1
      rw [h1, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    have hc_le : (10 * (k + 1)).choose (k + 1) ≤ 10 ^ (10 * f.level) :=
      (Nat.choose_le_two_pow _ _).trans (pow_le_ten_pow_of_le (by decide) (by decide) (by omega))
    have hp_eq : 3 ^ (9 * k) * 19683 = 3 ^ (9 * (k + 1)) := by
      rw [show (19683 : ℕ) = 3 ^ 9 by decide, ← Nat.pow_add, show 9 * k + 9 = 9 * (k + 1) by ring]
    have hp_le : 3 ^ (9 * (k + 1)) ≤ 10 ^ (10 * f.level) :=
      pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
    have hp_prod : 3 ^ (9 * k) * 19683 ≤ 10 ^ (10 * f.level) := hp_eq.symm ▸ hp_le
    wram_exec * [hA, hB, hC, hinv.rBuf0_eq, hinv.rLevel_eq, hinv.rPow10_eq, hinv.rBuf2_eq,
      hk10, hdiv10, hp_eq]
    wram_call (NatSqrt.exec (w := w)) renamed phase1SqrtMap_injective
      [phase1SqrtMap, NatSqrt.arg,
       fits_of_le_widthEnv hw (by omega : 4 * (10 * (k + 1)).choose (k + 1) + 4 ≤ 16 * widthEnv f)]
      with y2 ⟨⟨hy2S, -, hy2m, -⟩, hy2out⟩
    have hy2S' : y2.regs rS = Nat.sqrt ((10 * (k + 1)).choose (k + 1)) := by
      simpa only [phase1SqrtMap, NatSqrt.root, NatSqrt.arg, Data.set_regs_self] using hy2S
    have hy2p10 : y2.regs rPow10 = 3 ^ (9 * (k + 1)) := by regs_frame
    have hblk_le : Nat.sqrt ((10 * (k + 1)).choose (k + 1)) * 3 ^ (9 * (k + 1)) ≤
        10 ^ (10 * f.level) :=
      (rectMMBlockSize_le_ten_pow (k + 1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
    wram_exec * [hy2S', hy2p10]
    have hsq : Nat.sqrt ((10 * (k + 1)).choose (k + 1)) ≤ 10 ^ (10 * f.level) :=
      (Nat.sqrt_le_self _).trans hc_le
    refine ⟨?_, by wram_simp [hy2m, hm], by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, (by regs_frame : (_ : Data 48).regs rPow2 = 9 * k + 9).trans (by ring),
      by regs_frame, by regs_frame, by wram_simp [rectMMBlockSize], by regs_frame, by regs_frame,
      by regs_frame⟩
    rw [show phase1SqrtMap NatSqrt.arg = rVal from rfl, Data.set_regs_self]
    omega

private theorem exec_computeLevelCode {f : RectCallFrame} {w : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hlevel : f.level = rectLevelFor f.n) (x : Data 48)
    (hxN : x.regs rN = f.n) (hxD : x.regs rD = f.d) :
    ∃ y, ExecWithin w computeLevelCode x y (87 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 12) ∧
      y.mem = x.mem ∧ y.regs rN = f.n ∧ y.regs rD = f.d ∧ y.regs rLevel = f.level := by
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hf19683 : Fits w 19683 :=
    lt_of_lt_of_le (by decide : 19683 < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right 64 _).trans hw))
  unfold computeLevelCode
  wram_exec * [hf19683]
  have hloop (s) (hs0 : LevelInv f.n f.d 0 x.mem s) :
      ∃ y, ExecWithin w (Code.loop (.lt rPow3 rN) computeLevelStepCode) s y
          (f.level * (5 * 10 ^ (10 * f.level) + 82) + 2) ∧
        LevelInv f.n f.d f.level x.mem y := by
    obtain ⟨y, hy, ⟨k, hk, hyInv⟩, hstop⟩ :=
      ExecWithin.loop_invariant (cond := .lt rPow3 rN) (body := computeLevelStepCode)
        (T := 5 * 10 ^ (10 * f.level) + 80)
        (fun st => ∃ k ≤ f.level, LevelInv f.n f.d k x.mem st)
        (fun st => f.level - st.regs rLevel)
        (fun st ⟨k, hk, hst⟩ hc => by
          have hklt : k < f.level := Nat.lt_of_le_of_ne hk fun hkeq =>
            not_lt_of_ge (le_rectMMBlockSize_rectLevelFor f.n)
              (by simpa only [Cond.holds_lt, hst.rPow3_eq, hst.rN_eq, hkeq, hlevel] using hc)
          obtain ⟨z, hz, hzInv⟩ := exec_computeLevelStepCode hw hklt st (hst.mem_eq ▸ hst)
          exact ⟨z, hz, ⟨k + 1, hklt, hst.mem_eq ▸ hzInv⟩,
            hst.rLevel_eq.symm ▸ hzInv.rLevel_eq.symm ▸ by omega⟩)
        ⟨0, Nat.zero_le _, hs0⟩
    have hkeq : k = f.level := Nat.le_antisymm hk (not_lt.mp fun hlt => hstop (by
      simpa only [Cond.holds_lt, hyInv.rPow3_eq, hyInv.rN_eq] using
        rectMMBlockSize_lt_of_lt_rectLevelFor (hlevel ▸ hlt)))
    rw [hs0.rLevel_eq, Nat.sub_zero] at hy
    exact ⟨y, hy.mono le_rfl, hkeq ▸ hyInv⟩
  wram_call (hloop _ ⟨rfl, by wram_simp [hxN], by wram_simp [hxD], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [Nat.choose_zero_right], by wram_simp [Nat.pow_zero],
      by wram_simp [rectMMBlockSize_zero], by wram_simp, by wram_simp, by wram_simp⟩)
    with y hyInv
  refine ⟨?_, hyInv.mem_eq, hyInv.rN_eq, hyInv.rD_eq, hyInv.rLevel_eq⟩
  have h10_pos : 1 ≤ 10 ^ (10 * f.level) := Nat.pow_pos (by decide)
  have h1 := (Nat.mul_le_mul (show f.level ≤ 10 * f.level + 1 by omega)
    (show 5 * 10 ^ (10 * f.level) + 82 ≤ 87 * 10 ^ (10 * f.level) by omega)).trans_eq
    (by ring : (10 * f.level + 1) * (87 * 10 ^ (10 * f.level)) =
      87 * (10 * f.level + 1) * 10 ^ (10 * f.level))
  omega

/-! ### Standalone flat list-output `ExecutesList` driver -/

/-- Flat row-major signed word input `[n, d, X₀₀, …, X_{n-1,d-1}, Y₀₀, …, Y_{d-1,n-1}]` for
`rectMMProgram`. -/
@[expose] def encodeRectMMInput (n d : ℕ)
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) : List ℕ :=
  [n, d] ++
    (List.finRange n).flatMap (fun i => List.ofFn fun q => Signed.encode (X i q)) ++
    (List.finRange d).flatMap (fun q => List.ofFn fun j => Signed.encode (Y q j))

/-- Flat row-major signed word output `[encode (C₀₀), …, encode (C_{n-1,n-1})]`. -/
@[expose] def encodeRectMMOutput (n : ℕ) (C : Fin n → Fin n → ℤ) : List ℕ :=
  (List.finRange n).flatMap (fun i => List.ofFn fun j => Signed.encode (C i j))

/-- Structured list-output driver computing `rectLevelFor n` internally and wrapping `code`. -/
private def driverCode : Code Basis.standard 48 := ram[
  rT0 ← #1; rN ← *rT0;
  rT0 ← #2; rD ← *rT0;
  ⟪computeLevelCode⟫;
  rLeftPtr ← #3;
  rTmp ← rN * rD;
  rRightPtr ← rLeftPtr + rTmp;
  rTmp2 ← rRightPtr + rTmp;
  rTmp3 ← rN * rN;
  *rTmp2 ← rTmp3;
  rT0 ← #1;
  rOutPtr ← rTmp2 + rT0;
  rScratchPtr ← rOutPtr + rTmp3;
  ⟪code⟫;
  rT0 ← #1;
  rTmp2 ← rOutPtr - rT0 ]

/-- Standalone deterministic, width-oblivious flat `Basis.standard` Word-RAM program computing
the full signed matrix product `X * Y` as a length-prefixed output list (`ExecutesList`),
computing the minimal tensor level `rectLevelFor n` at runtime. -/
def rectMMProgram : Program Basis.standard 48 :=
  driverCode.program rTmp2

/-- `rectMMProgram` uses no random-bit instructions. -/
theorem isRandFree_rectMMProgram : Program.IsRandFree rectMMProgram := by
  rw [rectMMProgram, Code.isRandFree_program]
  unfold driverCode computeLevelCode computeLevelStepCode
  simp only [Code.IsRandFree, true_and, and_true]
  exact ⟨by decide, isRandFree_code⟩

/-- `rectMMProgram` never inspects the machine word width. -/
theorem not_readsWidth_rectMMProgram : ¬rectMMProgram.ReadsWidth := by
  refine Code.not_readsWidth_program ?_ rTmp2
  unfold driverCode computeLevelCode computeLevelStepCode
  simp only [Code.ReadsWidth, Op.ReadsWidth, Op.bin, reduceCtorEq, false_or, or_false]
  exact not_or.mpr ⟨by decide, not_readsWidth_code⟩

/-- Canonical `RectCallFrame` allocated by `rectMMProgram` past its flat input list at
`level = rectLevelFor n`. -/
@[expose] def driverFrame (n d maxAbsLeft maxAbsRight : ℕ) : RectCallFrame where
  n := n
  d := d
  level := rectLevelFor n
  leftPtr := 3
  rightPtr := 3 + n * d
  outPtr := 4 + 2 * (n * d)
  scratchPtr := 4 + 2 * (n * d) + n * n
  maxAbsLeft := maxAbsLeft
  maxAbsRight := maxAbsRight

private theorem length_rowMajor {α : Type*} {n d : ℕ} (f : Fin n → Fin d → α) :
    ((List.finRange n).flatMap (fun i => List.ofFn (f i))).length = n * d := by
  rw [List.flatMap_ofFn_prod, List.length_ofFn]

private theorem getElem_rowMajor {α : Type*} {r c : ℕ} (g : Fin r → Fin c → α)
    (i : Fin r) (j : Fin c)
    (h : i.val * c + j.val < ((List.finRange r).flatMap fun a => List.ofFn (g a)).length) :
    ((List.finRange r).flatMap fun a => List.ofFn (g a))[i.val * c + j.val]'h = g i j := by
  have hgd := List.getD_flatMap_ofFn g ((g i j)) i j
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at hgd

private theorem init_mem_encodeRectMMInput {n d : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) :
    let inp := encodeRectMMInput n d X Y
    (Data.init inp : Data 48).mem 1 = n ∧
    (Data.init inp : Data 48).mem 2 = d ∧
    (∀ (i : Fin n) (q : Fin d),
      (Data.init inp : Data 48).mem (3 + i.val * d + q.val) = Signed.encode (X i q)) ∧
    (∀ (q : Fin d) (j : Fin n),
      (Data.init inp : Data 48).mem (3 + n * d + q.val * n + j.val) = Signed.encode (Y q j)) := by
  intro inp
  have hmem_at (j : ℕ) (hj : j < inp.length) : (Data.init inp : Data 48).mem (1 + j) = inp[j] :=
    (Block.holdsList_init (r := 48) inp).get j hj
  have hlenX := length_rowMajor (fun i q => Signed.encode (X i q))
  have hlenY := length_rowMajor (fun q j => Signed.encode (Y q j))
  have hlen : inp.length = 2 + n * d + d * n := by
    simp only [inp, encodeRectMMInput, List.length_append, List.length_cons, List.length_nil,
      hlenX, hlenY]
  have hlenHdX : ([n, d] ++ (List.finRange n).flatMap fun i =>
      List.ofFn fun q => Signed.encode (X i q)).length = 2 + n * d := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlenX]
  refine ⟨by simpa only [Nat.add_zero, inp, encodeRectMMInput, List.cons_append, List.nil_append,
        List.getElem_cons_zero] using hmem_at 0 (by omega),
    by simpa only [inp, encodeRectMMInput, List.cons_append, List.nil_append,
        List.getElem_cons_succ, List.getElem_cons_zero] using hmem_at 1 (by omega),
    fun i q => ?_, fun q j => ?_⟩
  · have hiq : i.val * d + q.val < n * d := by stride_omega [i.isLt, q.isLt]
    rw [show 3 + i.val * d + q.val = 1 + (2 + (i.val * d + q.val)) by omega,
      hmem_at _ (by omega)]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_left (lt_of_lt_of_eq (Nat.add_lt_add_left hiq 2) hlenHdX.symm),
      List.getElem_append_right (show ([n, d] : List ℕ).length ≤ _ from Nat.le_add_right 2 _)]
    simpa only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] using
      getElem_rowMajor (fun a b => Signed.encode (X a b)) i q (lt_of_lt_of_eq hiq hlenX.symm)
  · have hqj : q.val * n + j.val < d * n := by stride_omega [q.isLt, j.isLt]
    rw [show 3 + n * d + q.val * n + j.val = 1 + (2 + n * d + (q.val * n + j.val)) by omega,
      hmem_at _ (by omega)]
    simp only [inp, encodeRectMMInput]
    rw [List.getElem_append_right (le_of_eq_of_le hlenHdX (Nat.le_add_right _ _))]
    simpa only [hlenHdX, Nat.add_sub_cancel_left] using
      getElem_rowMajor (fun a b => Signed.encode (Y a b)) q j (lt_of_lt_of_eq hqj hlenY.symm)

/-- End-to-end `ExecutesList` certificate for `rectMMProgram` on canonical `Cslib.WordRAM`,
computing `rectLevelFor n` at runtime from `[n, d, X, Y]`. -/
theorem executesList_rectMMProgram {w n d maxAbsLeft maxAbsRight : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hd : d ≤ 4 ^ rectLevelFor n)
    (hX : ∀ i q, (X i q).natAbs ≤ maxAbsLeft) (hY : ∀ q j, (Y q j).natAbs ≤ maxAbsRight)
    (hw : rectButterflyWidth (driverFrame n d maxAbsLeft maxAbsRight) ≤ w) :
    ∃ steps : ℕ,
      ExecutesList w rectMMProgram (.init (encodeRectMMInput n d X Y))
        (encodeRectMMOutput n fun i j => ∑ q : Fin d, X i q * Y q j) steps ∧
      steps ≤ rectButterflyTime n (rectLevelFor n) := by
  let f := driverFrame n d maxAbsLeft maxAbsRight
  have hsc : 4 + 2 * (n * d) + n * n + 4 * 10 ^ (10 * rectLevelFor n) ≤ widthEnv f :=
    (le_widthEnv_basic f).1
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hnd_comm := Nat.mul_comm d n
  obtain ⟨hm1, hm2, hmX, hmY⟩ := init_mem_encodeRectMMInput X Y
  obtain ⟨y, T, ⟨m, hm, hex⟩, hT, hout, hfit⟩ :
      WP w driverCode (.init (encodeRectMMInput n d X Y)) fun y T =>
        T + 1 ≤ rectButterflyTime n (rectLevelFor n) ∧
        outputList y.mem (y.regs rTmp2) = encodeRectMMOutput n (fun i j => ∑ q, X i q * Y q j) ∧
        Fits w (y.regs rTmp2 + (encodeRectMMOutput n (fun i j => ∑ q, X i q * Y q j)).length) := by
    unfold driverCode
    wram_exec * [hm1, hm2]
    wram_call (exec_computeLevelCode (f := f) hw rfl _ ..) with z0 ⟨hz0m, hz0N, hz0D, hz0Lvl⟩
    dsimp only [f, driverFrame] at hz0N hz0D hz0Lvl
    wram_exec * [hz0N, hz0D]
    wram_call (exec_rectSignedButterfly_tight f X Y _ (le_rectMMBlockSize_rectLevelFor n) hd
        (Finset.disjoint_left.mpr fun _ ha => Block.notMem_footprint (Block.disj_left le_rfl _ ha))
        (Finset.disjoint_left.mpr fun _ ha => Block.notMem_footprint
          (Block.disj_left (show 3 + n * d ≤ 4 + 2 * (n * d) + n * n by omega) _ ha))
        (Finset.disjoint_left.mpr fun _ ha => Block.notMem_footprint
          (Block.disj_left (show 3 + n * d + d * n ≤ 4 + 2 * (n * d) + n * n by omega) _ ha))
        ..) [hw]
      with z1 ⟨hz1args, hz1out, hz1frame⟩
    · wram_exec * [show z1.regs rOutPtr = 4 + 2 * (n * d) from hz1args.rOutPtr_eq]
      have hhdr_eq : z1.mem (3 + 2 * (n * d)) = n * n := by
        rw [hz1frame _ (Finset.notMem_union.mpr ⟨Block.notMem_footprint
            (Or.inl (show _ < 4 + 2 * (n * d) by omega)), Block.notMem_footprint
            (Or.inl (show _ < 4 + 2 * (n * d) + n * n by omega))⟩),
          show 3 + 2 * (n * d) = 3 + n * d + n * d by omega]
        wram_simp
      have hreg : ((z1.set rT0 1).set rTmp2 (4 + 2 * (n * d) - 1)).regs rTmp2 = 3 + 2 * (n * d) :=
        (Data.set_regs_self _ _ _).trans (by omega)
      have hlenO := length_rowMajor (fun i j : Fin n => Signed.encode (∑ q : Fin d, X i q * Y q j))
      refine ⟨?_, ?_, by simpa only [hreg, encodeRectMMOutput, hlenO] using
        fits_of_le_widthEnv (f := f) hw (by omega)⟩
      · have h1 := Nat.mul_le_mul_right ((10 * rectLevelFor n + 1) * 10 ^ (10 * rectLevelFor n))
          (by decide : 487 ≤ 1840)
        have h2 : 87 * (10 * rectLevelFor n + 1) * 10 ^ (10 * rectLevelFor n) +
            400 * (10 * rectLevelFor n + 1) * 10 ^ (10 * rectLevelFor n) =
            487 * ((10 * rectLevelFor n + 1) * 10 ^ (10 * rectLevelFor n)) := by ring
        have h3 := Nat.mul_assoc 1840 (10 * rectLevelFor n + 1) (10 ^ (10 * rectLevelFor n))
        simp only [rectButterflyTime, f, driverFrame]
        omega
      · rw [outputList_eq_iff, hreg, Data.set_mem, Data.set_mem]
        refine ⟨by rw [hhdr_eq, encodeRectMMOutput, hlenO], fun q => ?_⟩
        have hq_lt : q.val < n * n := by simpa only [encodeRectMMOutput, hlenO] using q.isLt
        have hn_pos : 0 < n :=
          Nat.pos_of_ne_zero fun h => by simp only [h, Nat.mul_zero, Nat.not_lt_zero] at hq_lt
        let qi : Fin n := ⟨q.val / n, Nat.div_lt_of_lt_mul hq_lt⟩
        let qj : Fin n := ⟨q.val % n, Nat.mod_lt _ hn_pos⟩
        have hq_eq : qi.val * n + qj.val = q.val :=
          Nat.mul_comm n (q.val / n) ▸ Nat.div_add_mod q.val n
        simp only [Block.read]
        dsimp only [f, driverFrame] at hz1out
        rw [show 3 + 2 * (n * d) + 1 + q.val = 4 + 2 * (n * d) + qi.val * n + qj.val by omega,
          hz1out qi qj]
        change _ = (encodeRectMMOutput n fun i j => ∑ r : Fin d, X i r * Y r j)[q.val]
        exact (getElem_rowMajor (fun i j => Signed.encode (∑ r : Fin d, X i r * Y r j)) qi qj
          (lt_of_eq_of_lt hq_eq q.isLt)).symm.trans (by simp only [encodeRectMMOutput, hq_eq])
    · exact fun i q => ⟨hX i q, by
        have : i.val * d + q.val < n * d := by
          stride_omega [show i.val < n from i.isLt, show q.val < d from q.isLt]
        simpa only [f, driverFrame, Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : 3 + i.val * d + q.val ≠ 3 + n * d + n * d), hz0m] using
          hmX i q⟩
    · exact fun q j => ⟨hY q j, by
        have : q.val * n + j.val < d * n := by
          stride_omega [show q.val < d from q.isLt, show j.val < n from j.isLt]
        simpa only [f, driverFrame, Data.set_mem, Data.write_mem,
          Function.update_of_ne (by omega : 3 + n * d + q.val * n + j.val ≠ 3 + n * d + n * d),
          hz0m] using hmY q j⟩
    · exact ⟨by wram_simp [hz0N, f, driverFrame], by wram_simp [hz0D, f, driverFrame],
        by wram_simp [hz0Lvl, f, driverFrame], by wram_simp [f, driverFrame],
        by wram_simp [f, driverFrame],
        (by wram_simp : (_ : Data 48).regs rOutPtr = 3 + n * d + n * d + 1).trans
          (show _ = 4 + 2 * (n * d) by omega),
        (by wram_simp : (_ : Data 48).regs rScratchPtr = 3 + n * d + n * d + 1 + n * n).trans
          (show _ = 4 + 2 * (n * d) + n * n by omega)⟩
  exact ⟨m + 1, hout ▸ hex.executesList rTmp2 (by rwa [hout]),
    (Nat.add_le_add_right hm 1).trans hT⟩

/-- Composed `O(n ^ 2 * (log₂ n + 1) ^ 2)` end-to-end `ExecutesList` theorem for `rectMMProgram`
covering all `2 ≤ n` and `d ≤ Nat.nthRoot 9 n + 1` with no caller-supplied tensor level. -/
theorem executesList_rectMMProgram_of_nthRoot {w n d maxAbsLeft maxAbsRight : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ)
    (hn2 : 2 ≤ n) (hd : d ≤ Nat.nthRoot 9 n + 1)
    (hX : ∀ i q, (X i q).natAbs ≤ maxAbsLeft) (hY : ∀ q j, (Y q j).natAbs ≤ maxAbsRight)
    (hw : rectButterflyWidth (driverFrame n d maxAbsLeft maxAbsRight) ≤ w) :
    ∃ steps : ℕ,
      ExecutesList w rectMMProgram (.init (encodeRectMMInput n d X Y))
        (encodeRectMMOutput n fun i j => ∑ q : Fin d, X i q * Y q j) steps ∧
      steps ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨steps, hex, hsteps⟩ := executesList_rectMMProgram X Y
    (hd.trans (nthRoot_nine_add_one_le_four_pow_rectLevelFor hn2)) hX hY hw
  exact ⟨steps, hex, hsteps.trans (rectButterflyTime_le_n_sq_log_sq (by omega))⟩

/-! ### Checked boundary witness -/

private example :
    let X : Fin 3 → Fin 2 → ℤ := ![![1, -2], ![-3, 4], ![0, -5]]
    let Y : Fin 2 → Fin 3 → ℤ := ![![-1, 2, 0], ![3, -4, 5]]
    let C : Fin 3 → Fin 3 → ℤ := ![![-7, 10, -10], ![15, -22, 20], ![-15, 20, -25]]
    ∃ steps : ℕ,
      ExecutesList (rectButterflyWidth (driverFrame 3 2 5 5)) rectMMProgram
        (.init (encodeRectMMInput 3 2 X Y)) (encodeRectMMOutput 3 C) steps ∧
      steps ≤ 4 * 10 ^ 16 * 3 ^ 2 * (Nat.log 2 3 + 1) ^ 2 := by
  intro X Y C
  exact (funext fun i => funext fun j =>
      (by decide : ∀ a b, C a b = ∑ q : Fin 2, X a q * Y q b) i j) ▸
    executesList_rectMMProgram_of_nthRoot X Y (by decide) (by decide)
      (by decide) (by decide) le_rfl

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
