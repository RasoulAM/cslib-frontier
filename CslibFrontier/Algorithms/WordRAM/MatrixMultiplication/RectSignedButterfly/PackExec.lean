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
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega

/-!
# Execution proofs for Phases 0–3 and radix decoders of `RectSignedButterfly`

Proves exact `ExecWithin` certificates for Phase 0 setup (reusing `Power.exec`), Phase 1
Hamming-shell mask table construction (reusing `NatSqrt.exec`), the unified radix-7 and
radix-10 digit decoders (`exec_decode7Code`, `exec_decode10Code`), and Phases 2–3 left/right
matrix packing matching `Schonhage.BandDigits.bandValue`.

## Main results

* `Internal.exec_setupCode`: computes `L = 10 * level`, `2^L`, `7^L`, `10^L`, `3^(9*level)`, and
  scratch buffer pointers.
* `Internal.exec_phase1MaskCode`: builds `maskTbl[0..2^L)` and computes `s`, `s^2`.
* `Internal.exec_decode10Code`: radix-10 Hamming-shell digit decoder consumed by Phase 8 unpacking.
* `Internal.exec_phase2PackLeftCode`, `Internal.exec_phase3PackRightCode`: pack `X` and `Y` into
  `buf0` and `buf2` matching `Schonhage.BandDigits.bandValue`.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ prefixCount prefixCount_zero prefixCount_succ
   prefixCount_le prefixCount_full)

/-! ### Phase 0: Power and pointer setup -/

private theorem exec_setupPowsLoop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hxL : x.regs rL = 10 * f.level) (hxI : x.regs rI = 0)
    (hx2 : x.regs rPow2 = 1) (hx7 : x.regs rPow7 = 1) (hx10 : x.regs rPow10 = 1)
    (hxT0 : x.regs rT0 = 10) (hxT1 : x.regs rT1 = 2) (hxT2 : x.regs rT2 = 7)
    (hxT3 : x.regs rT3 = 1) :
    ∃ y, ExecWithin w setupPowsLoop x y (10 * f.level * 6 + 2) ∧
      y.mem = x.mem ∧ y.regs rPow2 = 2 ^ (10 * f.level) ∧
      y.regs rPow7 = 7 ^ (10 * f.level) ∧ y.regs rPow10 = 10 ^ (10 * f.level) := by
  have hL_le := ten_mul_le_ten_pow f.level
  have h10_le := (le_widthEnv_basic f).2.2
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold setupPowsLoop
  wram_loop_count (fun i s => s.mem = x.mem ∧ s.regs rPow2 = 2 ^ i ∧
      s.regs rPow7 = 7 ^ i ∧ s.regs rPow10 = 10 ^ i)
    limit (10 * f.level) cost 4 [hxL, hxI, hx2, hx7, hx10]
  · intro i hi v m hI ⟨hm, h2, h7, h10⟩
    have h2le := Nat.pow_succ 2 i ▸ pow_le_ten_pow_of_le (by decide) (by decide) hi
    have h7le := Nat.pow_succ 7 i ▸ pow_le_ten_pow_of_le (by decide) (by decide) hi
    have h10le := Nat.pow_succ 10 i ▸ pow_le_ten_pow_of_le (by decide) (by decide) hi
    wram_exec * [hI, h2, h7, h10]
    wram_simp [hm, Nat.pow_succ]
  · intro v m _ ⟨hm, h2, h7, h10⟩
    exact ⟨by omega, hm, h2, h7, h10⟩

theorem exec_setupCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hargs : HoldsRectArgs f x) :
    ∃ y, ExecWithin w setupCode x y (18 * (10 * f.level) + 32) ∧
      y.mem = x.mem ∧ HoldsPows f y := by
  have hL_le := ten_mul_le_ten_pow f.level
  have h10_pos : 1 ≤ 10 ^ (10 * f.level) := Nat.pow_pos (by decide)
  obtain ⟨hsc_le, -, h10_le⟩ := le_widthEnv_basic f
  have h3_le := pow_le_ten_pow_of_le (b := 3) (by decide) (by decide)
    (by omega : 9 * f.level ≤ 10 * f.level)
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold setupCode
  wram_exec * [hargs.rLevel_eq, Nat.mul_comm f.level 10]
  wram_call (exec_setupPowsLoop hw _ ..) framed with v1 m1 ⟨hm1, hp2, hp7, hp10⟩
  wram_exec * [hargs.rLevel_eq, Nat.mul_comm f.level 9]
  wram_call (Power.exec (w := w) 3 (9 * f.level) (by decide)) renamed setupPow3Map_injective
    [fits_of_le_widthEnv hw (by omega : 3 ^ (9 * f.level) + 9 * f.level + 2 ≤ 16 * widthEnv f)]
    with y2 ⟨⟨hy2p3, -, -, hy2m, -, -⟩, hy2out⟩
  wram_exec *
  refine ⟨by wram_simp [hy2m, hm1], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first | regs_frame | (wram_simp [Nat.two_mul, Nat.add_assoc])
  ring

/-! ### Phase 1: Hamming-shell mask table and integer square root -/

private theorem exec_phase1PopCode {f : RectCallFrame} {w m : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hm : m < 2 ^ (10 * f.level))
    (z : Data 48) (hzL : z.regs rL = 10 * f.level) (hzJ : z.regs rJ = 0)
    (hzTmp : z.regs rTmp = m) (hzWt : z.regs rWt = 0)
    (hzT0 : z.regs rT0 = 2) (hzT1 : z.regs rT1 = 1) :
    ∃ y, ExecWithin w phase1PopCode z y (10 * f.level * 6 + 2) ∧
      y.mem = z.mem ∧ y.regs rWt = population (10 * f.level) m := by
  set L := 10 * f.level
  have h2le10 : 2 ^ L ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  have hL_le := ten_mul_le_ten_pow f.level
  have h10_le := (le_widthEnv_basic f).2.2
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold phase1PopCode
  wram_loop_count (fun j s => s.mem = z.mem ∧ s.regs rTmp ≤ m ∧ s.regs rWt ≤ j ∧
      s.regs rWt + population (L - j) (s.regs rTmp) = population L m)
    limit L cost 4 [hzL, hzJ, hzTmp, hzWt]
  · intro j hj v mem hJ ⟨hsm, htle, hwtLe, hpop⟩
    wram_exec * [hJ]
    wram_simp [hsm]
    refine ⟨by omega, by omega, ?_⟩
    rw [show L - j = (L - (j + 1)) + 1 by omega, population_succ] at hpop
    omega
  · intro v mem _ ⟨hsm, _, _, hpop⟩
    rw [population_zero, Nat.add_zero] at hpop
    exact ⟨by omega, hsm, hpop⟩

private theorem exec_phase1ScanCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hp : HoldsPows f x)
    (hxI : x.regs rI = 0) (hxVal : x.regs rVal = 0)
    (hxT0 : x.regs rT0 = 2) (hxT1 : x.regs rT1 = 1) :
    ∃ y, ExecWithin w phase1ScanCode x y (2 ^ (10 * f.level) * (10 * f.level * 6 + 15) + 2) ∧
      Modifies (maskBlock f).footprint x.mem y.mem ∧
      y.regs rVal = (10 * f.level).choose f.level ∧
      ∀ m < 2 ^ (10 * f.level),
        y.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
          if population (10 * f.level) m = f.level then
            prefixCount (10 * f.level) f.level m
          else 2 ^ (10 * f.level) := by
  set L := 10 * f.level
  set k := f.level
  set mtBase := f.scratchPtr + 3 * 10 ^ L
  have h2le10 : 2 ^ L ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hsc_le : f.scratchPtr + 4 * 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).1
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold phase1ScanCode
  wram_loop_count (fun m s => Modifies (maskBlock f).footprint x.mem s.mem ∧
      s.regs rVal = prefixCount L k m ∧
      ∀ j < m, s.mem (mtBase + j) = if population L j = k then prefixCount L k j else 2 ^ L)
    limit (2 ^ L) cost (L * 6 + 13) [hp.rPow2_eq, hxI, Nat.zero_le, Modifies.refl,
      prefixCount_zero, hxVal]
  · intro m hmlt v mem hI ⟨hmod, hsVal, htbl⟩
    have hmr_le := prefixCount_le L k m
    wram_exec * [hI]
    wram_call (exec_phase1PopCode hw hmlt _ (by regs_frame) ..) framed with v1 m1 ⟨hm1, hWt⟩
    have hmt_owns : (maskBlock f).Owns (mtBase + m) :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hmlt _⟩
    wram_exec * [hI, hWt, hsVal, hp.rMaskTbl_eq, hp.args.rLevel_eq, hp.rPow2_eq]
    all_goals
      refine ⟨by wram_simp, ?_, by wram_simp [prefixCount_succ, hsVal, hc, L, k],
        fun j hj => ?_⟩
      · wram_simp [hm1]
        exact Modifies.trans_self hmod (Modifies.write_of_owns hmt_owns _)
      · rcases eq_or_ne j m with rfl | hjm
        · wram_simp [hc, L, k]
        · wram_simp [show mtBase + j ≠ mtBase + m by omega, hm1, htbl j (by omega)]
  · intro v mem _ ⟨hmod, hVal, htbl⟩
    rw [prefixCount_full] at hVal
    exact ⟨le_rfl, hmod, hVal, htbl⟩

theorem exec_phase1MaskCode {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hp : HoldsPows f x) :
    ∃ y, ExecWithin w phase1MaskCode x y
        (26 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 32) ∧
      HoldsSession f y ∧
      Modifies (maskBlock f).footprint x.mem y.mem ∧
      ∀ m < 2 ^ (10 * f.level),
        y.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
          if population (10 * f.level) m = f.level then
            prefixCount (10 * f.level) f.level m
          else 2 ^ (10 * f.level) := by
  set L := 10 * f.level
  set C := L.choose f.level
  have h2le10 : 2 ^ L ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have h10_pos : 1 ≤ 10 ^ L := Nat.pow_pos (by decide)
  have hch_le : C ≤ 2 ^ L := by
    simpa only [prefixCount_full, Cslib.Algorithms.MatrixMultiplication.Schonhage.K] using
      prefixCount_le L f.level (2 ^ L)
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold phase1MaskCode
  wram_exec *
  wram_call (exec_phase1ScanCode hw _ (by regs_frame) ..) framed with v1 m1 ⟨hy1mod, hy1Val, hy1tbl⟩
  have hy1arg : (Data.havoc phase1ScanCode ((((x.set rI 0).set rVal 0).set rT0 2).set rT1 1)
      v1 m1).regs (phase1SqrtMap NatSqrt.arg) = C := by
    wram_simp [phase1SqrtMap, NatSqrt.arg, hy1Val, C, L]
  wram_call (NatSqrt.exec (w := w)) renamed phase1SqrtMap_injective
    [hy1arg, fits_of_le_widthEnv hw (by omega : 4 * C + 4 ≤ 16 * widthEnv f)]
    with y2 ⟨⟨hy2S, -, hy2m, -⟩, hy2out⟩
  have hy2S' : y2.regs rS = Nat.sqrt C := hy1arg ▸ hy2S
  have hsq : Nat.sqrt C * Nat.sqrt C ≤ C := Nat.sqrt_le C
  wram_exec *
  refine ⟨?_, ⟨by regs_frame, by wram_simp [hy2S', C, L], by wram_simp [C, L]⟩,
    by simpa only [Data.set_mem, Data.havoc_mem, hy2m] using hy1mod,
    fun m hm => by simpa only [Data.set_mem, Data.havoc_mem, hy2m] using hy1tbl m hm⟩
  rw [hy1arg]
  have h1 : 2 ^ L * (L * 6 + 15) ≤ 6 * (L * 10 ^ L) + 15 * 10 ^ L :=
    (Nat.mul_le_mul_right _ h2le10).trans_eq (by ring)
  have h2 : Nat.sqrt C ≤ 10 ^ L := ((Nat.sqrt_le_self C).trans hch_le).trans h2le10
  have h3 : 26 * (L + 1) * 10 ^ L = 26 * (L * 10 ^ L) + 26 * 10 ^ L := by ring
  dsimp only [C, L] at h1 h2 h3 h10_pos ⊢
  omega

/-! ### Unified digit-splitting decoders (radix 7 and radix 10) -/

/-- Unified split-accumulator register invariant shared by radix-7 and radix-10 decoders. -/
private structure SplitRegInv (t1 t2 : ℕ) (usePow4 : Bool) (j : ℕ) (d : SplitAcc)
    (s : Data 48) : Prop where
  wt : s.regs rWt = d.wt
  mask : s.regs rMask = d.mask
  bp : s.regs rBitPow = d.bitPow
  i0 : s.regs rI0 = d.a
  q : s.regs rQ = d.b
  p3 : s.regs rPow3Acc = d.powA
  p4 : usePow4 = true → s.regs rPow4Acc = d.powB
  t1_eq : s.regs rT1 = t1
  t2_eq : s.regs rT2 = t2
  t3_eq : s.regs rT3 = 1
  wtLe : d.wt ≤ j
  maskLt : d.mask < 2 ^ j
  bpEq : d.bitPow = 2 ^ j
  p3Eq : d.powA = 3 ^ (j - d.wt)
  aLt : d.a < d.powA
  p4Eq : if usePow4 then d.powB = 4 ^ d.wt else d.powB = d.powA
  bLt : d.b < d.powB

private theorem SplitRegInv.digTmp {t1 t2 : ℕ} {usePow4 : Bool} {j : ℕ} {d : SplitAcc}
    {s : Data 48} (h : SplitRegInv t1 t2 usePow4 j d s) (dig tmp : ℕ) :
    SplitRegInv t1 t2 usePow4 j d ((s.set rDig dig).set rTmp tmp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hu => ?_, ?_, ?_, ?_,
    h.wtLe, h.maskLt, h.bpEq, h.p3Eq, h.aLt, h.p4Eq, h.bLt⟩ <;>
    wram_simp [h.wt, h.mask, h.bp, h.i0, h.q, h.p3, h.p4, h.t1_eq, h.t2_eq, h.t3_eq]

/-- Unified executor for `decodeLoopCode branch` computing `SplitAcc.decode spec (10 * level) idx`.
Shared by radix-7 packing (`decode7Code`) and radix-10 unpacking (`decode10Code`). -/
private theorem exec_decodeLoopCode {f : RectCallFrame} {w Tbranch idx t1 t2 : ℕ} {usePow4 : Bool}
    (hw : rectButterflyWidth f ≤ w) (spec : SplitSpec) (branch : Code .standard 48)
    (hbase0 : 0 < spec.base) (hidx : idx < 10 ^ (10 * f.level))
    (hpres : branch.Preserves rL ∧ branch.Preserves rJ ∧ branch.Preserves rTmp ∧
      branch.Preserves rT0 ∧ branch.Preserves rBitPow ∧ branch.Preserves rT3)
    (hbranch : ∀ (j : ℕ) (st : SplitAcc) (s : Data 48) (dig : ℕ),
      j < 10 * f.level → dig < spec.base → SplitRegInv t1 t2 usePow4 j st s →
      s.regs rDig = dig →
      ∃ z, ExecWithin w branch s z Tbranch ∧ z.mem = s.mem ∧
        SplitRegInv t1 t2 usePow4 (j + 1) (st.apply (spec.delta dig))
          ((z.set rBitPow (st.bitPow + st.bitPow)).set rJ (j + 1)))
    (x : Data 48) (hxL : x.regs rL = 10 * f.level) (hxJ : x.regs rJ = 0)
    (hxTmp : x.regs rTmp = idx) (hxT0 : x.regs rT0 = spec.base)
    (hxInv : SplitRegInv t1 t2 usePow4 0 SplitAcc.init x) :
    ∃ y, ExecWithin w (decodeLoopCode branch) x y (10 * f.level * (Tbranch + 6) + 2) ∧
      y.mem = x.mem ∧
      y.regs rWt = (SplitAcc.decode spec (10 * f.level) idx).wt ∧
      y.regs rMask = (SplitAcc.decode spec (10 * f.level) idx).mask ∧
      y.regs rI0 = (SplitAcc.decode spec (10 * f.level) idx).a ∧
      y.regs rQ = (SplitAcc.decode spec (10 * f.level) idx).b := by
  set L := 10 * f.level
  have h10_le := (le_widthEnv_basic f).2.2
  have hL_le := ten_mul_le_ten_pow f.level
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  obtain ⟨hL, hJ, hTmp, hT0, hBP, hT3⟩ := hpres
  let body : Code .standard 48 := ram[rDig ← rTmp % rT0; rTmp ← rTmp / rT0; ⟪branch⟫;
    rBitPow ← rBitPow + rBitPow; rJ ← rJ + rT3]
  have hpresL : body.Preserves rL := ⟨by decide, by decide, hL, by decide, by decide⟩
  have hpresT0 : body.Preserves rT0 := ⟨by decide, by decide, hT0, by decide, by decide⟩
  have hpresT3 : body.Preserves rT3 := ⟨by decide, by decide, hT3, by decide, by decide⟩
  unfold decodeLoopCode
  wram_loop_count (fun j s => ∃ tmp st, tmp ≤ idx ∧ s.mem = x.mem ∧ s.regs rTmp = tmp ∧
      SplitRegInv t1 t2 usePow4 j st s ∧
      SplitAcc.loop spec (L - j) tmp st = SplitAcc.decode spec L idx)
    limit L cost (Tbranch + 4) [hxL, hxJ, hpresL]
  · exact ⟨idx, SplitAcc.init, le_rfl, hxTmp, hxInv, rfl⟩
  · intro j hjlt v m hsJ ⟨tmp, st, htle, hsm, hsTmp, hInv, hloopEq⟩
    have hbp := hInv.bpEq ▸ pow_le_ten_pow_of_le (L := L) (by decide) (by decide) hjlt.le
    have hdiv_le := Nat.div_le_self tmp spec.base
    have hmod_le := Nat.mod_le tmp spec.base
    rw [show L - j = (L - (j + 1)) + 1 by omega, SplitAcc.loop] at hloopEq
    have hsT0 := (Data.havoc_regs_of_preserves hpresT0 x v m).trans hxT0
    have hsT3 := (Data.havoc_regs_of_preserves hpresT3 x v m).trans hxInv.t3_eq
    wram_exec * [Nat.ne_of_gt hbase0]
    wram_call (hbranch j st _ (tmp % spec.base) hjlt (Nat.mod_lt _ hbase0) (hInv.digTmp _ _)
        (by wram_simp))
      framed with v1 m1 ⟨hz1m, hz1Inv⟩
    wram_exec * [hBP, hJ, hsJ, hT3, hTmp, hInv.bp]
    exact ⟨by wram_simp, tmp / spec.base, _, hdiv_le.trans htle,
      by wram_simp [hz1m, hsm], by wram_simp [hTmp], hz1Inv, hloopEq⟩
  · intro v m _ ⟨_, st, _, hym, _, hInvY, hloopEq⟩
    rw [SplitAcc.loop] at hloopEq
    subst hloopEq
    exact ⟨le_rfl, hym, hInvY.wt, hInvY.mask, hInvY.i0, hInvY.q⟩

private theorem split_pow_bounds {f : RectCallFrame} {t1 t2 : ℕ} {useP4 : Bool} {j : ℕ}
    {d : SplitAcc} {x : Data 48} (h : SplitRegInv t1 t2 useP4 j d x) (hjlt : j < 10 * f.level) :
    10 ^ (10 * f.level) ≤ widthEnv f ∧ 10 * f.level ≤ 10 ^ (10 * f.level) ∧
    d.wt ≤ j ∧ d.mask < 2 ^ j ∧ d.bitPow = 2 ^ j ∧
    2 ^ j ≤ 10 ^ (10 * f.level) ∧ 3 ^ (j - d.wt) ≤ 10 ^ (10 * f.level) ∧
    4 ^ d.wt ≤ 10 ^ (10 * f.level) :=
  have hwt := h.wtLe
  ⟨(le_widthEnv_basic f).2.2, ten_mul_le_ten_pow f.level, hwt, h.maskLt, h.bpEq,
   pow_le_ten_pow_of_le (by decide) (by decide) (by omega),
   pow_le_ten_pow_of_le (by decide) (by decide) (by omega),
   pow_le_ten_pow_of_le (by decide) (by decide) (by omega)⟩

private theorem splitRegInv_step {t1 t2 : ℕ} {useP4 : Bool} {j : ℕ}
    {d : SplitAcc} {δ : SplitDelta} {x z : Data 48}
    (h : SplitRegInv t1 t2 useP4 j d x)
    (hwt : z.regs rWt = d.wt + δ.dwt) (hmask : z.regs rMask = d.mask + δ.dmask * d.bitPow)
    (hi0 : z.regs rI0 = d.a + δ.da * d.powA) (hq : z.regs rQ = d.b + δ.db * d.powB)
    (hp3 : z.regs rPow3Acc = d.powA * δ.mulA)
    (hp4 : useP4 = true → z.regs rPow4Acc = d.powB * δ.mulB)
    (ht1 : z.regs rT1 = t1) (ht2 : z.regs rT2 = t2) (ht3 : z.regs rT3 = 1)
    (hdm : δ.dmask = δ.dwt)
    (hstepA : (δ.dwt = 0 ∧ δ.mulA = 3 ∧ δ.da < 3) ∨ (δ.dwt = 1 ∧ δ.mulA = 1 ∧ δ.da = 0))
    (hstepB : (useP4 = true ∧ ((δ.dwt = 0 ∧ δ.mulB = 1 ∧ δ.db = 0) ∨
        (δ.dwt = 1 ∧ δ.mulB = 4 ∧ δ.db < 4))) ∨
      (useP4 = false ∧ ((δ.dwt = 0 ∧ δ.mulB = 3 ∧ δ.db < 3) ∨
        (δ.dwt = 1 ∧ δ.mulB = 1 ∧ δ.db = 0)))) :
    SplitRegInv t1 t2 useP4 (j + 1) (d.apply δ)
      ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)) := by
  have hwtLe := h.wtLe
  have hmaskLt := h.maskLt
  have hreg {r : Fin 48} {v : ℕ} (hv : z.regs r = v)
      (hr : 34 ≤ r.val ∧ r.val ≠ 36 := by decide) :
      ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)).regs r = v := by
    rw [Data.set_regs_of_ne (fun h => absurd (h ▸ hr) (by decide)),
      Data.set_regs_of_ne (fun h => absurd (h ▸ hr) (by decide)), hv]
  refine ⟨hreg hwt, hreg hmask, by wram_simp [SplitAcc.apply, Nat.mul_two],
    hreg hi0, hreg hq, hreg hp3, fun hu => hreg (hp4 hu), hreg ht1, hreg ht2, hreg ht3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [SplitAcc.apply]
  · rcases hstepA with ⟨hdw, _, _⟩ | ⟨hdw, _, _⟩ <;> omega
  · rw [hdm, h.bpEq, Nat.pow_succ]
    rcases hstepA with ⟨hdw, _, _⟩ | ⟨hdw, _, _⟩ <;> simp only [hdw] <;> omega
  · rw [h.bpEq, Nat.pow_succ]
  · rcases hstepA with ⟨hdw, hmA, _⟩ | ⟨hdw, hmA, _⟩
    · rw [hdw, hmA, h.p3Eq, show j + 1 - (d.wt + 0) = j - d.wt + 1 by omega, Nat.pow_succ]
    · rw [hdw, hmA, h.p3Eq, Nat.mul_one, show j + 1 - (d.wt + 1) = j - d.wt by omega]
  · rcases hstepA with ⟨_, hmA, hdA⟩ | ⟨_, hmA, hdA⟩ <;> stride_omega [h.aLt, hmA, hdA]
  · have hp4Eq := h.p4Eq
    rcases hstepB with ⟨rfl, ⟨hdw, hmB, _⟩ | ⟨hdw, hmB, _⟩⟩ | ⟨rfl, ⟨hdw, hmB, _⟩ | ⟨hdw, hmB, _⟩⟩
    · simp_all
    · simp_all [Nat.pow_succ]
    · rcases hstepA with ⟨_, hmA, _⟩ | ⟨hdw', _, _⟩ <;> simp_all
    · rcases hstepA with ⟨hdw', _, _⟩ | ⟨_, hmA, _⟩ <;> simp_all
  · rcases hstepB with ⟨_, ⟨_, hmB, hdB⟩ | ⟨_, hmB, hdB⟩⟩ | ⟨_, ⟨_, hmB, hdB⟩ | ⟨_, hmB, hdB⟩⟩ <;>
      stride_omega [h.bLt, hmB, hdB]

private theorem fits_digit_acc {f : RectCallFrame} {w a d p m : ℕ}
    (hw : rectButterflyWidth f ≤ w) (ha : a < p) (hd : d ≤ m) (hm : m ≤ 4)
    (hp : p ≤ 10 ^ (10 * f.level)) :
    Fits w (d * p) ∧ Fits w (a + d * p) ∧ Fits w (p * (m + 1)) := by
  have h10 := (le_widthEnv_basic f).2.2
  have hdp : d * p ≤ 4 * p := Nat.mul_le_mul_right p (hd.trans hm)
  have hpm : p * (m + 1) ≤ 5 * p :=
    (Nat.mul_le_mul_left p (Nat.add_le_add_right hm 1)).trans_eq (Nat.mul_comm p 5)
  exact ⟨fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega)⟩

private theorem exec_decode7BranchCode {f : RectCallFrame} {w j dig : ℕ} {d : SplitAcc}
    (hw : rectButterflyWidth f ≤ w) (hjlt : j < 10 * f.level) (hdig : dig < 7)
    (x : Data 48) (h : SplitRegInv 3 4 true j d x) (hxDig : x.regs rDig = dig) :
    ∃ z, ExecWithin w decode7BranchCode x z 8 ∧ z.mem = x.mem ∧
      SplitRegInv 3 4 true (j + 1) (d.apply (split7.delta dig))
        ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)) := by
  obtain ⟨h10_le, hL_le, hwtLe, hmaskLt, hbpEq, h2j, h3j, h4j⟩ := split_pow_bounds h hjlt
  have hp4 : d.powB = 4 ^ d.wt := by simpa only [↓reduceIte] using h.p4Eq
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  by_cases hlt : dig < 3
  · obtain ⟨hf1, hf2, hf3⟩ := fits_digit_acc (d := dig) (m := 2) hw h.aLt (by omega) (by decide)
      (h.p3Eq.symm ▸ h3j)
    wram_exec * [decode7BranchCode, hlt, h.t1_eq, h.p3, h.i0]
    rw [show split7.delta dig = ⟨0, 0, dig, 3, 0, 1⟩ by simp only [split7, hlt, ↓reduceIte]]
    refine ⟨rfl, splitRegInv_step h ?_ ?_ ?_ ?_ ?_ (fun _ => ?_) ?_ ?_ ?_ rfl
      (Or.inl ⟨rfl, rfl, hlt⟩) (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩ <;>
      wram_simp [h.wt, h.mask, h.q, h.p4 rfl, h.t1_eq, h.t2_eq, h.t3_eq,
        Nat.zero_mul, Nat.add_zero, Nat.mul_one]
  · obtain ⟨hf1, hf2, hf3⟩ := fits_digit_acc (d := dig - 3) (m := 3) hw h.bLt (by omega) (by decide)
      (hp4.symm ▸ h4j)
    wram_exec * [decode7BranchCode, hlt, h.t1_eq, h.wt, h.t3_eq, h.mask, h.bp, h.p4 rfl, h.q,
      h.t2_eq]
    rw [show split7.delta dig = ⟨1, 1, 0, 1, dig - 3, 4⟩ by simp only [split7, hlt, ↓reduceIte]]
    refine ⟨rfl, splitRegInv_step h ?_ ?_ ?_ ?_ ?_ (fun _ => ?_) ?_ ?_ ?_ rfl
      (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, show dig - 3 < 4 by omega⟩⟩)⟩ <;>
      wram_simp [h.i0, h.p3, h.t1_eq, h.t2_eq, h.t3_eq,
        Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_one]

private theorem exec_decode10BranchCode {f : RectCallFrame} {w j dig : ℕ} {d : SplitAcc}
    (hw : rectButterflyWidth f ≤ w) (hjlt : j < 10 * f.level) (hdig : dig < 10)
    (x : Data 48) (h : SplitRegInv 9 3 false j d x) (hxDig : x.regs rDig = dig) :
    ∃ z, ExecWithin w decode10BranchCode x z 9 ∧ z.mem = x.mem ∧
      SplitRegInv 9 3 false (j + 1) (d.apply (split10.delta dig))
        ((z.set rBitPow (d.bitPow + d.bitPow)).set rJ (j + 1)) := by
  obtain ⟨h10_le, hL_le, hwtLe, hmaskLt, hbpEq, h2j, h3j, _⟩ := split_pow_bounds h hjlt
  have hpB : d.powB = d.powA := by simpa only [Bool.false_eq_true, ↓reduceIte] using h.p4Eq
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  by_cases hlt : dig < 9
  · obtain ⟨hfa1, hfa2, hfa3⟩ := fits_digit_acc (m := 2) hw h.aLt (by omega : dig / 3 ≤ 2)
      (by decide) (h.p3Eq.symm ▸ h3j)
    obtain ⟨hfb1, hfb2, _⟩ := fits_digit_acc (m := 2) hw (hpB ▸ h.bLt) (by omega : dig % 3 ≤ 2)
      (by decide) (h.p3Eq.symm ▸ h3j)
    wram_exec * [decode10BranchCode, hlt, h.t1_eq, h.t2_eq, h.p3, h.i0, h.q]
    rw [show split10.delta dig = ⟨0, 0, dig / 3, 3, dig % 3, 3⟩ by
      simp only [split10, hlt, ↓reduceIte]]
    refine ⟨rfl, splitRegInv_step h ?_ ?_ ?_ ?_ ?_ nofun ?_ ?_ ?_ rfl
      (Or.inl ⟨rfl, rfl, show dig / 3 < 3 by omega⟩)
      (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, show dig % 3 < 3 by omega⟩⟩)⟩ <;>
      wram_simp [h.wt, h.mask, hpB, h.t1_eq, h.t2_eq, h.t3_eq, Nat.zero_mul, Nat.add_zero]
  · wram_exec * [decode10BranchCode, hlt, h.t1_eq, h.wt, h.t3_eq, h.mask, h.bp]
    rw [show split10.delta dig = ⟨1, 1, 0, 1, 0, 1⟩ by simp only [split10, hlt, ↓reduceIte]]
    refine ⟨rfl, splitRegInv_step h ?_ ?_ ?_ ?_ ?_ nofun ?_ ?_ ?_ rfl
      (Or.inr ⟨rfl, rfl, rfl⟩) (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩)⟩ <;>
      wram_simp [h.i0, h.q, h.p3, h.t1_eq, h.t2_eq, h.t3_eq,
        Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_one]

private theorem splitRegInv_init {t1 t2 : ℕ} {usePow4 : Bool} {s : Data 48}
    (hp4 : usePow4 = true → s.regs rPow4Acc = 1)
    (hwt : s.regs rWt = 0 := by wram_simp) (hmask : s.regs rMask = 0 := by wram_simp)
    (hbp : s.regs rBitPow = 1 := by wram_simp) (hi0 : s.regs rI0 = 0 := by wram_simp)
    (hq : s.regs rQ = 0 := by wram_simp) (hp3 : s.regs rPow3Acc = 1 := by wram_simp)
    (ht1 : s.regs rT1 = t1 := by wram_simp) (ht2 : s.regs rT2 = t2 := by wram_simp)
    (ht3 : s.regs rT3 = 1 := by wram_simp) :
    SplitRegInv t1 t2 usePow4 0 SplitAcc.init s :=
  ⟨hwt, hmask, hbp, hi0, hq, hp3, hp4, ht1, ht2, ht3,
   le_rfl, Nat.zero_lt_one, rfl, rfl, Nat.zero_lt_one, by cases usePow4 <;> rfl, Nat.zero_lt_one⟩

private theorem exec_decode7Code {f : RectCallFrame} {w idx : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x)
    (hidx : idx < 7 ^ (10 * f.level)) (hxI : x.regs rI = idx) :
    ∃ y, ExecWithin w decode7Code x y (16 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧
      y.regs rWt = (SplitAcc.decode split7 (10 * f.level) idx).wt ∧
      y.regs rMask = (SplitAcc.decode split7 (10 * f.level) idx).mask ∧
      y.regs rI0 = (SplitAcc.decode split7 (10 * f.level) idx).a ∧
      y.regs rQ = (SplitAcc.decode split7 (10 * f.level) idx).b := by
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold decode7Code decode7InitA decode7InitB
  wram_exec *
  wram_call (exec_decodeLoopCode hw split7 decode7BranchCode (by decide)
      (lt_of_lt_of_le hidx (pow_le_ten_pow_of_le (by decide) (by decide) le_rfl)) (by decide)
      (fun _ _ s _ hjlt hd hInv => exec_decode7BranchCode hw hjlt hd s hInv)
      _ (by wram_simp [hs.rL_eq]) (by wram_simp) (by wram_simp) (by wram_simp [split7])
      (splitRegInv_init fun _ => by wram_simp))
    with y hy
  exact ⟨by omega, hy⟩

theorem exec_decode10Code {f : RectCallFrame} {w idx : ℕ} (hw : rectButterflyWidth f ≤ w)
    (x : Data 48) (hs : HoldsSession f x)
    (hidx : idx < 10 ^ (10 * f.level)) (hxI : x.regs rI = idx) :
    ∃ y, ExecWithin w decode10Code x y (18 * (10 * f.level) + 18) ∧
      y.mem = x.mem ∧
      y.regs rWt = (SplitAcc.decode split10 (10 * f.level) idx).wt ∧
      y.regs rMask = (SplitAcc.decode split10 (10 * f.level) idx).mask ∧
      y.regs rI0 = (SplitAcc.decode split10 (10 * f.level) idx).a ∧
      y.regs rQ = (SplitAcc.decode split10 (10 * f.level) idx).b := by
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  unfold decode10Code decode10InitA decode10InitB
  wram_exec *
  wram_call (exec_decodeLoopCode hw split10 decode10BranchCode (by decide) hidx (by decide)
      (fun _ _ s _ hjlt hd hInv => exec_decode10BranchCode hw hjlt hd s hInv)
      _ (by wram_simp [hs.rL_eq]) (by wram_simp) (by wram_simp) (by wram_simp [split10])
      (splitRegInv_init nofun))
    with y hy
  exact ⟨by omega, hy⟩

/-! ### Shared packing/unpacking arithmetic fit helpers -/

theorem fits_mat_entry {f : RectCallFrame} {w ptr rows cols i j : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hptr : ptr + rows * cols ≤ widthEnv f)
    (hi : i < rows) (hj : j < cols) :
    i * cols + j < rows * cols ∧ Fits w (i * cols) ∧ Fits w (i * cols + j) ∧
    Fits w (ptr + (i * cols + j)) := by
  have hlt : i * cols + j < rows * cols := by stride_omega [hi, hj]
  exact ⟨hlt, fits_of_le_widthEnv hw (by omega), fits_of_le_widthEnv hw (by omega),
    fits_of_le_widthEnv hw (by omega)⟩

theorem fits_maskTbl_addr {f : RectCallFrame} {w mask : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hmask : mask < 2 ^ (10 * f.level)) :
    Fits w (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) := by
  have hsc_le := (le_widthEnv_basic f).1
  have h2le10 : 2 ^ (10 * f.level) ≤ 10 ^ (10 * f.level) :=
    pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  exact fits_of_le_widthEnv hw (by omega)

theorem maskTbl_read_eq {f : RectCallFrame} {mem : ℕ → ℕ} {wt mask : ℕ}
    (hpop : population (10 * f.level) mask = wt) (hwt : wt = f.level)
    (hmask : mask < 2 ^ (10 * f.level))
    (hmt : ∀ m < 2 ^ (10 * f.level), mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
      if population (10 * f.level) m = f.level then prefixCount (10 * f.level) f.level m
      else 2 ^ (10 * f.level)) :
    mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + mask) =
      prefixCount (10 * f.level) f.level mask := by
  simp only [hmt mask hmask, hpop, hwt, ↓reduceIte]

theorem packLookup_prefix_fits {f : RectCallFrame} {w mask wt pow3 idx0 : ℕ}
    (hw : rectButterflyWidth f ≤ w) (hwt : wt = f.level)
    (hp3 : pow3 = 3 ^ (10 * f.level - wt)) (hi0 : idx0 < pow3)
    (hmr : prefixCount (10 * f.level) f.level mask <
      Nat.sqrt ((10 * f.level).choose f.level) * Nat.sqrt ((10 * f.level).choose f.level)) :
    let s := Nat.sqrt ((10 * f.level).choose f.level)
    let p := 3 ^ (9 * f.level)
    let mr := prefixCount (10 * f.level) f.level mask
    s ≠ 0 ∧ Fits w (mr / s) ∧ Fits w (mr % s) ∧
    Fits w (mr / s * p) ∧ Fits w (mr % s * p) ∧
    Fits w (mr / s * p + idx0) ∧ Fits w (mr % s * p + idx0) := by
  intro s p mr
  have h10_le : 10 ^ (10 * f.level) ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have hp_le : p ≤ 10 ^ (10 * f.level) :=
    pow_le_ten_pow_of_le (by decide) (by decide) (by omega)
  have hi0_lt : idx0 < p := by rwa [hp3, show 10 * f.level - wt = 9 * f.level by omega] at hi0
  have hp_pos : 1 ≤ p := Nat.pow_pos (by decide)
  have hs_pos : 0 < s := Nat.sqrt_pos.mpr (Nat.choose_pos (by omega))
  have hsp_le : s * p ≤ 10 ^ (10 * f.level) :=
    (Cslib.Tensor.rectMMBlockSize_le_ten_pow f.level).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hu_le := (Nat.mul_le_mul_right p
    (Nat.div_lt_of_lt_mul (Nat.mul_comm s s ▸ hmr)).le).trans hsp_le
  have hv_le := (Nat.mul_le_mul_right p (Nat.mod_lt mr hs_pos).le).trans hsp_le
  have := Nat.le_mul_of_pos_right (mr / s) hp_pos
  have := Nat.le_mul_of_pos_right (mr % s) hp_pos
  dsimp only [s, p, mr] at *
  refine ⟨Nat.ne_of_gt hs_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fits_of_le_widthEnv hw (by omega)

/-! ### Phases 2–3: Left and right matrix packing -/

private theorem exec_packLookupCode {f : RectCallFrame} {w idx : ℕ} (useMod : Bool)
    (M : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level) (hs : HoldsSession f x)
    (hxWt : x.regs rWt = (SplitAcc.decode split7 (10 * f.level) idx).wt)
    (hxMask : x.regs rMask = (SplitAcc.decode split7 (10 * f.level) idx).mask)
    (hxI0 : x.regs rI0 = (SplitAcc.decode split7 (10 * f.level) idx).a)
    (hxQ : x.regs rQ = (SplitAcc.decode split7 (10 * f.level) idx).b)
    (hM : ∀ (pos : Fin f.n) (q : Fin f.d),
      x.mem (if useMod then f.rightPtr + q.val * f.n + pos.val
             else f.leftPtr + pos.val * f.d + q.val) = Signed.encode (M pos q))
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w (packLookupCode useMod) x y 20 ∧
      y.mem = x.mem ∧
      y.regs rVal = Signed.encode
        (BandDigits.bandValue (10 * f.level) f.level f.n 0 useMod (matOfFin M) idx) := by
  set d := SplitAcc.decode split7 (10 * f.level) idx
  set mr := prefixCount (10 * f.level) f.level d.mask
  set s := Nat.sqrt ((10 * f.level).choose f.level)
  have hdecP := decode_split7_eq_parts (10 * f.level) idx
  simp only at hdecP
  have hnd : f.n * f.d ≤ rectButterflySpace f.n f.level := by
    have h1 := Nat.mul_le_mul_left f.n hd
    have h2 : 3 * (f.n * 4 ^ f.level) = 3 * f.n * 4 ^ f.level := by ring
    wram_omega [h1, h2]
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hfmta := fits_maskTbl_addr hw hdecP.2.2.2.2.1
  rw [bandValue_eq_of_decode_split7]
  dsimp only [matOfFin]
  unfold packLookupCode
  by_cases hwt : d.wt = f.level
  · have hmt_eq : x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + d.mask) = mr :=
      maskTbl_read_eq hdecP.2.2.2.1.symm hwt hdecP.2.2.2.2.1 hmt
    wram_exec * [hxWt, hxMask, hs.args.rLevel_eq, hs.rMaskTbl_eq, hmt_eq, hs.rS2_eq]
    · have hmr : mr < s * s := hc
      clear hc
      obtain ⟨hs_ne0, hfdiv, hfmod, hfup, hfvp, hfi, hfj⟩ :=
        packLookup_prefix_fits hw hwt hdecP.2.2.2.2.2.2.1 hdecP.2.2.2.2.2.2.2.1 hmr
      have hptrL : f.leftPtr + f.n * f.d ≤ widthEnv f := by wram_omega [hnd]
      have hptrR : f.rightPtr + f.d * f.n ≤ widthEnv f :=
        Nat.mul_comm f.n f.d ▸ (by wram_omega [hnd] : f.rightPtr + f.n * f.d ≤ widthEnv f)
      cases useMod <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at hM ⊢ <;>
      · wram_exec * [hs.rS_eq, hs_ne0, hs.rPow3_eq, hxI0, hxQ, hs.args.rN_eq, hs.args.rD_eq,
          hs.args.rLeftPtr_eq, hs.args.rRightPtr_eq]
        · rename_i hpos
          exact ⟨rfl, by simp [Data.set_regs, hM ⟨_, hpos⟩ ⟨_, hc⟩, d, mr, s, hwt, hmr, hpos, hc]⟩
        · rename_i hpos
          exact ⟨rfl, by simp [Data.set_regs, Signed.encode, d, mr, s, hwt, hmr, hpos, hc]⟩
        · exact ⟨rfl, by simp [Data.set_regs, Signed.encode, d, mr, s, hwt, hmr, hc]⟩
    · exact ⟨rfl, by simp [Data.set_regs, Signed.encode, d, mr, hwt, hc]⟩
  · wram_exec * [hxWt, hs.args.rLevel_eq, hwt]
    exact ⟨rfl, by simp [Data.set_regs, Signed.encode, d, hwt]⟩

private theorem exec_packPhase_loop {f : RectCallFrame} {w : ℕ} (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level) (useMod : Bool) (bufReg : Fin 48) (bufBase : ℕ) (bufBlk : Block)
    (M : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hs : HoldsSession f x)
    (hbufReg : x.regs bufReg = bufBase) (hbufPres : 9 ≤ bufReg.val ∧ bufReg.val ≤ 26)
    (hpres : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 26 →
      (ram[ ⟪decode7Code⟫; ⟪packLookupCode useMod⟫;
        rAddr ← bufReg + rI; *rAddr ← rVal; rT3 ← #1; rI ← rI + rT3 ] :
        Code .standard 48).Preserves r)
    (hbufMem : ∀ idx < 10 ^ (10 * f.level), bufBase + idx ∈ bufBlk.footprint)
    (hbufRange : bufBase + 10 ^ (10 * f.level) ≤ widthEnv f)
    (hdisjM : ∀ (pos : Fin f.n) (q : Fin f.d),
      (if useMod then f.rightPtr + q.val * f.n + pos.val
       else f.leftPtr + pos.val * f.d + q.val) ∉ bufBlk.footprint)
    (hdisjMT : ∀ m < 2 ^ (10 * f.level),
      f.scratchPtr + 3 * 10 ^ (10 * f.level) + m ∉ bufBlk.footprint)
    (hM : ∀ (pos : Fin f.n) (q : Fin f.d),
      x.mem (if useMod then f.rightPtr + q.val * f.n + pos.val
             else f.leftPtr + pos.val * f.d + q.val) = Signed.encode (M pos q))
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w
        ram[ rI ← #0;
          while rI < rPow7 do [
            ⟪decode7Code⟫;
            ⟪packLookupCode useMod⟫;
            rAddr ← bufReg + rI;
            *rAddr ← rVal;
            rT3 ← #1;
            rI ← rI + rT3 ] ] x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies bufBlk.footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level), y.mem (bufBase + idx) = Signed.encode
        (BandDigits.bandValue (10 * f.level) f.level f.n 0 useMod (matOfFin M) idx) := by
  set L := 10 * f.level
  let body : Code .standard 48 := ram[ ⟪decode7Code⟫; ⟪packLookupCode useMod⟫;
    rAddr ← bufReg + rI; *rAddr ← rVal; rT3 ← #1; rI ← rI + rT3 ]
  have h10_le : 10 ^ L ≤ widthEnv f := (le_widthEnv_basic f).2.2
  have h7le10 : 7 ^ L ≤ 10 ^ L := pow_le_ten_pow_of_le (by decide) (by decide) le_rfl
  have hfitW : Fits w (16 * widthEnv f) := fits_of_le_widthEnv hw le_rfl
  have hpresPow7 : body.Preserves rPow7 := hpres rPow7 (by decide) (by decide)
  have hpresSub : ∀ r : Fin 48, 9 ≤ r.val → r.val ≤ 27 →
      (ram[⟪decode7Code⟫; ⟪packLookupCode useMod⟫] : Code .standard 48).Preserves r := by
    cases useMod <;> decide
  have hssOf (v) (m) : HoldsSession f (Data.havoc body (x.set rI 0) v m) :=
    holdsSession_of_eq hs fun r hr1 hr2 =>
      (Data.havoc_regs_of_preserves (hpres r hr1 hr2) ..).trans
        (Data.set_regs_of_ne (fun h => absurd (h ▸ hr2) (by decide)) _)
  wram_exec *
  wram_loop_count (fun idx st => Modifies bufBlk.footprint x.mem st.mem ∧
      ∀ j < idx, st.mem (bufBase + j) =
        Signed.encode (BandDigits.bandValue L f.level f.n 0 useMod (matOfFin M) j))
    limit (7 ^ L) cost (16 * L + 42) [hs.rPow7_eq, hpresPow7, Nat.zero_le, Modifies.refl]
  · intro idx hidxlt v m hI ⟨hmod, hbuf⟩
    have hss := hssOf v m
    dsimp only [body] at hss
    wram_call (exec_decode7Code hw _ hss hidxlt hI)
      framed with v1 m1 ⟨hm1, hWt, hMask, hI0, hQ⟩
    wram_call (exec_packLookupCode (idx := idx) useMod M _ hw hd (by regs_frame) ..) framed
      [hm1, hWt, hMask, hI0, hQ] with v2 m2 ⟨hm2, hVal⟩
    · have hpres2 (r : Fin 48) (h1 : 9 ≤ r.val) (h2 : r.val ≤ 27) :
          (Data.havoc (packLookupCode useMod) (Data.havoc decode7Code
            (Data.havoc body (x.set rI 0) v m) v1 m) v2 m2).regs r =
            (Data.havoc body (x.set rI 0) v m).regs r :=
        (Data.havoc_regs_of_preserves (hpresSub r h1 h2).2 ..).trans
          (Data.havoc_regs_of_preserves (hpresSub r h1 h2).1 ..)
      have hI2 := (hpres2 rI (by decide) (by decide)).trans hI
      have hbufR := (hpres2 bufReg hbufPres.1 (by omega)).trans <|
        (Data.havoc_regs_of_preserves (hpres bufReg hbufPres.1 hbufPres.2) ..).trans <|
          (Data.set_regs_of_ne (fun h => absurd (h ▸ hbufPres.2) (by decide)) _).trans hbufReg
      dsimp only [body] at hI2 hbufR
      wram_exec * [hI2, hbufR, hVal]
      refine ⟨by wram_simp, fun a ha => ?_, fun j hj => ?_⟩
      · have hne : a ≠ bufBase + idx :=
          fun heq => ha (heq ▸ hbufMem idx (lt_of_lt_of_le hidxlt h7le10))
        wram_simp [hne, hm2, hm1, hmod a ha]
      · rcases eq_or_ne j idx with rfl | hne
        · wram_simp [L]
        · wram_simp [show bufBase + j ≠ bufBase + idx by omega, hm2, hm1, hbuf j (by omega)]
    · exact fun pos q => (hmod _ (hdisjM pos q)).trans (hM pos q)
    · exact fun m' hm' => (hmod _ (hdisjMT m' hm')).trans (hmt m' hm')
  · intro v m _ ⟨hmod, hbuf⟩
    have h1 := (Nat.mul_le_mul h7le10 (show 16 * L + 42 + 2 ≤ 60 * (L + 1) by omega)).trans_eq
      (by ring : 10 ^ L * (60 * (L + 1)) = 60 * (L + 1) * 10 ^ L)
    exact ⟨by omega, hssOf v m, hmod, hbuf⟩

private theorem pack_buf_props (f : RectCallFrame) (base : ℕ)
    (hle : base + 10 ^ (10 * f.level) ≤ f.scratchPtr + 3 * 10 ^ (10 * f.level)) :
    (∀ idx < 10 ^ (10 * f.level),
      base + idx ∈ (Block.mk base (10 ^ (10 * f.level))).footprint) ∧
    base + 10 ^ (10 * f.level) ≤ widthEnv f ∧
    (∀ m < 2 ^ (10 * f.level),
      f.scratchPtr + 3 * 10 ^ (10 * f.level) + m ∉
        (Block.mk base (10 ^ (10 * f.level))).footprint) :=
  have := (le_widthEnv_basic f).1
  ⟨fun idx hidx => Block.mem_footprint.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hidx _⟩,
   by omega, fun _ _ => Block.notMem_footprint (Or.inr (by omega))⟩

theorem exec_phase2PackLeftCode {f : RectCallFrame} {w : ℕ}
    (X : Fin f.n → Fin f.d → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjLeft : Disjoint (Block.mk f.leftPtr (f.n * f.d)).footprint (scratchBlock f).footprint)
    (hX : ∀ i q, x.mem (f.leftPtr + i.val * f.d + q.val) = Signed.encode (X i q))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w phase2PackLeftCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf0Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + idx) = Signed.encode
          (BandDigits.bandValue (10 * f.level) f.level f.n 0 false (matOfFin X) idx) :=
  let p := pack_buf_props f f.scratchPtr (by omega)
  exec_packPhase_loop hw hd false rBuf0 f.scratchPtr (buf0Block f) X x hs
    hs.rBuf0_eq ⟨by decide, by decide⟩ (by decide) p.1 p.2.1
    (fun _ _ hm => Finset.disjoint_left.mp hdisjLeft mat_idx_mem_footprint
      ((buf_subset_scratch f).1 hm)) p.2.2 hX hmt

theorem exec_phase3PackRightCode {f : RectCallFrame} {w : ℕ}
    (Y : Fin f.d → Fin f.n → ℤ) (x : Data 48) (hw : rectButterflyWidth f ≤ w)
    (hd : f.d ≤ 4 ^ f.level)
    (hdisjRight : Disjoint (Block.mk f.rightPtr (f.d * f.n)).footprint (scratchBlock f).footprint)
    (hY : ∀ q j, x.mem (f.rightPtr + q.val * f.n + j.val) = Signed.encode (Y q j))
    (hs : HoldsSession f x)
    (hmt : ∀ m < 2 ^ (10 * f.level),
      x.mem (f.scratchPtr + 3 * 10 ^ (10 * f.level) + m) =
        if population (10 * f.level) m = f.level then
          prefixCount (10 * f.level) f.level m
        else 2 ^ (10 * f.level)) :
    ∃ y, ExecWithin w phase3PackRightCode x y
        (60 * (10 * f.level + 1) * 10 ^ (10 * f.level) + 20) ∧
      HoldsSession f y ∧ Modifies (buf2Block f).footprint x.mem y.mem ∧
      ∀ idx < 7 ^ (10 * f.level),
        y.mem (f.scratchPtr + 2 * 10 ^ (10 * f.level) + idx) =
          Signed.encode (BandDigits.bandValue (10 * f.level) f.level f.n 0 true
            (matOfFin fun j q => Y q j) idx) :=
  let p := pack_buf_props f (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (by omega)
  exec_packPhase_loop hw hd true rBuf2 (f.scratchPtr + 2 * 10 ^ (10 * f.level)) (buf2Block f)
    (fun j q => Y q j) x hs hs.rBuf2_eq ⟨by decide, by decide⟩ (by decide) p.1 p.2.1
    (fun _ _ hm => Finset.disjoint_left.mp hdisjRight mat_idx_mem_footprint
      ((buf_subset_scratch f).2.2.1 hm)) p.2.2 (fun j q => hY q j) hmt

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly.Internal
