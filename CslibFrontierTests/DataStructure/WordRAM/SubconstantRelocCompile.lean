/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RelocCompile
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Native Word-RAM Tests for `RelocCompile`

Verifies stub-rejecting parameter-free (`¬ReadsWidth`) native `ExecWithin 64` execution for
`emitRelocGenProg` on fixed `relocEnv4` (`⟨64, 5, 4, 4, 0, 16⟩`) and 4-slot partial function
`[2, 1, 4, 0]` combining a 2-cycle `(0, 1)` and a DAG edge `3 → 2` (including `x.mem = s₀.mem`,
input linking to `relocTarget4`, `y.mem` linking to `Memory.spec`, `x.mem 50 = 42`, `y.mem 50 = 42`,
`y.mem ≠ x.mem`, and `y ≠ x`), and tests `emitRelocPure` on `[2, 1, 1, 0]` with fan-out from `0`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRelocCompile

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Succinct
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private def relocMemInit : ℕ → ℕ := fun a => if a = 50 then 42 else 0

@[expose] def relocTarget4 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 4
  | _ => 0

private abbrev relocEnv4 : RelocEmitEnv := ⟨64, 5, 4, 4, 0, 16⟩

private def relocMem0 : ℕ → ℕ :=
  writeBitsAt 5 8 4 64 (writeBitsAt 5 4 4 64 (writeBitsAt 5 0 4 64 relocMemInit 2) 1) 4

private theorem relocState0_wf : Memory.WellFormed 64 ⟨relocMem0, 60⟩ where
  frontier_fits := by decide
  mem_fits a := by
    dsimp only [relocMem0]
    exact writeBitsAt_lt_two_pow (k := 4) (w := 64) (by decide)
      (writeBitsAt_lt_two_pow (k := 4) (w := 64) (by decide)
        (writeBitsAt_lt_two_pow (k := 4) (w := 64) (by decide) (fun x => by
          unfold relocMemInit
          split_ifs <;> decide) 2) 1) 4 a

private theorem relocValid4 : relocEnv4.Valid 96 60 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem evalRelocOps_zero (n' k idx : ℕ) (st : (ℕ → ℕ) × ℕ) :
    evalRelocOps n' (fun _ => 0) k idx st = st := by
  induction k generalizing idx st with
  | zero => rfl
  | succ k ih =>
    dsimp only [evalRelocOps, decodeRelocOp, evalRelocStep]
    simp only [Nat.zero_mod, Nat.zero_div, ↓reduceIte]
    rw [show Function.update st.1 0 (st.1 0) = st.1 from by
      ext i
      by_cases h : i = 0 <;> simp [h]]
    exact ih _ _

private theorem readBitsAt_relocMemInit {off k : ℕ} (hoff : off < 2800) :
    readBitsAt 5 off k 64 relocMemInit = 0 := by
  have h1 : relocMemInit (5 + off / 64) = 0 := by
    dsimp only [relocMemInit]
    split_ifs <;> omega
  have h2 : relocMemInit (5 + off / 64 + 1) = 0 := by
    dsimp only [relocMemInit]
    split_ifs <;> omega
  dsimp only [readBitsAt, readBitSlice]
  rw [h1, h2]
  simp only [Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

private theorem readBitsAt_relocMem0_out_zero {t : ℕ} (ht : t < 8) :
    readBitsAt 5 (16 + t * 10) 10 64 relocMem0 = 0 := by
  dsimp only [relocMem0]
  rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega)),
    readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by omega))]
  exact readBitsAt_relocMemInit (by omega)

private theorem relocTarget4_dom : ∀ dst < 4, relocTarget4 dst ≤ 4 := fun dst hdst => by
  interval_cases dst <;> decide

private theorem relocMem0_50 : relocMem0 50 = 42 := by
  dsimp only [relocMem0]
  rw [writeBitsAt_outside (totalBits := 96) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 96) (by decide) (by decide) _ _ (by decide),
    writeBitsAt_outside (totalBits := 96) (by decide) (by decide) _ _ (by decide)]
  decide

private theorem not_mem_reloc_slice_50 : (50 : ℕ) ∉ Set.Ico 5 (5 + packedWords 96 1 64) :=
  fun h => by
    rw [Set.mem_Ico] at h
    unfold packedWords at h
    omega

private theorem relocMem_ne_relocMem0 {ym : ℕ → ℕ}
    (hcongr : (evalRelocOps 4 (fun t => readBitsAt 5 (16 + t * 10) 10 64 ym)
      (emitRelocPure 4 relocTarget4).1 0 (id, 0)).1 0 =
      (evalRelocOps 4 (emitRelocPure 4 relocTarget4).2
        (emitRelocPure 4 relocTarget4).1 0 (id, 0)).1 0)
    (hle : (emitRelocPure 4 relocTarget4).1 ≤ 8) : ym ≠ relocMem0 := fun hmeq => by
  have hleft : (evalRelocOps 4 (fun t => readBitsAt 5 (16 + t * 10) 10 64 ym)
      (emitRelocPure 4 relocTarget4).1 0 (id, 0)).1 0 = 0 := by
    rw [evalRelocOps_congr_code _ 0 _ fun t ht => by
      simpa only [Nat.zero_add, hmeq] using readBitsAt_relocMem0_out_zero (ht.trans_le hle),
      evalRelocOps_zero]
    rfl
  have hright : (evalRelocOps 4 (fun t => readBitsAt 5 (16 + t * 10) 10 64 ym)
      (emitRelocPure 4 relocTarget4).1 0 (id, 0)).1 0 = 1 := by
    rw [hcongr]
    exact emitRelocPure_spec relocTarget4_dom id 0 0 (by decide) (by decide)
  omega

private theorem relocMem0_buf (dst : ℕ) (hdst : dst < 4) :
    readBitsAt 5 (0 + dst * 4) 4 64 relocMem0 = relocTarget4 dst := by
  dsimp only [relocMem0]
  interval_cases dst
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide))]
    exact readBitsAt_writeBitsAt_self 5 0 4 64 relocMemInit (by decide)
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide))]
    exact readBitsAt_writeBitsAt_self 5 4 4 64 _ (by decide)
  · exact readBitsAt_writeBitsAt_self 5 8 4 64 _ (by decide)
  · rw [readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)),
      readBitsAt_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide))]
    exact readBitsAt_relocMemInit (by decide)

/-- Native `ExecWithin 64` (`¬ReadsWidth`) execution of `emitRelocGenProg` compiling a mixed
2-cycle `(0, 1)` + DAG edge `3 → 2` on fixed `e := ⟨64, 5, 4, 4, 0, 16⟩` (`n' = 4`), verifying
input encoding to `relocTarget4`, `x.mem = s₀.mem`, `y.mem` matching `Memory.spec`'s output on
`emitRelocGenProg e`, output op decoding via `evalRelocOps`, sentinels `x.mem 50 = 42` and
`y.mem 50 = 42`, `y.mem ≠ x.mem`, and `y ≠ x`. -/
theorem test_native_relocCompile :
    let e : RelocEmitEnv := ⟨64, 5, 4, 4, 0, 16⟩
    ∃ (s₀ : Memory.State) (r C : ℕ) (frontier : Fin r)
      (src : Fin 6 → Fin r) (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode e ∧ memoryState frontier x = s₀ ∧
      x.mem = s₀.mem ∧
      (∀ dst < 4, readBitsAt e.streamBase (e.bufOff + dst * 4) 4 64 x.mem = relocTarget4 dst) ∧
      ExecWithin 64 c x y (C * (memoryCost (emitRelocGenProg e) s₀ + 1)) ∧
      y.mem = ((Memory.spec 64).clientState s₀ (emitRelocGenProg e)).mem ∧
      (let out := emitRelocPure 4 relocTarget4
       let code (t : ℕ) := readBitsAt e.streamBase (e.outOff + t * 10) 10 64 y.mem
       out.1 ≤ 8 ∧
       (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ),
         (evalRelocOps 4 code out.1 0 (slots₀, reg₀)).1 0 = slots₀ 1 ∧
         (evalRelocOps 4 code out.1 0 (slots₀, reg₀)).1 1 = slots₀ 0 ∧
         (evalRelocOps 4 code out.1 0 (slots₀, reg₀)).1 2 = slots₀ 3 ∧
         (evalRelocOps 4 code out.1 0 (slots₀, reg₀)).1 3 = slots₀ 3)) ∧
      x.mem 50 = 42 ∧ y.mem 50 = 42 ∧ y.mem ≠ x.mem ∧ y ≠ x := by
  have hft := emitRelocGenProg_framedTriple (e := relocEnv4) (target := relocTarget4)
    relocValid4 relocState0_wf relocMem0_buf relocTarget4_dom
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_emitRelocGen.toRealizes
  obtain ⟨x, y, _, hsrc, hms, hex, hm, _⟩ := hrun 64 relocEnv4 ⟨relocMem0, 60⟩
    (fun i => by fin_cases i <;> decide) relocState0_wf
    ⟨96, relocTarget4, rfl, relocValid4, relocState0_wf, relocMem0_buf, relocTarget4_dom⟩
    hft.validHistory
  have hxmem : x.mem = (⟨relocMem0, 60⟩ : Memory.State).mem := congrArg Memory.State.mem hms
  have hxbuf : ∀ dst < 4,
      readBitsAt relocEnv4.streamBase (relocEnv4.bufOff + dst * 4) 4 64 x.mem =
        relocTarget4 dst := by
    intro dst hdst
    simpa only [hxmem] using relocMem0_buf dst hdst
  have hmy : y.mem = ((Memory.spec 64).clientState ⟨relocMem0, 60⟩
      (emitRelocGenProg relocEnv4)).mem := congrArg Memory.State.mem hm
  have ⟨hres, _, hle, _, _, hcode, _⟩ := hft.post
  have hcongr (slots₀ : ℕ → ℕ) (reg₀ : ℕ) :
      evalRelocOps 4 (fun t => readBitsAt 5 (16 + t * 10) 10 64 y.mem)
        (emitRelocPure 4 relocTarget4).1 0 (slots₀, reg₀) =
      evalRelocOps 4 (emitRelocPure 4 relocTarget4).2
        (emitRelocPure 4 relocTarget4).1 0 (slots₀, reg₀) :=
    evalRelocOps_congr_code _ 0 _ fun t ht => by
      simpa only [Nat.zero_add, hmy] using hcode t (hres ▸ ht)
  have hmn : y.mem ≠ x.mem := fun heq =>
    relocMem_ne_relocMem0 (congrArg (fun p => p.1 0) (hcongr id 0)) (hres ▸ hle)
      (heq.trans hxmem)
  exact ⟨⟨relocMem0, 60⟩, r, C, frontier, src, c, x, y, hnw, hsrc, hms, hxmem, hxbuf, hex, hmy,
    ⟨hres ▸ hle, fun slots₀ reg₀ => by
      rw [hcongr]
      exact ⟨emitRelocPure_spec relocTarget4_dom slots₀ reg₀ 0 (by decide) (by decide),
        emitRelocPure_spec relocTarget4_dom slots₀ reg₀ 1 (by decide) (by decide),
        emitRelocPure_spec relocTarget4_dom slots₀ reg₀ 2 (by decide) (by decide),
        emitRelocPure_spec_zero relocTarget4_dom slots₀ reg₀ 3 rfl⟩⟩,
    (congrFun hxmem 50).trans relocMem0_50,
    (congrFun hmy 50).trans ((hft.modifies.2 50 (by decide) not_mem_reloc_slice_50).trans
      relocMem0_50),
    hmn, fun heq => hmn (congrArg Data.mem heq)⟩

/-- Non-injective partial function with fan-out at indices `1` and `2`. -/
@[expose] def relocFanout4 : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | _ => 0

/-- Concrete witness that `emitRelocPure` works on non-injective partial functions (`relocFanout4`
has fan-out `relocFanout4 1 = relocFanout4 2 = 1`). -/
theorem test_emitRelocPure_nonInj (slots : ℕ → ℕ) (initReg : ℕ) :
    let out := emitRelocPure 4 relocFanout4
    out.1 ≤ 8 ∧
    (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 0 = slots 1 ∧
    (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 1 = slots 0 ∧
    (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 2 = slots 0 ∧
    (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 3 = slots 3 ∧
    (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 5 = slots 5 ∧
    relocFanout4 1 = relocFanout4 2 := by
  have hdom : ∀ dst < 4, relocFanout4 dst ≤ 4 := fun dst hdst => by interval_cases dst <;> decide
  exact ⟨emitRelocPure_len_le,
    emitRelocPure_spec hdom slots initReg 0 (by decide) (by decide),
    emitRelocPure_spec hdom slots initReg 1 (by decide) (by decide),
    emitRelocPure_spec hdom slots initReg 2 (by decide) (by decide),
    emitRelocPure_spec_zero hdom slots initReg 3 rfl,
    emitRelocPure_frame hdom slots initReg (by decide : 4 ≤ 5), rfl⟩

example (slots : ℕ → ℕ) (initReg : ℕ) :
    let target := fun d => if d = 5 then 1 else relocFanout4 d
    let out := emitRelocPure 4 target
    target 5 ≠ 0 ∧
      (evalRelocOps 4 out.2 out.1 0 (slots, initReg)).1 5 = slots 5 ∧
      (emitRelocPure 2 (fun _ => 0)).1 = 0 := by
  have hdom : ∀ dst < 4, (fun d => if d = 5 then 1 else relocFanout4 d) dst ≤ 4 :=
    fun dst hdst => by dsimp only; split_ifs <;> first | omega | (interval_cases dst <;> decide)
  exact ⟨by decide, emitRelocPure_frame hdom slots initReg (by decide : 4 ≤ 5), rfl⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRelocCompile

end
