/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `DoubleTabEvalProg`

Tests the bitstream-backed double-tabulation evaluator (`DoubleTabEvalProg`) toward `#5349`
([LiLiangYuZhou2024], Sections 5.1 and 5.4) via plain `public import`:

* behavioral `evalDoubleTabGenProg_framedTriple`, `extractDoubleTabSeed_eq_doubleTabBitsEquiv`, and
  `extractDoubleTabSeed_congr` checks at `w = 16` with non-zero cross-word bitstream offset
  `seedBitOff = 13`, verifying exact non-zero `doubleTabHash` outputs (`8` for `c = 2, d = 2,
  b = 2, M = 4` with cross-word `T₂` lookup, and `8320` for `c = 0, d = 1, b = 2, M = 16` at full
  word width `M = w`), `d = 0` and `M = 0` boundaries, read-only state preservation, and cost
  bounds;
* shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) execution via
  `realizesBounded_evalDoubleTabGen` and `KickTreeTestSupport.runNativeShared`, running ONE
  compiled `Code .exact r` on both concrete non-zero instances with explicit `mkTestData` initial
  states, `clientState`, `clientResult`, and sentinel checks in the exported theorem type.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantDoubleTabEval

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Concrete 16-bit memory layout with sentinels at `0` (`555`) and `8` (`999`), and bitstream
words at `[1, 8)` encoding a cross-word `(c = 2, d = 2, b = 2, M = 4)` seed starting at bit `13`
so that `doubleTabHash` on key `11` evaluates to `8` (`T₂ 0 0 = 14` crossing words `3`/`4`,
`T₂ 1 2 = 6`, `14 ^^^ 6 = 8`) and the `(c = 0, d = 1, b = 2, M = 16)` full-word hash evaluates to
`8320` (crossing words `1`/`2`). -/
@[expose] def sampleMem (a : ℕ) : ℕ :=
  if a = 0 then 555
  else if a = 2 then 1040
  else if a = 3 then 50696
  else if a = 4 then 1
  else if a = 5 then 192
  else if a = 8 then 999
  else 0

/-- Behavioral checks for `extractDoubleTabSeed_eq_doubleTabBitsEquiv`,
`extractDoubleTabSeed_congr`, and `evalDoubleTabGenProg_framedTriple` at `w = 16`:
non-zero cross-word `(c = 2, d = 2, b = 2, M = 4)` hash (`8`), `c = 0` full-word `M = w = 16`
cross-word hash (`8320`), plus `d = 0` and `M = 0` boundaries. -/
theorem test_doubleTab_eval_cross_word_and_boundaries :
    let s : Memory.State := ⟨sampleMem, 9⟩
    let mMut : ℕ → ℕ := fun a => if a = 0 then 1234 else if a = 8 then 4321 else sampleMem a
    let dp₁ : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let dp₂ : DoubleTabEvalParams := ⟨16, 1, 13, 0, 1, 2, 16⟩
    let dpD0 : DoubleTabEvalParams := ⟨16, 1, 13, 2, 0, 2, 4⟩
    let dpM0 : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 0⟩
    let θ₁ := extractDoubleTabSeed 1 13 2 2 2 4 16 sampleMem
    let θ₂ := extractDoubleTabSeed 1 13 0 1 2 16 16 sampleMem
    θ₁ = doubleTabBitsEquiv 2 2 2 4 (extractBits 1 13 (2 * 2 * 2 ^ 2 * 2 + 2 * 2 ^ 2 * 4) 16
      sampleMem) ∧
    extractDoubleTabSeed 1 13 2 2 2 4 16 mMut = θ₁ ∧
    memoryCost (evalDoubleTabGenProg (dp₁, 11)) s ≤ 12 ∧
    (Memory.spec 0).clientState s (evalDoubleTabGenProg (dp₁, 11)) = s ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dp₁, 11)) =
      (doubleTabHash 2 2 2 16 4 θ₁.1 θ₁.2 ⟨11, by decide⟩).val ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dp₁, 11)) = 8 ∧
    memoryCost (evalDoubleTabGenProg (dp₂, 0)) s ≤ 2 ∧
    (Memory.spec 0).clientState s (evalDoubleTabGenProg (dp₂, 0)) = s ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dp₂, 0)) =
      (doubleTabHash 0 1 2 16 16 θ₂.1 θ₂.2 ⟨0, by decide⟩).val ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dp₂, 0)) = 8320 ∧
    memoryCost (evalDoubleTabGenProg (dpD0, 11)) s = 0 ∧
    (Memory.spec 0).clientState s (evalDoubleTabGenProg (dpD0, 11)) = s ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dpD0, 11)) = 0 ∧
    memoryCost (evalDoubleTabGenProg (dpM0, 11)) s ≤ 12 ∧
    (Memory.spec 0).clientState s (evalDoubleTabGenProg (dpM0, 11)) = s ∧
    (Memory.spec 0).clientResult s (evalDoubleTabGenProg (dpM0, 11)) = 0 := by
  intro s mMut dp₁ dp₂ dpD0 dpM0 θ₁ θ₂
  have hfr77 : 1 + packedWords 77 1 16 ≤ s.frontier := by
    change 1 + packedWords 77 1 16 ≤ 9
    decide
  have hft₁ := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dp₁) (z := ⟨11, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  have hft₂ := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dp₂) (z := ⟨0, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  have hftD0 := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dpD0) (z := ⟨11, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  have hftM0 := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dpM0) (z := ⟨11, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  obtain ⟨_, hc₁, _, hr₁, hs₁⟩ := framedTriple_iff.mp hft₁
  obtain ⟨_, hc₂, _, hr₂, hs₂⟩ := framedTriple_iff.mp hft₂
  obtain ⟨_, hcD0, _, hrD0, hsD0⟩ := framedTriple_iff.mp hftD0
  obtain ⟨_, hcM0, _, hrM0, hsM0⟩ := framedTriple_iff.mp hftM0
  rw [clientResult_width] at hr₁ hr₂ hrD0 hrM0
  rw [clientState_width] at hs₁ hs₂ hsD0 hsM0
  dsimp only [dp₁, dp₂, dpD0, dpM0, s] at hr₁ hr₂ hrD0 hrM0
  have hcost₁ : memoryCost (evalDoubleTabGenProg (dp₁, 11)) s ≤ 12 :=
    (memoryCost_eq_totalCost 16 _ s).symm ▸ hc₁
  have hcost₂ : memoryCost (evalDoubleTabGenProg (dp₂, 0)) s ≤ 2 :=
    (memoryCost_eq_totalCost 16 _ s).symm ▸ hc₂
  have hcostD0 : memoryCost (evalDoubleTabGenProg (dpD0, 11)) s = 0 :=
    Nat.eq_zero_of_le_zero ((memoryCost_eq_totalCost 16 _ s).symm ▸ hcD0)
  have hcostM0 : memoryCost (evalDoubleTabGenProg (dpM0, 11)) s ≤ 12 :=
    (memoryCost_eq_totalCost 16 _ s).symm ▸ hcM0
  have hval₁ : (doubleTabHash 2 2 2 16 4 θ₁.1 θ₁.2 ⟨11, by decide⟩).val = 8 := by
    have h0 : (simpleTabTuple θ₁.1 (charDigits 2 2 (U := 16) ⟨11, by decide⟩) 0).val = 0 := by
      unfold simpleTabTuple simpleTabEval
      rw [Fin.sum_univ_two, BitString.val_equivFin_add, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      dsimp only [θ₁, extractDoubleTabSeed, charDigits]
      decide
    have h1 : (simpleTabTuple θ₁.1 (charDigits 2 2 (U := 16) ⟨11, by decide⟩) 1).val = 2 := by
      unfold simpleTabTuple simpleTabEval
      rw [Fin.sum_univ_two, BitString.val_equivFin_add, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      dsimp only [θ₁, extractDoubleTabSeed, charDigits]
      decide
    unfold doubleTabHash simpleTabEval
    rw [Fin.sum_univ_two, BitString.val_equivFin_add, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    dsimp only [θ₁, extractDoubleTabSeed] at h0 h1 ⊢
    rw [h0, h1]
    decide
  have hval₂ : (doubleTabHash 0 1 2 16 16 θ₂.1 θ₂.2 ⟨0, by decide⟩).val = 8320 := by
    have h0 : (simpleTabTuple θ₂.1 (charDigits 0 2 (U := 16) ⟨0, by decide⟩) 0).val = 0 := by
      unfold simpleTabTuple simpleTabEval
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      exact BitString.val_equivFin_false 2
    unfold doubleTabHash simpleTabEval
    rw [Fin.sum_univ_one, Equiv.apply_symm_apply]
    dsimp only [θ₂, extractDoubleTabSeed] at h0 ⊢
    rw [h0]
    decide
  have hvalD0 : (doubleTabHash 2 0 2 16 4 (extractDoubleTabSeed 1 13 2 0 2 4 16 sampleMem).1
      (extractDoubleTabSeed 1 13 2 0 2 4 16 sampleMem).2 ⟨11, by decide⟩).val = 0 := by
    unfold doubleTabHash simpleTabEval
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact BitString.val_equivFin_false 4
  have hvalM0 : (doubleTabHash 2 2 2 16 0 (extractDoubleTabSeed 1 13 2 2 2 0 16 sampleMem).1
      (extractDoubleTabSeed 1 13 2 2 2 0 16 sampleMem).2 ⟨11, by decide⟩).val = 0 := by
    have hlt := (doubleTabHash 2 2 2 16 0 (extractDoubleTabSeed 1 13 2 2 2 0 16 sampleMem).1
      (extractDoubleTabSeed 1 13 2 2 2 0 16 sampleMem).2 ⟨11, by decide⟩).isLt
    omega
  have hcongr : extractDoubleTabSeed 1 13 2 2 2 4 16 mMut = θ₁ :=
    extractDoubleTabSeed_congr (totalBits := 77) (by decide) (by decide) fun a h1 h2 => by
      have hp : packedWords 77 1 16 = 7 := by decide
      dsimp only [mMut]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨extractDoubleTabSeed_eq_doubleTabBitsEquiv (by decide) (by decide) sampleMem,
    hcongr, hcost₁, hs₁, hr₁, hr₁.trans hval₁, hcost₂, hs₂, hr₂, hr₂.trans hval₂,
    hcostD0, hsD0, hrD0.trans hvalD0, hcostM0, hsM0, hrM0.trans hvalM0⟩

/-- Shared-code native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) execution via
`realizesBounded_evalDoubleTabGen` and `KickTreeTestSupport.runNativeShared`: ONE compiled
`Code .exact r` evaluates both the cross-word `(c = 2, d = 2, b = 2, M = 4)` hash (`8`) and the
`c = 0` full-word `M = w = 16` hash (`8320`), preserving memory, frontier, and sentinels while
matching `clientState` and `clientResult`. -/
theorem test_native_doubleTab_execWithin_shared_code :
    let s : Memory.State := ⟨sampleMem, 9⟩
    let dp₁ : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let dp₂ : DoubleTabEvalParams := ⟨16, 1, 13, 0, 1, 2, 16⟩
    ∃ (r T₁ T₂ : ℕ) (f : Fin r) (src : Fin 8 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x₁ y₁ x₂ y₂ : Data r),
      ¬c.ReadsWidth ∧
      x₁ = mkTestData f s.frontier (WordEncoding.encode (dp₁, 11)) s.mem ∧
      x₁.regs ∘ src = WordEncoding.encode (dp₁, 11) ∧
      memoryState f x₁ = s ∧ ExecWithin 16 c x₁ y₁ T₁ ∧
      memoryState f y₁ =
        (Memory.spec 16).clientState (memoryState f x₁) (evalDoubleTabGenProg (dp₁, 11)) ∧
      (∀ i, y₁.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x₁)
          (evalDoubleTabGenProg (dp₁, 11))) i) ∧
      y₁.regs (res 0) = 8 ∧ y₁.regs f = 9 ∧ y₁.mem = sampleMem ∧
      y₁.mem 0 = 555 ∧ y₁.mem 8 = 999 ∧ y₁ ≠ x₁ ∧
      x₂ = mkTestData f s.frontier (WordEncoding.encode (dp₂, 0)) s.mem ∧
      x₂.regs ∘ src = WordEncoding.encode (dp₂, 0) ∧
      memoryState f x₂ = s ∧ ExecWithin 16 c x₂ y₂ T₂ ∧
      memoryState f y₂ =
        (Memory.spec 16).clientState (memoryState f x₂) (evalDoubleTabGenProg (dp₂, 0)) ∧
      (∀ i, y₂.regs (res i) =
        WordEncoding.encode ((Memory.spec 16).clientResult (memoryState f x₂)
          (evalDoubleTabGenProg (dp₂, 0))) i) ∧
      y₂.regs (res 0) = 8320 ∧ y₂.regs f = 9 ∧ y₂.mem = sampleMem ∧
      y₂.mem 0 = 555 ∧ y₂.mem 8 = 999 ∧ y₂ ≠ x₂ := by
  intro s dp₁ dp₂
  obtain ⟨r, _, f, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_evalDoubleTabGen.toRealizes
  have hwf : Memory.WellFormed 16 s :=
    ⟨by decide, fun a => by
      dsimp only [Fits, s, sampleMem]
      split_ifs <;> decide⟩
  have hfr77 : 1 + packedWords 77 1 16 ≤ s.frontier := by
    change 1 + packedWords 77 1 16 ≤ 9
    decide
  have hpre₁ : EvalDoubleTabPre 16 (dp₁, 11) s :=
    ⟨77, rfl, by decide, by decide, by decide, by decide, by decide, hfr77⟩
  have hpre₂ : EvalDoubleTabPre 16 (dp₂, 0) s :=
    ⟨77, rfl, by decide, by decide, by decide, by decide, by decide, hfr77⟩
  have hft₁ := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dp₁) (z := ⟨11, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  have hft₂ := evalDoubleTabGenProg_framedTriple (w := 16) (totalBits := 77) (U := 16)
    (dp := dp₂) (z := ⟨0, by decide⟩) (s₀ := s) rfl (by decide) (by decide) hfr77
  obtain ⟨x₁, y₁, hinit₁, hsrc₁, hm_x₁, hex₁, hm₁, hout₁⟩ := hrun 16 (dp₁, 11) s
    (fun i => by fin_cases i <;> decide) hwf hpre₁ hft₁.validHistory
  obtain ⟨x₂, y₂, hinit₂, hsrc₂, hm_x₂, hex₂, hm₂, hout₂⟩ := hrun 16 (dp₂, 0) s
    (fun i => by fin_cases i <;> decide) hwf hpre₂ hft₂.validHistory
  obtain ⟨_, _, _, hs₁, _, hv₁, _, hs₂, _, hv₂, _⟩ := test_doubleTab_eval_cross_word_and_boundaries
  have hst₁ : memoryState f y₁ = s := by rw [hm₁, clientState_width, hs₁]
  have hst₂ : memoryState f y₂ = s := by rw [hm₂, clientState_width, hs₂]
  have hr₁ : y₁.regs (res 0) = 8 := by
    have h := hout₁ 0
    rw [clientResult_width, hv₁] at h
    exact h
  have hr₂ : y₂.regs (res 0) = 8320 := by
    have h := hout₂ 0
    rw [clientResult_width, hv₂] at h
    exact h
  have hmem₁ : y₁.mem = sampleMem := congrArg Memory.State.mem hst₁
  have hmem₂ : y₂.mem = sampleMem := congrArg Memory.State.mem hst₂
  refine ⟨r, _, _, f, src, res, c, x₁, y₁, x₂, y₂, hnw, hinit₁, hsrc₁, hm_x₁, hex₁,
    hm_x₁.symm ▸ hm₁, fun i => hm_x₁.symm ▸ hout₁ i, hr₁,
    congrArg Memory.State.frontier hst₁, hmem₁, ?_, ?_,
    ne_of_reg_ne_init hinit₁ hr₁ (by decide) (by decide) (fun j => by fin_cases j <;> decide),
    hinit₂, hsrc₂, hm_x₂, hex₂, hm_x₂.symm ▸ hm₂, fun i => hm_x₂.symm ▸ hout₂ i, hr₂,
    congrArg Memory.State.frontier hst₂, hmem₂, ?_, ?_,
    ne_of_reg_ne_init hinit₂ hr₂ (by decide) (by decide) (fun j => by fin_cases j <;> decide)⟩
  · rw [hmem₁]
    decide
  · rw [hmem₁]
    decide
  · rw [hmem₂]
    decide
  · rw [hmem₂]
    decide

end CslibFrontierTests.DataStructure.WordRAM.SubconstantDoubleTabEval

end
