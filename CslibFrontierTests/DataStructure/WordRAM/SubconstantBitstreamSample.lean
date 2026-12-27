/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
import CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport

/-!
# Concrete and Native Word-RAM Tests for `BitstreamSample`

Tests the universal bit-level bitstream view (`readBitsAt_eq_packLimbs_one`, `finFunctionFinEquiv`,
`extractBits`, `finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
`appendEquiv_symm_extractBits`, `readBitsAt_congr`, `extractBits_congr_mem`,
`extractBits_writeBitsAt_of_disjoint`) and the uniform bitstream sampler (`sampleBitsLoopGenProg`,
`sampleBitsLoop_zero`, `sampleBitsLoop_support`, `sampleBitsLoop_extractBits_of_disjoint`,
`sampleBitsLoop_law`, `realizesRandBounded_sampleBitsLoopGen`) toward `#5349` ([LiLiangYuZhou2024],
Sections 5.1, 5.4, and 5.5) via plain `public import`:

* cross-word bit-level packing, splitting, and disjoint-write framing at `w = 16` using nonzero
  `base = 1` and nonzero word offset `29 / 16 = 1`, checking independent concrete memory words
  (`52173`, `21850`) and multi-limb value (`699094`);
* shared-code native `RealizesRand .exact` (`¬ReadsWidth`) execution via `ExecRandLaw` across both
  `B = 0` and cross-word `B = 5` (`[30, 35)` at nonzero `base = 1` and nonzero word offset
  `30 / 16 = 1`, straddling words `2` and `3`), certifying pathwise return-register, frontier,
  before-base (`mem 0 = 555`) and after-block (`mem 6 = 777`) outside-word, and adjacent-bit
  invariants alongside exact native product-uniformity (`PMF.uniformOfFintype (Fin 5 → Fin 2)`)
  and non-degeneracy (`y ≠ x`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstreamSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.WordRAMRandTestSupport

/-- Concrete cross-word (`w = 16`) bit-level decomposition at nonzero `base = 1` and nonzero word
offset `29 / 16 = 1`, checking independent expected words (`52173`, `21850`), multi-limb value
`699094` across words `2..4`, split equivalence, word-range congruence, and disjoint-write
framing. -/
theorem test_readBitsAt_packLimbs_and_extractBits_cross_word :
    let m₀ : ℕ → ℕ := fun a =>
      if a = 0 then 555 else if a = 1 then 4660 else if a = 2 then 43981
      else if a = 3 then 21845 else 777
    let m₁ := writeBitsAt 1 29 7 16 m₀ 86
    let m₂ : ℕ → ℕ := fun a => if 1 ≤ a ∧ a < 7 then m₁ a else 9999
    m₁ 0 = 555 ∧ m₁ 2 = 52173 ∧ m₁ 3 = 21850 ∧
    readBitsAt 1 29 7 16 m₁ = packLimbs 1 7 (fun r => readBitsAt 1 (29 + r) 1 16 m₁) ∧
    (finFunctionFinEquiv (extractBits 1 29 7 16 m₁)).val = 86 ∧
    packLimbs 5 4 (fun j => readBitsAt 1 (29 + j * 5) 5 16 m₁) =
      (finFunctionFinEquiv (extractBits 1 29 20 16 m₁)).val ∧
    packLimbs 5 4 (fun j => readBitsAt 1 (29 + j * 5) 5 16 m₁) = 699094 ∧
    (Fin.appendEquiv 7 13).symm (extractBits 1 29 20 16 m₁) =
      (extractBits 1 29 7 16 m₁, extractBits 1 36 13 16 m₁) ∧
    readBitsAt 1 29 7 16 m₂ = 86 ∧
    extractBits 1 29 20 16 m₂ = extractBits 1 29 20 16 m₁ ∧
    extractBits 1 0 29 16 m₁ = extractBits 1 0 29 16 m₀ ∧
    extractBits 1 36 12 16 m₁ = extractBits 1 36 12 16 m₀ := by
  intro m₀ m₁ m₂
  have hself : readBitsAt 1 29 7 16 m₁ = 86 :=
    readBitsAt_writeBitsAt_self 1 29 7 16 m₀ (by decide)
  have hagree : ∀ a, 1 ≤ a → a < 1 + packedWords 64 1 16 → m₂ a = m₁ a := by
    intro a h1 ha
    have hp : packedWords 64 1 16 = 6 := by decide
    dsimp only [m₂]
    exact ite_eq_left ⟨h1, by omega⟩
  refine ⟨by decide, by decide, by decide,
    readBitsAt_eq_packLimbs_one (by decide) m₁,
    (finFunctionFinEquiv_extractBits (by decide) m₁).trans hself,
    packLimbs_extractBits_eq (by decide) m₁,
    by decide,
    appendEquiv_symm_extractBits 1 29 7 13 16 m₁,
    (readBitsAt_congr (totalBits := 64) (by decide) (by decide) hagree).trans hself,
    extractBits_congr_mem (totalBits := 64) (by decide) (by decide) hagree,
    extractBits_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 86,
    extractBits_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 86⟩

/-- Shared-code native `RealizesRand .exact` (`¬ReadsWidth`) witness for `sampleBitsLoopGenProg`:
ONE compiled native `Code .exact r` runs at `w = 16` with nonzero `base = 1` and nonzero word
offset `30 / 16 = 1` on BOTH `B = 0` and cross-word `B = 5` (`[30, 35)` straddling words `2` and
`3`), certifying exact `ExecRandLaw`, pathwise frame/return invariants (`mem 0 = 555`,
`mem 6 = 777`, return `35`), exact native product-uniformity on `extractBits`, and
non-degeneracy (`y ≠ x`). -/
theorem test_native_sampleBitsLoop_execRandLaw_shared_code :
    let env : SampleBitEnv := ⟨1, 16, 1⟩
    let m₀ : ℕ → ℕ := fun a =>
      if a = 0 then 555 else if a = 2 then 1365 else if a = 3 then 43690 else 777
    let s₀ : Memory.State := ⟨m₀, 6⟩
    ∃ (r T₀ T₅ : ℕ) (f : Fin r) (src : Fin 5 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x₀ x₅ : Data r),
      ¬c.ReadsWidth ∧
      x₀.Bounded 16 ∧ x₀.regs ∘ src = WordEncoding.encode ((env, 30), 0) ∧
      x₀.regs (res 0) = 0 ∧ memoryState f x₀ = s₀ ∧
      ExecRandLaw 16 c x₀ (fun y => y.regs (res 0) = 30 ∧ memoryState f y = s₀) T₀ 0
        (fun y => (fun i => y.regs (res i), memoryState f y))
        (((Memory.spec 16).toRandomized.withCoins.run
          (sampleBitsLoopGenProg ((env, 30), 0)) (memoryState f x₀)).map
          fun (a, s) => (WordEncoding.encode a, s)) ∧
      x₅.Bounded 16 ∧ x₅.regs ∘ src = WordEncoding.encode ((env, 30), 5) ∧
      x₅.regs (res 0) = 0 ∧ memoryState f x₅ = s₀ ∧
      ExecRandLaw 16 c x₅
        (fun y =>
          y.regs (res 0) = 35 ∧ y.regs f = 6 ∧ y.mem 0 = 555 ∧ y.mem 6 = 777 ∧
          extractBits 1 0 30 16 y.mem = extractBits 1 0 30 16 m₀ ∧
          extractBits 1 35 13 16 y.mem = extractBits 1 35 13 16 m₀ ∧ y ≠ x₅)
        T₅ 5 (fun y => extractBits 1 30 5 16 y.mem)
        (PMF.uniformOfFintype (Fin 5 → Fin 2)) ∧
      ExecRandLaw 16 c x₅ (fun _ => True) T₅ 5
        (fun y => (fun i => y.regs (res i), memoryState f y))
        (((Memory.spec 16).toRandomized.withCoins.run
          (sampleBitsLoopGenProg ((env, 30), 5)) (memoryState f x₅)).map
          fun (a, s) => (WordEncoding.encode a, s)) := by
  intro env m₀ s₀
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
    runNativeRandShared realizesRandBounded_sampleBitsLoopGen.toRealizesRand
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [Fits, s₀, m₀]
    split_ifs <;> decide⟩
  have hfr₀ : env.streamBase + packedWords 48 1 16 ≤ s₀.frontier := by
    change 1 + packedWords 48 1 16 ≤ 6
    decide
  have hsup₀ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 0 30 s₀
    hwf₀ (by decide) hfr₀
  have hsup₅ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 5 30 s₀
    hwf₀ (by decide) hfr₀
  obtain ⟨x₀, _, hbd₀, hsrc₀, hres₀, hms₀, hlaw₀_raw⟩ := hrun 16 ((env, 30), 0) s₀
    (fun i => by fin_cases i <;> decide) hwf₀ ⟨48, rfl, by decide, by decide, hfr₀⟩
    ((sampleBitsLoopGenProg_apply env 30 0).symm ▸ hsup₀.1)
  obtain ⟨x₅, _, hbd₅, hsrc₅, hres₅, hms₅, hlaw₅_raw⟩ := hrun 16 ((env, 30), 5) s₀
    (fun i => by fin_cases i <;> decide) hwf₀ ⟨48, rfl, by decide, by decide, hfr₀⟩
    ((sampleBitsLoopGenProg_apply env 30 5).symm ▸ hsup₅.1)
  refine ⟨r, C * (0 * 7 + 1), C * (5 * 7 + 1), f, src, res, c, x₀, x₅, hnw,
    hbd₀, hsrc₀, hres₀ 0, hms₀, ?_, hbd₅, hsrc₅, hres₅ 0, hms₅, ?_, hms₅.symm ▸ hlaw₅_raw⟩
  · refine (hms₀.symm ▸ hlaw₀_raw).withSupport.mono (fun y hy => ?_) le_rfl le_rfl
    obtain ⟨⟨b, s'⟩, hmem, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy.2
    rw [hms₀, sampleBitsLoopGenProg_apply, sampleBitsLoop_zero,
      RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hr, hs⟩ := Prod.mk.inj hpair
    exact ⟨(congrFun hr 0).symm, hs.symm⟩
  · refine ((hlaw₅_raw.withSupport.mono (fun y hy => ?_) le_rfl le_rfl).map
      (fun p => extractBits 1 30 5 16 p.2.mem)).congr_law ?_
    · obtain ⟨⟨b, s'⟩, hmem, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy.2
      rw [sampleBitsLoopGenProg_apply] at hmem
      obtain ⟨rfl, hfr, _, hout, _⟩ := hsup₅.2 b s' hmem
      obtain ⟨hr, hs⟩ := Prod.mk.inj hpair
      have hr0 : y.regs (res 0) = 35 := (congrFun hr 0).symm
      have hym : y.mem = s'.mem := congrArg Memory.State.mem hs.symm
      have hyf : y.regs f = 6 := (congrArg Memory.State.frontier hs.symm).trans hfr
      have hout0 : ¬(env.streamBase ≤ 0 ∧ 0 < env.streamBase + packedWords 48 1 16) := by
        dsimp only [env]
        decide
      have hout6 : ¬(env.streamBase ≤ 6 ∧ 6 < env.streamBase + packedWords 48 1 16) := by
        dsimp only [env]
        decide
      refine ⟨hr0, hyf, hym ▸ hout 0 hout0, hym ▸ hout 6 hout6,
        hym ▸ sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
          (Or.inr (by decide)) s₀ hmem,
        hym ▸ sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
          (Or.inl (by decide)) s₀ hmem,
        fun heq => by
          have h0 := hres₅ 0
          rw [← heq, hr0] at h0
          omega⟩
    · rw [PMF.map_comp, sampleBitsLoopGenProg_apply]
      exact sampleBitsLoop_law (w := 16) (env := env) (by decide) rfl 5 30 s₀

end CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstreamSample

end
