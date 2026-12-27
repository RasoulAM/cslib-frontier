/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-!
# Concrete and Native Word-RAM Tests for `StepCoordProg`

Tests `StepCoordProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via ordinary `import`
reusing `SubconstantTrinomialEval` fixtures:

* non-degenerate `StepCoordFwdPre 16` and `StepCoordInvPre 16` safety witnesses with nonzero
  seed widths (`parentNodeSeedBits = 12`, `parentIdSeedBits = 12`, `childNodeSeedBits = 6`),
  `u_m = 1 ≠ 0`, and disjoint router/compressor bitstream slices;
* concrete ground-term round-trip verification of `stepCoord_roundtrip_framedTriple`;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
  `realizesBounded_stepCoordFwdGen`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

private abbrev witnessDt : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩

private abbrev witnessTp2At (off : ℕ) : TrinomialEvalParams :=
  ⟨16, 1, off, 10, 2, 18, 1, 3, 2, 2⟩

private abbrev witnessRp : RouterEvalParams := ⟨0, witnessDt, witnessTp2At 0⟩

private abbrev witnessSp : StepCoordParams :=
  ⟨2, 2, 1, 12, 12, 15, 6, witnessRp, witnessTp2At 0⟩

private theorem router_mem_disj_scratch (rp : RouterEvalParams)
    (hut : rp.usesDoubleTab ≠ 1) (hsc : rp.tri.scratchBase = 18) (hl : rp.tri.halfLimbs = 3)
    (hc : rp.tri.cEff = 1) :
    Disjoint (routerScratchSet 16 rp) (triStreamSet 16 77 (witnessTp2At 0)) ∧
    Disjoint (routerScratchSet 16 rp) (triClmulSet 16 (witnessTp2At 0)) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hp18 : packedWords (6 * 3) 1 16 = 4 := by decide
  constructor
  · dsimp only [routerScratchSet, triScratchSet, triStreamSet, witnessTp2At]
    rw [ite_eq_right hut, hsc, hl, hc, hp77, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)
  · dsimp only [routerScratchSet, triScratchSet, triClmulSet, witnessTp2At]
    rw [ite_eq_right hut, hsc, hl, hc, hp16, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)

private theorem router_tri_disj_scratch (tp : TrinomialEvalParams) (hsc : tp.scratchBase = 18)
    (hl : tp.halfLimbs = 3) (hc : tp.cEff = 1) :
    Disjoint (triScratchSet 16 tp) (routerStreamSet 16 77 witnessSp.routerTemplate) ∧
    Disjoint (triScratchSet 16 tp) (routerClmulSet 16 witnessSp.routerTemplate) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hp18 : packedWords (6 * 3) 1 16 = 4 := by decide
  constructor
  · dsimp only [triScratchSet, routerStreamSet, triStreamSet, witnessSp, witnessRp, witnessTp2At]
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), hsc, hl, hc, hp77, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)
  · dsimp only [triScratchSet, routerClmulSet, triClmulSet, witnessSp, witnessRp, witnessTp2At]
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), hsc, hl, hc, hp16, hp18]
    exact Set.Ico_disjoint_Ico.mpr (by decide)

private theorem witness_router_valid {off : ℕ}
    (hvpR : TrinomialParamsValid 16 77 1 (witnessTp2At off) tabInitState) :
    RouterRoundValid 16 77 1 (setRouterBitOff witnessSp.routerTemplate off) tabInitState :=
  ⟨fun h1 => by simp at h1,
    fun h1 => by simp at h1,
    fun h1 => by simp at h1,
    fun _ => hvpR, fun _ => tabInitState_spec.1, fun _ => by decide⟩

/-- Non-degenerate `StepCoordFwdPre 16` safety witness (`u_m = 1 ≠ 0`, `parentNodeSeedBits = 12`,
`parentIdSeedBits = 12`, `childNodeSeedBits = 6`, router `[25, 37)`, compressor `[39, 69)`). -/
private theorem stepCoord_fwd_pre :
    StepCoordFwdPre 16 (witnessSp, ⟨1, 41, 3⟩) tabInitState := by
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  have hrPre : RouterRoundPre 16 (rp, 10) tabInitState := by
    dsimp only [RouterRoundPre, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rp) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    (witness_router_valid hvpR) (fun _ => by decide) (fun _ => by decide)
    tabInitState_spec.2.2.1
  obtain ⟨_, _, hmodR, hrR, hfrR, _⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hrR
  rw [clientState_width] at hmodR hfrR
  refine ⟨by decide, by decide, hrPre, fun u_next hu_eq => ?_⟩
  have hf_lt : (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rp, 10)) < 4 := by
    rw [hrR]
    dsimp only [routerRoundEval, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [dite_eq_right (by decide)]
    exact Fin.isLt _
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have h1 := hu_eq
    dsimp only [witnessSp] at h1
    rw [show (1 + 1 * 12 + 12 : ℕ) = 25 from rfl, show (41 >>> 2 : ℕ) = 10 from rfl,
      show (1 <<< 2 : ℕ) = 4 from rfl, show (41 &&& (2 ^ 2 - 1) : ℕ) = 1 from rfl] at h1
    have hxor : (1 ^^^ (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rp, 10))) <
        4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [rp, witnessSp] at hxor
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide)
  have hdisj := (router_mem_disj_scratch rp (by decide) rfl rfl rfl).2
  have hdisj' :
      Disjoint (routerScratchSet 16 rp) (triClmulSet 16 (witnessTp2At (15 + u_next * 6))) :=
    hdisj
  dsimp only [Fits, witnessSp]
  exact ⟨by omega, 77, 1, hvpI.with_frontier hfrR.symm.le,
    hvpR.clmulTabRep_of_modifies tabInitState_spec.1 hmodR hdisj', by decide, by decide, by decide⟩

/-- Non-degenerate `StepCoordInvPre 16` safety witness (`u_next = 5`, `u_m = 1 ≠ 0`,
compressor `[45, 57)`, router `[25, 37)`). -/
private theorem stepCoord_inv_pre :
    StepCoordInvPre 16 (witnessSp, ⟨5, 2, 6⟩) tabInitState := by
  have hvpI := trinomial_witness_valid_at (seedBitOff := 45) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  refine ⟨by decide, by decide,
    ⟨77, 1, hvpI, tabInitState_spec.1, by decide, by decide, by decide⟩, fun primL hpL => ?_⟩
  have hftI := idCompressorGenProg_framedTriple (U := 64) (xL := 2) hvpI
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨_, _, hmodI, hrI, hfrI, hwfI⟩ := framedTriple_iff.mp hftI
  rw [clientResult_width] at hrI
  rw [clientState_width] at hmodI hfrI hwfI
  set s₁ := (Memory.spec 0).clientState tabInitState
    (idCompressorGenProg (witnessTp2At 45, (2, 2)))
  have hpL_lt : primL < 4 := by
    have hp := hpL.trans (congrArg Prod.fst hrI)
    dsimp only [witnessTp2At] at hp
    rw [hp]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  dsimp only [Fits]
  rw [show witnessSp.parentBaseBitOff + (5 >>> witnessSp.branchBitsM) *
        witnessSp.parentNodeSeedBits + witnessSp.parentIdSeedBits = 25 from rfl,
    show witnessSp.childBaseBitOff + 5 * witnessSp.childNodeSeedBits = 45 from rfl,
    show (6 &&& (2 ^ witnessSp.remBitsM - 1) : ℕ) = 2 from rfl,
    show (2 <<< witnessSp.childIdTemplate.sOut : ℕ) = 8 from rfl]
  have hfit8 : Fits 16 (primL + 8) := by
    dsimp only [Fits]
    omega
  have hdeg8 : primL + 8 < 2 ^ (2 * 3 ^ 1) := by omega
  have hvpR' := hvpR.with_frontier hfrI.symm.le
  have hdisj := (router_mem_disj_scratch rp (by decide) rfl rfl rfl).2
  have htabR' := hvpI.clmulTabRep_of_modifies tabInitState_spec.1 hmodI hdisj
  have hrPre : RouterRoundPre 16 (rp, primL + 8) s₁ := by
    dsimp only [RouterRoundPre, EvalTrinomialPre, Fits, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR', htabR', hfit8, hdeg8, by decide⟩
  have hr_val' : RouterRoundValid 16 77 1 rp s₁ :=
    ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
      fun _ => hvpR', fun _ => htabR', fun _ => by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rp) (z := ⟨primL + 8, by omega⟩) (s₀ := s₁)
    hr_val' (fun _ => hfit8) (fun _ => hdeg8) hwfI
  obtain ⟨_, _, _, hrR, _⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hrR
  have hf_lt : (Memory.spec 0).clientResult s₁ (routerRoundGenProg (rp, primL + 8)) < 4 := by
    rw [hrR]
    dsimp only [routerRoundEval, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [dite_eq_right (by decide)]
    exact Fin.isLt _
  have hxL_lt : (5 &&& (2 ^ 2 - 1)) ^^^
      (Memory.spec 0).clientResult s₁ (routerRoundGenProg (rp, primL + 8)) < 4 :=
    Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
  refine ⟨hrPre, ?_⟩
  dsimp only [s₁, rp, setRouterBitOff, witnessSp, witnessRp, witnessTp2At] at hxL_lt ⊢
  omega

/-- Ground-term round-trip verification of `stepCoord_roundtrip_framedTriple` on `(witnessSp,
⟨1, 41, 1⟩)` (`primR = 2 < 2 ^ 2`, router `[25, 37)`, compressor `[15 + 6 * u_next, ...)`). -/
private theorem test_stepCoord_roundtrip :
    let rp := setRouterBitOff witnessSp.routerTemplate 25
    let θR := extractTrinomialSeed 1 25 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 2 θR ⟨10, by decide⟩).val
    let u_next := (1 <<< 2) + (1 ^^^ f_r)
    Memory.FramedTriple 16 tabInitState
      (do
        let c' ← stepCoordFwdGenProg (witnessSp, ⟨1, 41, 1⟩)
        stepCoordInvGenProg (witnessSp, c'))
      (routerRoundCost rp + trinomialEvalCost 3 2 +
        (trinomialEvalCost 3 2 + routerRoundCost rp))
      (routerScratchSet 16 rp ∪ triScratchSet 16 (witnessTp2At (15 + u_next * 6)))
      fun r t => r = ⟨1, 41, 1⟩ ∧ t.frontier = tabInitState.frontier ∧
        Memory.WellFormed 16 t := by
  intro rp θR f_r u_next
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have hf_lt : f_r < 4 := Fin.isLt _
    have hxor : (1 ^^^ f_r) < 4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [u_next]
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide)
  have hd_s := router_mem_disj_scratch witnessSp.routerTemplate (by decide) rfl rfl rfl
  have hd_r := router_tri_disj_scratch witnessSp.childIdTemplate rfl rfl rfl
  exact stepCoord_roundtrip_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (sp := witnessSp) (c := ⟨1, 41, 1⟩) (hxR_lt := by decide) (by decide)
    (witness_router_valid hvpR) (fun _ => by decide) (fun _ => by decide)
    f_r (by
      dsimp only [routerRoundEval, rp, setRouterBitOff, witnessSp, witnessRp]
      rw [dite_eq_right (by decide)]
      rfl)
    (Fin.isLt _)
    hvpI tabInitState_spec.1 (by decide) (by decide) (by decide) (by decide)
    tabInitState_spec.2.2.1 hd_s.1 hd_s.2 hd_r.1 hd_r.2

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizesBounded_stepCoordFwdGen` on `(witnessSp, ⟨1, 41, 3⟩)`. -/
private theorem test_native_stepCoordFwd_execWithin :
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 38 → Fin r) (res : Fin 3 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (witnessSp, (⟨1, 41, 3⟩ : LevelCoordWord)) ∧
      x = mkTestData f tabInitState.frontier
        (WordEncoding.encode (witnessSp, (⟨1, 41, 3⟩ : LevelCoordWord))) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      4 ≤ y.regs (res 0) ∧ y.regs (res 0) < 8 ∧ y.regs (res 1) < 4 ∧
      y.regs (res 2) = 14 ∧ y.regs f = 26 ∧ y ≠ x := by
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_stepCoordFwdGen.toRealizes
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  let θR := extractTrinomialSeed 1 25 1 3 2 1 16 rfl tabInitState.mem
  let f_r := (trinomialPolyHash 1 2 64 2 θR ⟨10, by decide⟩).val
  let u_next := (1 <<< 2) + (1 ^^^ f_r)
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have hf_lt : f_r < 4 := Fin.isLt _
    have hxor : (1 ^^^ f_r) < 4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [u_next]
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide)
  have hd_s := router_mem_disj_scratch witnessSp.routerTemplate (by decide) rfl rfl rfl
  have hft := stepCoordFwdGenProg_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (sp := witnessSp) (c := ⟨1, 41, 3⟩) (hxR_lt := by decide)
    (witness_router_valid hvpR) (fun _ => by decide) (fun _ => by decide)
    f_r (by
      dsimp only [routerRoundEval, rp, setRouterBitOff, witnessSp, witnessRp]
      rw [dite_eq_right (by decide)]
      rfl)
    hvpI tabInitState_spec.1 (by decide) (by decide) (by decide) (by decide)
    tabInitState_spec.2.2.1 hd_s.1 hd_s.2
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (witnessSp, ⟨1, 41, 3⟩)
    tabInitState (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1
    stepCoord_fwd_pre hft.validHistory
  obtain ⟨_, _, _, hr_eq, hfr_y, _⟩ := framedTriple_iff.mp hft
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hfr_y
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (stepCoordFwdGenProg (witnessSp, ⟨1, 41, 3⟩)) := by
    rw [hm, clientState_width]
  have hy0 : y.regs (res 0) = u_next := by
    have h0 := hout 0
    rw [clientResult_width, hr_eq] at h0
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h0
    exact h0
  have hy1 : y.regs (res 1) < 4 := by
    have h1 := hout 1
    rw [clientResult_width, hr_eq] at h1
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h1
    rw [h1]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  have hy2 : y.regs (res 2) = 14 := by
    have h2 := hout 2
    rw [clientResult_width, hr_eq] at h2
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h2
    exact h2
  have hfr_eq : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr_y.trans tabInitState_spec.2.1)
  have hfr26 : tabInitState.frontier = 26 := tabInitState_spec.2.1
  exact ⟨r, C * (memoryCost (stepCoordFwdGenProg (witnessSp, ⟨1, 41, 3⟩)) tabInitState + 1),
    f, src, res, c, x, y, hnw, hsrc, hinit, hm_x, hex, hy0 ▸ hu_bd.1, hy0 ▸ hu_bd.2, hy1, hy2,
    hfr_eq, ne_of_reg_ne_init hinit hy2 (by decide) (hfr26 ▸ by decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord
