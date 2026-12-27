/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-!
# Concrete and Native Word-RAM Tests for `RouterEvalProg`

Tests `RouterEvalProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* concrete ground-term witness instantiating `routerRoundGenProg_framedTriple` across both
  double-tabulation (`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes;
* self-inverse `idCompressorGenProg_framedTriple` involution test (`(14, 5) ↦ (7, 5) ↦ (14, 5)`)
  verifying `Memory.WellFormed 16`, cost bounds, and outside-frame sentinels;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
  `realizesBounded_routerRoundGen` and `realizesBounded_idCompressorGen`;
* sequential `routerThenId_framedTriple` / `idThenRouter_framedTriple` (`ℕ × ℕ × ℕ`),
  `RouterLevelAgree`, `IdLevelAgree`, `RouterLevelLayout`, and `IdLevelLayout` bridge checks.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.Probability
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

private theorem tabInit_routerValid_dt :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    RouterRoundValid 16 77 1 ⟨1, dp, tp⟩ tabInitState := by
  have hfr77 : 1 + packedWords 77 1 16 ≤ tabInitState.frontier := by
    rw [tabInitState_spec.2.1]
    have hp : packedWords 77 1 16 = 7 := by decide
    omega
  exact ⟨fun _ => rfl, fun _ => by decide, fun _ => hfr77,
    fun h0 => absurd rfl h0, fun h0 => absurd rfl h0, fun h0 => absurd rfl h0⟩

private theorem tabInit_dt_eval_8 :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    routerRoundEval 16 1 16 ⟨1, dp, tp⟩ tabInitState.mem
      (fun h0 => absurd rfl h0) ⟨11, by decide⟩ = 8 := by
  have hcon := extractDoubleTabSeed_congr (streamBase := 1) (seedBitOff := 13) (c := 2) (d := 2)
    (b := 2) (M := 4) (w := 16) (totalBits := 77) (by decide) (by decide)
    fun a h1 h2 => tabInitState_spec.2.2.2 a (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega) (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega)
  dsimp only [routerRoundEval]
  rw [dite_eq_left rfl, hcon]
  decide

private theorem tabInit_routerValid_tri :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    RouterRoundValid 16 77 1 ⟨0, dp, tp⟩ tabInitState :=
  ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
    fun _ => trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide),
    fun _ => tabInitState_spec.1, fun _ => by decide⟩

private theorem tabInit_tri_eval_9 :
    (trinomialPolyHash 1 2 64 4
      (extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem) ⟨5, by decide⟩).val = 9 := by
  rw [trinomialPolyHash_deg2_val _ _ (by decide), extractSeed_k2_val.1, extractSeed_k2_val.2]
  exact eval_poly_5_eq_9

/-- Behavioral verification of `routerRoundGenProg_framedTriple` across both double-tabulation
(`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes. -/
theorem test_router_round_regimes :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rpDt : RouterEvalParams := ⟨1, dp, tp⟩
    let rpTri : RouterEvalParams := ⟨0, dp, tp⟩
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rpDt, 11)) = 8 ∧
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rpTri, 5)) = 9 := by
  intro dp tp rpDt rpTri
  have hdt := routerRoundGenProg_framedTriple tabInit_routerValid_dt (U := 16)
    (z := ⟨11, by decide⟩) (fun h0 => absurd rfl h0) (fun h0 => absurd rfl h0)
    tabInitState_spec.2.2.1
  have htri := routerRoundGenProg_framedTriple tabInit_routerValid_tri (U := 64)
    (z := ⟨5, by decide⟩) (fun _ => by decide) (fun _ => by decide) tabInitState_spec.2.2.1
  obtain ⟨_, _, _, hr_dt, _⟩ := framedTriple_iff.mp hdt
  obtain ⟨_, _, _, hr_tri, _⟩ := framedTriple_iff.mp htri
  rw [clientResult_width] at hr_dt hr_tri
  constructor
  · exact hr_dt.trans tabInit_dt_eval_8
  · dsimp only [routerRoundEval, rpTri] at hr_tri
    rw [dite_eq_right (by decide)] at hr_tri
    exact hr_tri.trans tabInit_tri_eval_9

private theorem id_compressor_step {xL : ℕ} {s : Memory.State}
    (hmod : Memory.Modifies (triScratchSet 16 ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩) tabInitState s)
    (hwf : Memory.WellFormed 16 s) (hfr : s.frontier = tabInitState.frontier) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let s' := (Memory.spec 0).clientState s (idCompressorGenProg (tp, (xL, 5)))
    memoryCost (idCompressorGenProg (tp, (xL, 5))) s ≤ trinomialEvalCost 3 2 ∧
    Memory.Modifies (triScratchSet 16 tp) s s' ∧
    (Memory.spec 0).clientResult s (idCompressorGenProg (tp, (xL, 5))) = (xL ^^^ 9, 5) ∧
    s'.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 s' := by
  intro tp s'
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvp := htw.with_frontier hfr.symm.le
  have htab := htw.clmulTabRep_of_modifies tabInitState_spec.1 hmod (triScratch_disjoint_clmul htw)
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := xL) hvp hwf htab
    (z := ⟨5, by decide⟩) (by decide) (by decide) (by decide)
  obtain ⟨_, hcost_w, hmod', hr_eq, hfr', hwf'⟩ := framedTriple_iff.mp hft
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hmod' hfr' hwf'
  have hθ := extractTrinomialSeed_of_modifies htw rfl hmod (triScratch_disjoint_stream htw)
  have hr_val : (Memory.spec 0).clientResult s (idCompressorGenProg (tp, (xL, 5))) =
      (xL ^^^ 9, 5) := by
    rw [hr_eq, trinomialPolyHash_deg2_val _ _ (by decide)]
    dsimp only [tp] at hθ ⊢
    rw [hθ, extractSeed_k2_val.1, extractSeed_k2_val.2, eval_poly_5_eq_9]
  exact ⟨(memoryCost_eq_totalCost 16 _ _).symm ▸ hcost_w, hmod', hr_val, hfr'.trans hfr, hwf'⟩

/-- Involution and framing verification for `idCompressorGenProg` on `(14, 5) ↦ (7, 5) ↦ (14, 5)`.
-/
theorem test_id_compressor_roundtrip :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let s₁ := (Memory.spec 0).clientState tabInitState (idCompressorGenProg (tp, (14, 5)))
    let r₁ := (Memory.spec 0).clientResult tabInitState (idCompressorGenProg (tp, (14, 5)))
    let r₂ := (Memory.spec 0).clientResult s₁ (idCompressorGenProg (tp, r₁))
    let s₂ := (Memory.spec 0).clientState s₁ (idCompressorGenProg (tp, r₁))
    r₁ = (7, 5) ∧ r₂ = (14, 5) ∧
    memoryCost (idCompressorGenProg (tp, (14, 5))) tabInitState ≤ trinomialEvalCost 3 2 ∧
    s₂.frontier = 26 ∧ Memory.WellFormed 16 s₂ ∧ s₂.mem 0 = 555 ∧ s₂.mem 25 = 999 := by
  intro tp s₁ r₁ r₂ s₂
  obtain ⟨hcost₁, hmod₁, hr₁_val, hfr₁, hwf₁⟩ := id_compressor_step (xL := 14)
    (Memory.Modifies.refl _ _) tabInitState_spec.2.2.1 rfl
  rw [show 14 ^^^ 9 = 7 from rfl] at hr₁_val
  obtain ⟨_, hmod₂, hr₂_val, hfr₂, hwf₂⟩ := id_compressor_step (xL := 7) hmod₁ hwf₁ hfr₁
  rw [show 7 ^^^ 9 = 14 from rfl] at hr₂_val
  have hr₂ : r₂ = (14, 5) := by
    dsimp only [r₂, s₁, r₁, tp]
    rw [hr₁_val]
    exact hr₂_val
  have hmod_all : Memory.Modifies (triScratchSet 16 tp) tabInitState s₂ := by
    dsimp only [s₂, s₁, r₁, tp]
    rw [hr₁_val]
    exact hmod₁.trans hmod₂
  have hs₂_fr : s₂.frontier = 26 := by
    dsimp only [s₂, s₁, r₁, tp]
    rw [hr₁_val, hfr₂, tabInitState_spec.2.1]
  have hs₂_wf : Memory.WellFormed 16 s₂ := by
    dsimp only [s₂, s₁, r₁, tp]
    rw [hr₁_val]
    exact hwf₂
  have hs₂_0 : s₂.mem 0 = 555 := by
    have hfr0 : 0 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod_all.2 0 hfr0 (by simp [triScratchSet]),
      tabInitState_spec.2.2.2 0 (by decide) (by omega)]
    decide
  have hs₂_25 : s₂.mem 25 = 999 := by
    have hfr25 : 25 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod_all.2 25 hfr25 (by
        simp only [triScratchSet, Set.mem_Ico]
        decide),
      tabInitState_spec.2.2.2 25 (by decide) (by omega)]
    decide
  exact ⟨hr₁_val, hr₂, hcost₁, hs₂_fr, hs₂_wf, hs₂_0, hs₂_25⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizesBounded_routerRoundGen` in the trinomial regime. -/
theorem test_native_router_execWithin :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rp : RouterEvalParams := ⟨0, dp, tp⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 19 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (rp, 5) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (rp, 5)) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 9 ∧ y.regs f = 26 ∧ y ≠ x := by
  intro dp tp rp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_routerRoundGen.toRealizes
  have hr : RouterRoundValid 16 77 1 rp tabInitState := tabInit_routerValid_tri
  have htw := hr.tri_vp (by decide)
  have hpre : RouterRoundPre 16 (rp, 5) tabInitState := by
    dsimp only [RouterRoundPre, rp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, htw, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := routerRoundGenProg_framedTriple hr (U := 64) (z := ⟨5, by decide⟩)
    (fun _ => by decide) (fun _ => by decide) tabInitState_spec.2.2.1
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (rp, 5) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hr_eq : y.regs (res 0) = 9 := (hout 0).trans (by
    rw [clientResult_width]
    exact test_router_round_regimes.2)
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (routerRoundGenProg (rp, 5)) := by
    rw [hm, clientState_width]
  obtain ⟨_, _, _, _, hfr, _⟩ := framedTriple_iff.mp hft
  rw [clientState_width] at hfr
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr.trans tabInitState_spec.2.1)
  exact ⟨r, C * (memoryCost (routerRoundGenProg (rp, 5)) tabInitState + 1), f, src, res, c, x, y,
    hnw, hsrc, hinit, hm_x, hex, hr_eq, hfr_y,
    ne_of_reg_ne_init hinit hr_eq (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizesBounded_idCompressorGen`. -/
theorem test_native_id_compressor_execWithin :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 12 → Fin r) (res : Fin 2 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (tp, (14, 5)) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (tp, (14, 5)))
        tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 7 ∧ y.regs (res 1) = 5 ∧ y.regs f = 26 ∧ y ≠ x := by
  intro tp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_idCompressorGen.toRealizes
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hpre : IdCompressorPre 16 (tp, (14, 5)) tabInitState :=
    ⟨77, 1, htw, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := 14) htw
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (tp, (14, 5)) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (idCompressorGenProg (tp, (14, 5))) := by
    rw [hm, clientState_width]
  have hr0 : y.regs (res 0) = 7 := by
    have h0 := hout 0
    rw [clientResult_width] at h0
    exact h0.trans (congrArg Prod.fst test_id_compressor_roundtrip.1)
  have hr1 : y.regs (res 1) = 5 := by
    have h1 := hout 1
    rw [clientResult_width] at h1
    exact h1.trans (congrArg Prod.snd test_id_compressor_roundtrip.1)
  obtain ⟨_, _, _, _, hfr, _⟩ := framedTriple_iff.mp hft
  rw [clientState_width] at hfr
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr.trans tabInitState_spec.2.1)
  exact ⟨r, C * (memoryCost (idCompressorGenProg (tp, (14, 5))) tabInitState + 1), f, src, res, c,
    x, y, hnw, hsrc, hinit, hm_x, hex, hr0, hr1, hfr_y,
    ne_of_reg_ne_init hinit hr0 (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

/-- Small concrete `TreeSchedule` fixture used to test `RouterLevelLayout` and `IdLevelLayout`. -/
private def smallLayoutTree : TreeSchedule where
  univ := 1
  valBound := 1
  cap := 8
  depth := 2
  branchBits := fun _ => 1
  nFloor := fun ℓ => if ℓ = 0 then 8 else if ℓ = 1 then 4 else 2
  delta := fun _ => 0
  idBits := fun ℓ => if ℓ ≤ 1 then 4 else 2
  quotOne := 8
  epsInv := 1
  alphaInv := 1
  val_pos := by decide
  two_le_cap := by decide
  two_le_depth := by decide
  quotOne_pos := by decide
  nFloor_zero := rfl
  nFloor_pos ℓ hℓ := by
    match ℓ with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  branchBits_pos _ _ := by decide
  delta_lt_nFloor ℓ h1 hℓ := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  nFloor_step_le ℓ hℓ := by
    match ℓ with
    | 0 => decide
    | 1 => decide
    | _ + 2 => omega
  inner_cap_le _ h2 hℓ := by omega
  root_cap_le := by decide
  idBits_step_le ℓ h1 hℓ := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | _ + 2 => omega
  nHigh_le_two_pow_idBits ℓ h1 hℓ := by
    match ℓ with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | _ + 3 => omega
  univ_le_padded := by decide

private theorem smallLayoutTree_not_dt : ¬smallLayoutTree.usesDoubleTabRouter 1 := by
  dsimp only [TreeSchedule.usesDoubleTabRouter, TreeSchedule.nLow, smallLayoutTree]
  intro hle
  rw [FeistelPerm.childRouterThreshold_eq] at hle
  have hc : FeistelPerm.childRouterChars 1 = 2 := by
    rw [FeistelPerm.childRouterChars_eq]
    decide
  have hq : FeistelPerm.childRouterRep 1 1 = 4 := by
    rw [FeistelPerm.childRouterRep_eq, hc]
    decide
  have hmax := le_max_right
    (4 * FeistelPerm.childRouterChars 1 *
      (2 * FeistelPerm.childRouterRep 1 1 * FeistelPerm.childRouterChars 1) ^
        FeistelPerm.childRouterRep 1 1 *
      (FeistelPerm.childRouterChars 1 *
        (6 * (FeistelPerm.childRouterChars 1 * max 1 1) + 8)) ^
        (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1))
    (4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2)
  have h36 :
      4 ≤ 4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2 := by
    rw [hc, hq]
    decide
  have hmul : 1 ≤ FeistelPerm.childRouterChars 1 * max 1 1 := by
    rw [hc]
    decide
  have hexp := le_trans (le_trans h36 hmax) (Nat.le_mul_of_pos_left _ hmul)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  have hlt : 4 < 2 ^ 4 := by decide
  exact absurd (lt_of_lt_of_le hlt (le_trans hpow hle)) (lt_irrefl 4)

/-- Sequential `routerThenId_framedTriple` and `idThenRouter_framedTriple` verification with
3-word `(ℕ × ℕ × ℕ)` register encoding on `tabInitState`. -/
private theorem test_router_id_sequential :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rpDt : RouterEvalParams := ⟨1, dp, tp⟩
    let p₁ : Memory.Prog (ℕ × ℕ × ℕ) := do
      let r₁ ← routerRoundGenProg (rpDt, 11)
      let r₂ ← idCompressorGenProg (tp, (14, 5))
      pure (r₁, r₂)
    let p₂ : Memory.Prog ℕ := do
      let r₁ ← idCompressorGenProg (tp, (14, 5))
      let r₂ ← routerRoundGenProg (rpDt, 11)
      pure (r₁.1 + r₂)
    WordEncoding.encode ((Memory.spec 0).clientResult tabInitState p₁) = ![8, 7, 5] ∧
    (Memory.spec 0).clientResult tabInitState p₂ = 15 := by
  intro dp tp rpDt p₁ p₂
  have hrDt := tabInit_routerValid_dt
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hft₁ := routerThenId_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 16) (U_I := 64) (rp := rpDt) (zR := ⟨11, by decide⟩) (tp_id := tp) (xL' := 14)
    (zI := ⟨5, by decide⟩) (s₀ := tabInitState) Prod.mk
    hrDt (fun h0 => absurd rfl h0) (fun h0 => absurd rfl h0) htw tabInitState_spec.1
    (by decide) (by decide) (by decide) tabInitState_spec.2.2.1
    (by simp [routerScratchSet, rpDt]) (by simp [routerScratchSet, rpDt])
    (fun _ => idCompressorGenProg (tp, (14, 5))) (fun _ _ => rfl)
  have hft₂ := idThenRouter_framedTriple (w := 16) (totalBitsI := 77) (t_stepI := 1)
    (U_I := 64) (U_R := 16) (tp_id := tp) (xL' := 14) (zI := ⟨5, by decide⟩) (rp := rpDt)
    (zR := ⟨11, by decide⟩) (s₀ := tabInitState) (fun x r₂ => x + r₂)
    htw tabInitState_spec.1 (by decide) (by decide) (by decide) tabInitState_spec.2.2.1 hrDt
    (fun h0 => absurd rfl h0) (fun h0 => absurd rfl h0)
    (Set.Ico_disjoint_Ico.mpr (by
      dsimp only [tp, rpDt, dp]
      decide))
    (by simp [routerClmulSet, rpDt]) (fun r₁ => routerRoundGenProg (rpDt, 11)) (fun _ _ => rfl)
  obtain ⟨_, _, _, hr₁, _⟩ := framedTriple_iff.mp hft₁
  obtain ⟨_, _, _, hr₂, _⟩ := framedTriple_iff.mp hft₂
  rw [clientResult_width] at hr₁ hr₂
  have hdt8 := tabInit_dt_eval_8
  have htri9 := tabInit_tri_eval_9
  constructor
  · rw [hr₁, hdt8, htri9, show 14 ^^^ 9 = 7 from rfl]
    funext i
    fin_cases i <;> rfl
  · rw [hr₂, hdt8, htri9]
    decide

/-- Sequential `routerThenId_framedTriple` and `idThenRouter_framedTriple` verification in the
trinomial regime (`usesDoubleTab = 0`) with non-empty `routerScratchSet` and `routerClmulSet`. -/
private theorem test_router_id_sequential_trinomial :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rpTri : RouterEvalParams := ⟨0, dp, tp⟩
    let p₁ : Memory.Prog (ℕ × ℕ × ℕ) := do
      let r₁ ← routerRoundGenProg (rpTri, 5)
      let r₂ ← idCompressorGenProg (tp, (14, 5))
      pure (r₁, r₂)
    let p₂ : Memory.Prog ℕ := do
      let r₁ ← idCompressorGenProg (tp, (14, 5))
      let r₂ ← routerRoundGenProg (rpTri, 5)
      pure (r₁.1 + r₂)
    WordEncoding.encode ((Memory.spec 0).clientResult tabInitState p₁) = ![9, 7, 5] ∧
    (Memory.spec 0).clientResult tabInitState p₂ = 16 := by
  intro dp tp rpTri p₁ p₂
  have hrTri : RouterRoundValid 16 77 1 rpTri tabInitState := tabInit_routerValid_tri
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hft₁ := routerThenId_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (U_I := 64) (rp := rpTri) (zR := ⟨5, by decide⟩) (tp_id := tp) (xL' := 14)
    (zI := ⟨5, by decide⟩) (s₀ := tabInitState) Prod.mk
    hrTri (fun _ => by decide) (fun _ => by decide) htw tabInitState_spec.1
    (by decide) (by decide) (by decide) tabInitState_spec.2.2.1
    (by simpa only [routerScratchSet, rpTri, ite_eq_right (by decide : (0 : ℕ) ≠ 1)] using
      triScratch_disjoint_stream htw)
    (by simpa only [routerScratchSet, rpTri, ite_eq_right (by decide : (0 : ℕ) ≠ 1)] using
      triScratch_disjoint_clmul htw)
    (fun _ => idCompressorGenProg (tp, (14, 5))) (fun _ _ => rfl)
  have hft₂ := idThenRouter_framedTriple (w := 16) (totalBitsI := 77) (t_stepI := 1)
    (U_I := 64) (U_R := 64) (tp_id := tp) (xL' := 14) (zI := ⟨5, by decide⟩) (rp := rpTri)
    (zR := ⟨5, by decide⟩) (s₀ := tabInitState) (fun x r₂ => x + r₂)
    htw tabInitState_spec.1 (by decide) (by decide) (by decide) tabInitState_spec.2.2.1 hrTri
    (fun _ => by decide) (fun _ => by decide)
    (by simpa only [routerStreamSet, rpTri, ite_eq_right (by decide : (0 : ℕ) ≠ 1)] using
      triScratch_disjoint_stream htw)
    (by simpa only [routerClmulSet, rpTri, ite_eq_right (by decide : (0 : ℕ) ≠ 1)] using
      triScratch_disjoint_clmul htw)
    (fun _ => routerRoundGenProg (rpTri, 5)) (fun _ _ => rfl)
  obtain ⟨_, _, _, hr₁, _⟩ := framedTriple_iff.mp hft₁
  obtain ⟨_, _, _, hr₂, _⟩ := framedTriple_iff.mp hft₂
  rw [clientResult_width] at hr₁ hr₂
  have hrt9 : routerRoundEval 16 1 64 rpTri tabInitState.mem hrTri.deg_eq ⟨5, by decide⟩ = 9 := by
    dsimp only [routerRoundEval, rpTri]
    rw [dite_eq_right (by decide)]
    exact tabInit_tri_eval_9
  constructor
  · rw [hr₁, hrt9, tabInit_tri_eval_9, show 14 ^^^ 9 = 7 from rfl]
    funext i
    fin_cases i <;> rfl
  · rw [hr₂, hrt9, tabInit_tri_eval_9]
    decide

private theorem trinomialStep_eight_eq_one {sOut : ℕ} (hs : sOut = 1 ∨ sOut = 4) :
    trinomialStep 8 sOut = 1 := by
  have hle : Nat.clog 2 (max 8 2) ≤ 3 := Nat.clog_le_of_le_pow (by decide)
  have hlt : 2 < Nat.clog 2 (max 8 2) :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      (lt_of_lt_of_le (by decide) (Nat.le_pow_clog Nat.one_lt_two (max 8 2)))
  have ht : trinomialTargetBits 8 sOut = max 3 sOut := by
    rw [trinomialTargetBits]
    omega
  rw [trinomialStep, ht, trinomialStepAux, trinomialStepAux]
  rcases hs with rfl | rfl
  · decide
  · decide

private theorem trinomialStep_router_eq_one :
    trinomialStep (smallLayoutTree.routerRightUniv 1) (smallLayoutTree.branchBits 1) = 1 := by
  rw [show smallLayoutTree.routerRightUniv 1 = 8 by decide,
    show smallLayoutTree.branchBits 1 = 1 by decide]
  exact trinomialStep_eight_eq_one (Or.inl rfl)

private theorem trinomialStep_id_eq_one :
    trinomialStep (smallLayoutTree.idCompRightUniv 1) (smallLayoutTree.idBits 1) = 1 := by
  rw [show smallLayoutTree.idCompRightUniv 1 = 8 by decide,
    show smallLayoutTree.idBits 1 = 4 by decide]
  exact trinomialStep_eight_eq_one (Or.inr rfl)

private theorem smallLayoutTree_rt_vp :
    let tpRt : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 20, 1⟩
    TrinomialParamsValid 16 133
      (trinomialStep (smallLayoutTree.routerRightUniv 1) (smallLayoutTree.branchBits 1))
      tpRt tabInitState := by
  have hfr := tabInitState_spec.2.1
  rw [trinomialStep_router_eq_one]
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    hfr.symm ▸ (by decide : 1 + packedWords 133 1 16 ≤ 26), by decide,
    hfr.symm ▸ (by decide : 10 + packedWords (2 ^ (2 * 2)) (2 * 2) 16 ≤ 26), by decide,
    hfr.symm ▸ (by decide : 18 + packedWords (6 * 3) 1 16 ≤ 26), by decide,
    Or.inl (by decide), Or.inl (by decide)⟩

/-- `RouterLevelAgree`, `IdLevelAgree`, `RouterLevelLayout`, and `IdLevelLayout` realization bridge
on `smallLayoutTree` and `tabInitState`. -/
private theorem test_level_layout_bridge :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tpRt : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 20, 1⟩
    let tpId : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rp : RouterEvalParams := ⟨0, dp, tpRt⟩
    Disjoint (routerScratchSet 16 rp) (routerStreamSet 16 133 rp) ∧
    Disjoint (routerScratchSet 16 rp) (routerClmulSet 16 rp) ∧
    Fits 16 (2 * 3 ^ trinomialStep (smallLayoutTree.idCompRightUniv 1)
      (smallLayoutTree.idBits 1)) ∧
    (∃ (hr : RouterLevelLayout smallLayoutTree 1 1 13 1 16 133 rp tabInitState),
      (smallLayoutTree.routerRound 1 (extractRouterSeed smallLayoutTree 1 1 13 1 16
        tabInitState.mem) ⟨5, by decide⟩).val =
        routerRoundEval 16 (trinomialStep (smallLayoutTree.routerRightUniv 1)
          (smallLayoutTree.branchBits 1)) (smallLayoutTree.routerRightUniv 1) rp tabInitState.mem
          (routerLevelLayout_valid hr).deg_eq ⟨5, by decide⟩) ∧
    (∃ (hi : IdLevelLayout smallLayoutTree 1 1 13 1 16 77 tpId tabInitState),
      (FeistelPerm.idCompressorRound (smallLayoutTree.idBits 1)
        (smallLayoutTree.idCompRightUniv 1)
        (extractIdSeed smallLayoutTree 1 1 13 1 16 tabInitState.mem) ⟨5, by decide⟩).val =
        (trinomialPolyHash (trinomialStep (smallLayoutTree.idCompRightUniv 1)
          (smallLayoutTree.idBits 1)) tpId.kDeg (smallLayoutTree.idCompRightUniv 1) tpId.sOut
          (extractTrinomialSeed tpId.streamBase tpId.seedBitOff tpId.cEff tpId.halfLimbs tpId.kDeg
            (trinomialStep (smallLayoutTree.idCompRightUniv 1) (smallLayoutTree.idBits 1)) 16
            hi.vp.two_mul_halfLimbs_mul_cEff tabInitState.mem) ⟨5, by decide⟩).val ∧
      tpId.halfLimbs = effHalfLimbs 1
        (trinomialStep (smallLayoutTree.idCompRightUniv 1) (smallLayoutTree.idBits 1))) := by
  intro dp tpRt tpId rp
  have hstepRt := trinomialStep_router_eq_one
  have hstepId := trinomialStep_id_eq_one
  have hvpId : TrinomialParamsValid 16 77
      (trinomialStep (smallLayoutTree.idCompRightUniv 1) (smallLayoutTree.idBits 1))
      tpId tabInitState := by
    rw [hstepId]
    exact trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hrlay : RouterLevelLayout smallLayoutTree 1 1 13 1 16 133 rp tabInitState :=
    { uses_iff := ⟨fun h => by simp [rp] at h, fun h => absurd h smallLayoutTree_not_dt⟩
      dt_eq := fun h => absurd h smallLayoutTree_not_dt
      tri_agree := fun _ =>
        { stream_eq := rfl, off_eq := rfl,
          cEff_eq := by
            rw [hstepRt]
            decide,
          kDeg_eq := by
            rw [FeistelPerm.childRouterHalfInd_eq]
            decide,
          sOut_eq := by decide }
      dt_bounds := fun h => absurd h smallLayoutTree_not_dt
      tri_vp := fun _ => smallLayoutTree_rt_vp
      tri_tab := fun _ => tabInitState_spec.1 }
  have hilay : IdLevelLayout smallLayoutTree 1 1 13 1 16 77 tpId tabInitState :=
    { vp := hvpId, tab := tabInitState_spec.1, stream_eq := rfl, off_eq := rfl,
      cEff_eq := by
        rw [hstepId]
        decide,
      kDeg_eq := rfl, sOut_eq := by decide }
  have hrval := routerLevelLayout_valid hrlay
  exact ⟨hrval.scratch_disjoint_stream, hrval.scratch_disjoint_clmul,
    idLevelLayout_fit_deg hilay,
    ⟨hrlay, routerRound_eq_extractRouterSeed hrlay.toRouterLevelAgree hrval.deg_eq ⟨5, by decide⟩⟩,
    ⟨hilay, idCompressor_eq_extractIdSeed hilay.toTrinomialLevelAgree
      hilay.vp.two_mul_halfLimbs_mul_cEff ⟨5, by decide⟩, hilay.half_eq⟩⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

end
