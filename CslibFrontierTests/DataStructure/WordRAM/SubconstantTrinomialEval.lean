/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `TrinomialEvalProg`

Tests `TrinomialEvalProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* unconditional concrete ground-term witness instantiating `TrinomialParamsValid` (with
  `ClmulTabRep` built by `initClmulTabGenProg_framedTriple`, `t_step = 1`, `c_eff = 1 < b_tri = 2`,
  `halfLimbs = 3`, `k_deg ∈ {0, 1, 2}`, `zVal = 0` and nonzero `zVal`, `s_out = 0` and
  `s_out = 4`), verifying `evalTrinomialGenProg_framedTriple`,
  `extractTrinomialSeed_eq_trinomialBitsEquiv`, `extractTrinomialSeed_congr`,
  `Memory.WellFormed 16`, cost bounds, and outside-frame sentinels;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
  `realizesBounded_evalTrinomialGen`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Base memory layout on `[0, 26)` with sentinels at `0` (`555`) and `25` (`999`), bitstream
words at `[1, 8)` (covering 77 bits: `packedWords 77 1 16 = 7`), Four-Russians `clmul` table
slice at `[10, 16)` (`packedWords 16 4 16 = 6`), and scratch slice at `[18, 22)`
(`packedWords 18 1 16 = 4`). -/
@[expose] def baseMem (a : ℕ) : ℕ :=
  if a = 0 then 555
  else if a = 1 then 40960
  else if a = 2 then 24611
  else if a = 3 then 50696
  else if a = 4 then 1
  else if a = 5 then 192
  else if a = 25 then 999
  else 0

/-- Initial state after populating `ClmulTabRep 10 2 16` via `initClmulTabGenProg`. -/
@[expose] noncomputable def tabInitState : Memory.State :=
  (Memory.spec 0).clientState ⟨baseMem, 26⟩ (initClmulTabGenProg (2, clmulLayout 10 2 16))

/-- `baseMem` on `[0, 26)` satisfies `Memory.WellFormed 16`. -/
theorem baseMem_wellFormed : Memory.WellFormed 16 ⟨baseMem, 26⟩ :=
  ⟨by decide, fun a => by
    dsimp only [Fits, baseMem]
    split_ifs <;> decide⟩

/-- Initial `ClmulTabRep 10 2 16`, frontier, well-formedness, and untouched-cell specification
for `tabInitState`. -/
theorem tabInitState_spec :
    ClmulTabRep 10 2 16 tabInitState.mem ∧ tabInitState.frontier = 26 ∧
    Memory.WellFormed 16 tabInitState ∧
    (∀ a < 26, ¬(10 ≤ a ∧ a < 16) → tabInitState.mem a = baseMem a) := by
  have hpk : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have h := initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 10) (b_tri := 2)
    (s₀ := ⟨baseMem, 26⟩) baseMem_wellFormed
    (by change 10 + packedWords 16 4 16 ≤ 26; decide)
  obtain ⟨_, _, hmod, hfr, hwf, hrep⟩ := framedTriple_iff.mp h
  rw [clientState_width] at hfr hwf hrep hmod
  refine ⟨hrep, hfr, hwf, fun a ha hnot => hmod.2 a ha ?_⟩
  simp only [Set.mem_Ico, hpk]
  omega

/-- Concrete `TrinomialParamsValid 16 77 1` witness on `tabInitState` at `seedBitOff`
whenever `seedBitOff + kDeg * 6 ≤ 77` and `sOut < 16`. -/
theorem trinomial_witness_valid_at {seedBitOff kDeg sOut : ℕ}
    (hsb : seedBitOff + kDeg * 6 ≤ 77) (hs : sOut < 16) :
    let tp : TrinomialEvalParams := ⟨16, 1, seedBitOff, 10, 2, 18, 1, 3, kDeg, sOut⟩
    TrinomialParamsValid 16 77 1 tp tabInitState := by
  intro tp
  dsimp only [tp]
  have hfr := tabInitState_spec.2.1
  have hpk77 : packedWords 77 1 16 = 7 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hpk18 : packedWords (6 * 3) 1 16 = 4 := by decide
  refine ⟨rfl, by decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, ?_, hs, ?_, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (by dsimp only; rw [hpk77]; decide),
    Or.inl (by dsimp only; rw [hpk16]; decide)⟩
  · change kDeg < 2 ^ 16
    omega
  · dsimp only
    rw [show 2 * 3 ^ 1 = 6 from rfl]
    omega
  · dsimp only
    rw [hfr, hpk77]
    decide
  · dsimp only
    rw [hpk77]
    decide
  · dsimp only
    rw [hfr, hpk16]
    decide
  · dsimp only
    rw [hpk16]
    decide
  · dsimp only
    rw [hfr, hpk18]
    decide
  · dsimp only
    rw [hpk18]
    decide

/-- Concrete `TrinomialParamsValid 16 77 1` witness on `tabInitState` for `kDeg ≤ 2` and
`sOut < 16`. -/
theorem trinomial_witness_valid {kDeg sOut : ℕ} (hk : kDeg ≤ 2) (hs : sOut < 16) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, kDeg, sOut⟩
    TrinomialParamsValid 16 77 1 tp tabInitState :=
  trinomial_witness_valid_at (by omega) hs

/-- Explicit degree-2 evaluation formula for `trinomialPolyHash 1 2 U sOut θ z`. -/
theorem trinomialPolyHash_deg2_val {U sOut : ℕ} (θ : Fin 2 → Fin (2 ^ 6)) (z : Fin U)
    (hz : z.val < 2 ^ 6) :
    (trinomialPolyHash 1 2 U sOut θ z).val =
      (reduceTrinomialCode 1 (clmul (θ 1).val z.val) ^^^ (θ 0).val) &&& (2 ^ sOut - 1) := by
  rw [val_trinomialPolyHash]
  congr 1
  dsimp only [trinomialPolyEval, polynomialHash]
  rw [Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [pow_zero, mul_one,
    show (AdjoinRoot.mk (trinomial 1) (polyOfCode z.val)) ^ 1 =
      AdjoinRoot.mk (trinomial 1) (polyOfCode z.val) from pow_one _,
    add_comm, TrinomialField.val_equivFin_add, TrinomialField.val_equivFin_mul]
  simp only [Equiv.apply_symm_apply, TrinomialField.val_equivFin_mk_polyOfCode 1 hz]

/-- Ground-term values `(29, 4)` of the degree-2 seed extracted from `tabInitState`. -/
theorem extractSeed_k2_val :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 hdeg tabInitState.mem
    (θ 0).val = 29 ∧ (θ 1).val = 4 := by
  intro hdeg θ
  have hmem : ∀ a, 1 ≤ a → a < 1 + packedWords 77 1 16 → tabInitState.mem a = baseMem a :=
    fun a h1 h2 => tabInitState_spec.2.2.2 a (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega) (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega)
  have hcon := extractTrinomialSeed_congr (streamBase := 1) (seedBitOff := 13) (c_eff := 1)
    (L₀ := 3) (k_deg := 2) (t_step := 1) (w := 16) (totalBits := 77) (hdeg := hdeg)
    (by decide) (by decide) hmem
  dsimp only [θ]
  rw [hcon]
  constructor <;> decide

/-- Concrete degree-2 polynomial evaluation at `z = 5` yielding `9`. -/
theorem eval_poly_5_eq_9 :
    (reduceTrinomialCode 1 (clmul 4 5) ^^^ 29) &&& (2 ^ 4 - 1) = 9 := by
  change (reduceTrinomialCode 1 (clmul 4 5) ^^^ 29) &&& 15 = 9
  rw [clmul_step, show (5 >>> 1) = 2 from rfl, clmul_step, show (2 >>> 1) = 1 from rfl,
    clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
  decide

private theorem extractSeed_k1_0 :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    (extractTrinomialSeed 1 13 1 3 1 1 16 hdeg tabInitState.mem 0).val = 29 := by
  intro hdeg
  have hmem : ∀ a, 1 ≤ a → a < 1 + packedWords 77 1 16 → tabInitState.mem a = baseMem a :=
    fun a h1 h2 => tabInitState_spec.2.2.2 a (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega) (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega)
  have hcon := extractTrinomialSeed_congr (streamBase := 1) (seedBitOff := 13) (c_eff := 1)
    (L₀ := 3) (k_deg := 1) (t_step := 1) (w := 16) (totalBits := 77) (hdeg := hdeg)
    (by decide) (by decide) hmem
  rw [hcon]
  change (extractTrinomialSeed 1 13 1 3 1 1 16 hdeg baseMem 0).val = 29
  decide

private theorem tri_eval_case {kDeg sOut zVal : ℕ} (hk : kDeg ≤ 2) (hs : sOut < 16)
    (hz : zVal < 2 ^ 6) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, kDeg, sOut⟩
    let s' := (Memory.spec 0).clientState tabInitState (evalTrinomialGenProg (tp, zVal))
    memoryCost (evalTrinomialGenProg (tp, zVal)) tabInitState ≤ trinomialEvalCost 3 kDeg ∧
    s'.frontier = 26 ∧ Memory.WellFormed 16 s' ∧ s'.mem 0 = 555 ∧ s'.mem 25 = 999 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tp, zVal)) =
      (trinomialPolyHash 1 kDeg 64 sOut
        (extractTrinomialSeed 1 13 1 3 kDeg 1 16 rfl tabInitState.mem) ⟨zVal, hz⟩).val := by
  intro tp s'
  have hvp := trinomial_witness_valid hk hs
  have hft := evalTrinomialGenProg_framedTriple hvp tabInitState_spec.2.2.1 tabInitState_spec.1
    (z := ⟨zVal, hz⟩) (hz.trans (by decide)) hz (by decide)
  obtain ⟨_, hcost_w, hmod, hr, hfr, hwf⟩ := framedTriple_iff.mp hft
  have hcost :
      memoryCost (evalTrinomialGenProg (tp, zVal)) tabInitState ≤ trinomialEvalCost 3 kDeg :=
    (memoryCost_eq_totalCost 16 _ _).symm ▸ hcost_w
  rw [clientResult_width] at hr
  rw [clientState_width] at hmod hfr hwf
  have hs'_fr : s'.frontier = 26 := hfr.trans tabInitState_spec.2.1
  have hm0 : s'.mem 0 = 555 := by
    have hfr0 : 0 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod.2 0 hfr0 (by simp [triScratchSet]),
      tabInitState_spec.2.2.2 0 (by decide) (by omega)]
    decide
  have hm25 : s'.mem 25 = 999 := by
    have hfr25 : 25 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod.2 25 hfr25 (by simp only [triScratchSet, Set.mem_Ico]; decide),
      tabInitState_spec.2.2.2 25 (by decide) (by omega)]
    decide
  exact ⟨hcost, hs'_fr, hwf, hm0, hm25, hr⟩

/-- Behavioral verification of `evalTrinomialGenProg` across `k_deg ∈ {0, 1, 2}`, `zVal = 0` and
nonzero `zVal = 5`, `s_out = 0` and `s_out = 4`, with `c_eff = 1 < b_tri = 2`, plus
`extractTrinomialSeed_eq_trinomialBitsEquiv`. -/
theorem test_trinomial_eval_boundaries_and_nonzero :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    let θ₂ := extractTrinomialSeed 1 13 1 3 2 1 16 hdeg tabInitState.mem
    let tpK0 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 0, 4⟩
    let tpK1 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 1, 4⟩
    let tpS0 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 0⟩
    let tpK2 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    θ₂ = trinomialBitsEquiv 2 1 (extractBits 1 13 (2 * (2 * 3 ^ 1)) 16 tabInitState.mem) ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK0, 5)) = 0 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK1, 5)) = 13 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpS0, 5)) = 0 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK2, 0)) = 13 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK2, 5)) = 9 := by
  intro hdeg θ₂ tpK0 tpK1 tpS0 tpK2
  have heq := extractTrinomialSeed_eq_trinomialBitsEquiv (streamBase := 1) (seedBitOff := 13)
    (c_eff := 1) (L₀ := 3) (k_deg := 2) (t_step := 1) (w := 16) (by decide) hdeg tabInitState.mem
  have c0 := tri_eval_case (kDeg := 0) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have c1 := tri_eval_case (kDeg := 1) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have cs0 := tri_eval_case (kDeg := 2) (sOut := 0) (zVal := 5) (by decide) (by decide) (by decide)
  have cz0 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 0) (by decide) (by decide) (by decide)
  have cz5 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  obtain ⟨hθ0, hθ1⟩ := extractSeed_k2_val
  refine ⟨heq, ?_, ?_, ?_, ?_, ?_⟩
  · have hz0 : (TrinomialField.equivFin 1 0).val = 0 := by
      have h := TrinomialField.val_equivFin_add 1 0 0
      rw [add_zero, Nat.xor_self] at h
      exact h
    rw [c0.2.2.2.2.2, val_trinomialPolyHash]
    dsimp only [trinomialPolyEval, polynomialHash]
    simp only [Fin.sum_univ_zero, hz0]
    decide
  · rw [c1.2.2.2.2.2, val_trinomialPolyHash]
    dsimp only [trinomialPolyEval, polynomialHash]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one, Equiv.apply_symm_apply, extractSeed_k1_0]
    decide
  · rw [cs0.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide)]
    simp
  · rw [cz0.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide), hθ0]
    simp only [clmul_zero_right]
    decide
  · rw [cz5.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide), hθ0, hθ1]
    exact eval_poly_5_eq_9

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizesBounded_evalTrinomialGen` on `(tpK2, 5)`. -/
theorem test_native_trinomial_execWithin :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 11 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (tp, 5) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (tp, 5)) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 9 ∧ y.regs f = 26 ∧ y.mem 0 = 555 ∧ y.mem 25 = 999 ∧ y ≠ x := by
  intro tp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ :=
    runNativeShared realizesBounded_evalTrinomialGen.toRealizes
  have hvp := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hpre : EvalTrinomialPre 16 (tp, 5) tabInitState :=
    ⟨77, 1, hvp, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := evalTrinomialGenProg_framedTriple (U := 64) hvp tabInitState_spec.2.2.1
    tabInitState_spec.1 (z := ⟨5, by decide⟩) (by decide) (by decide) (by decide)
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (tp, 5) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hr_eq : y.regs (res 0) = 9 := (hout 0).trans (by
    rw [clientResult_width]; exact test_trinomial_eval_boundaries_and_nonzero.2.2.2.2.2)
  have hst :
      memoryState f y =
        (Memory.spec 0).clientState tabInitState (evalTrinomialGenProg (tp, 5)) := by
    rw [hm, clientState_width]
  have hc0 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans hc0.2.1
  have hm0 : y.mem 0 = 555 := (congrArg (fun st => st.mem 0) hst).trans hc0.2.2.2.1
  have hm25 : y.mem 25 = 999 := (congrArg (fun st => st.mem 25) hst).trans hc0.2.2.2.2.1
  exact ⟨r, C * (memoryCost (evalTrinomialGenProg (tp, 5)) tabInitState + 1), f, src, res, c, x, y,
    hnw, hsrc, hinit, hm_x, hex, hr_eq, hfr_y, hm0, hm25,
    ne_of_reg_ne_init hinit hr_eq (by decide) (by rw [tabInitState_spec.2.1]; decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

end
