/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.WordRAM.RegisterReduceRand

/-!
# Witness tests for randomized word-RAM three-register reduction

End-to-end checked witnesses for `CslibFrontier.Computability.WordRAM.RegisterReduceRand`:
1. `fiveRegRandCode_reduced`: lifts a `5`-register randomized structured snippet via both
   `compileCode_execRandBounded` and target-frontier-preserving `compileCode_execCodeDistBounded`.
2. `fiveRegRandCode_sameWidth_and_succWidth`: exercises `compileCode_execCodeDistBounded` in the
   same-width `subWidth = false`, `L < 2 ^ w` regime and `compileCode_execCodeDist_succ_width` at
   width `w + 1`.
3. `fiveRegRandProg_reduced`: lifts a `5`-register randomized flat program via
   `reduceProgram_iSup_halted_eq` and `reduceProgram_expectedTime_le_succ_width`.
-/

public section

namespace WordRAMRegisterReduceRandTests

open Cslib Cslib.WordRAM Cslib.WordRAM.FourRussians Cslib.WordRAM.RegisterReduce
open scoped ENNReal

/-- A `5`-register randomized structured program drawing uniformly from `{0, …, 3}` into register
`4`. -/
@[expose] def fiveRegRandCode : Code .standard 5 :=
  .seq (.op (.const 3 3)) (.rand 4 3)

/-- Output-state and step-count law of `fiveRegRandCode` from `Data.init []`. -/
@[expose] def fiveRegRandCodeLaw : ProbComp (Data 5 × ℕ) :=
  let x1 : Data 5 := (Data.init []).set 3 3
  do let z₁ ← pure (x1, 1)
     let z₂ ← (fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3
     pure (z₂.1, z₁.2 + z₂.2)

private theorem fiveRegRandCode_execRandBounded (L : ℕ) :
    ExecRandBounded 6 L fiveRegRandCode (.init []) fiveRegRandCodeLaw := by
  let x0 : Data 5 := .init []
  let x1 : Data 5 := x0.set 3 3
  have h1 : ExecRandBounded (B := .standard) 6 L (.op (.const 3 3)) x0 (pure (x1, 1)) :=
    .of_execBoundedExact (.op trivial (Data.put_of_fits (by decide : Fits 6 3)))
  have h2 : ExecRandBounded (B := .standard) 6 L (.rand 4 3) x1
      ((fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3) := by
    rw [map_eq_bind_pure_comp]
    exact ExecRandBounded.rand (B := .standard) (w := 6) (L := L)
      (dst := 4) (src := 3) (x := x1) (by decide)
  exact Cslib.Program.ExecRand.seq (I := boundedInstructionSet 6 L .standard 5)
    (evalRand := evalBoundedRandOp 6 L) (c₂ := Code.rand 4 3)
    (m₂ := fun _ => (fun k : Fin 4 => (x1.set 4 k.val, 1)) <$> ProbComp.unifFin 3)
    h1 fun _ hz => by
      cases OracleComp.eq_of_mem_supportWith_pure hz
      exact h2

/-- Randomized `ExecRandBounded` and `ExecCodeDistBounded` witness reducing `Fin 5 → Fin 3`. -/
theorem fiveRegRandCode_reduced :
    (∃ m', ExecRandBounded 7 (targetBound 1 5 (2 ^ 6))
        (compileCode exactAdditiveSimStandard true 0 5 fiveRegRandCode)
        (emb 1 0 5 0 (.init [] : Data 5)) m' ∧
      Prod.fst <$> m' = (emb 1 0 5 0 ∘ Prod.fst) <$> fiveRegRandCodeLaw ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        (dilation : ℝ≥0∞) * ProbComp.expect fiveRegRandCodeLaw (fun z => (z.2 : ℝ≥0∞))) ∧
    ExecCodeDistBounded 7 (targetBound 1 5 (2 ^ 6))
      (compileCode exactAdditiveSimStandard true 0 5 fiveRegRandCode)
      (emb 1 0 5 0 (.init [] : Data 5)) ((Prod.fst <$> fiveRegRandCodeLaw).eval.map (emb 1 0 5 0))
      ((dilation : ℝ≥0∞) * ProbComp.expect fiveRegRandCodeLaw (fun z => (z.2 : ℝ≥0∞))) := by
  have lay := FitsLayout.of_succWidth (r := 5) (w := 6) (base := 1) (off := 0) (slots := 5)
    (Nat.zero_add 5).le (by decide) (by decide)
  have hm := fiveRegRandCode_execRandBounded (2 ^ 6)
  exact ⟨compileCode_execRandBounded exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := true) (fun _ => widthSuccSpec_standard 6) lay hm,
    compileCode_execCodeDistBounded exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := true) (fun _ => widthSuccSpec_standard 6) lay (.of_execRandBounded hm)⟩

/-- Same-width (`subWidth = false`, `L = 16 < 2 ^ 6`) distributional witness via
`compileCode_execCodeDistBounded` and width-`w + 1` witness via
`compileCode_execCodeDist_succ_width`, alongside a negative check that no nonempty universal
`Op`-invariant can enforce `L = 16 < 2 ^ 6` across all `Op .standard 5`. -/
theorem fiveRegRandCode_sameWidth_and_succWidth :
    ExecCodeDistBounded 6 (targetBound 1 5 16)
      (compileCode exactAdditiveSimStandard false 0 5 fiveRegRandCode)
      (emb 1 0 5 0 (.init [] : Data 5)) ((Prod.fst <$> fiveRegRandCodeLaw).eval.map (emb 1 0 5 0))
      ((dilation : ℝ≥0∞) * ProbComp.expect fiveRegRandCodeLaw (fun z => (z.2 : ℝ≥0∞))) ∧
    ExecCodeDist 7
      (compileCode exactAdditiveSimStandard true 0 5 fiveRegRandCode)
      (emb 1 0 5 0 (.init [] : Data 5)) ((Prod.fst <$> fiveRegRandCodeLaw).eval.map (emb 1 0 5 0))
      ((dilation : ℝ≥0∞) * ProbComp.expect fiveRegRandCodeLaw (fun z => (z.2 : ℝ≥0∞))) ∧
    ¬ ∃ Inv : Data 5 → Prop, (∃ x, Inv x) ∧
        ∀ (o : Op .standard 5) x y, Inv x → o.eval 6 x = some y →
          o.BoundedAccess 16 x ∧ Inv y := by
  have lay : FitsLayout 5 (targetWidth false 6) 1 0 5 16 :=
    FitsLayout.of_bound (Nat.zero_add 5).le (by decide) (by decide)
  have hm := fiveRegRandCode_execRandBounded 16
  have hx0 : (Data.init [] : Data 5).Bounded 6 :=
    ⟨fun _ => by simp [Data.init, Fits], fun a => by cases a <;> simp [Data.init, Fits]⟩
  refine ⟨compileCode_execCodeDistBounded exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := false) (fun h => nomatch h) lay (.of_execRandBounded hm),
    compileCode_execCodeDist_succ_width exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (widthSuccSpec_standard 6) (Nat.zero_add 5).le (by decide) (by decide) hx0
      (.of_execRand hm.toExecRand),
    ?_⟩
  rintro ⟨Inv, ⟨x, hx⟩, hOp⟩
  have hconst : (Op.const (B := .standard) (r := 5) 0 16).eval 6 x = some (x.set 0 16) :=
    Data.put_of_fits (by decide : Fits 6 16)
  have hx1 : Inv (x.set 0 16) := (hOp (.const 0 16) x _ hx hconst).2
  have hstore : (Op.store (B := .standard) (r := 5) 0 0).eval 6 (x.set 0 16) =
      some ((x.set 0 16).write 16 16) := by
    simp [Op.eval, Data.set]
  have hbd : (Op.store (B := .standard) (r := 5) 0 0).BoundedAccess 16 (x.set 0 16) :=
    (hOp (.store 0 0) (x.set 0 16) _ hx1 hstore).1
  simp [Op.BoundedAccess, Data.set] at hbd

/-- A `5`-register randomized flat program drawing into register `4` and halting with it. -/
@[expose] def fiveRegRandProg : Program .standard 5 :=
  [.op (.const 3 3), .rand 4 3, .halt 4]

/-- Randomized flat-program halting-distribution and expected-time witness (`Fin 5 → Fin 3`),
exercising `reduceProgram_expectedTime_le_succ_width`. -/
theorem fiveRegRandProg_reduced (A : ℕ × Data 5 → Prop) :
    let p' := reduceProgram exactAdditiveSimStandard true fiveRegRandProg
    (⨆ T : ℕ, (evalRand 7 p' T (.init [])).toOuterMeasure (liftHaltedEvent 1 0 5 A)) =
      (⨆ T : ℕ, (evalRand 6 fiveRegRandProg T (.init [])).toOuterMeasure (haltedEvent A)) ∧
    RandFaultFree 7 p' (.init []) ∧
      expectedTime 7 p' (.init []) ≤
        (dilation : ℝ≥0∞) * expectedTime 6 fiveRegRandProg (.init []) + initBaseSteps := by
  let s0 : State 5 := .init []
  let s1 : State 5 := ⟨1, s0.data.set 3 3⟩
  have hpc0 : fiveRegRandProg[s0.pc]? = some (.op (.const 3 3)) := rfl
  have hpc1 : fiveRegRandProg[s1.pc]? = some (.rand 4 3) := rfl
  have hst0 := stepRand_op (w := 6) hpc0 (Data.put_of_fits (by decide : Fits 6 3))
  have hst1 := stepRand_rand_of_fits (w := 6) hpc1 (by simp [s1, Data.set, show Fits 6 3 by decide])
  have hst : ∀ t u, RandCfg.running u ∈ (evalRand 6 fiveRegRandProg t s0).support →
      u = s0 ∨ u = s1 ∨ ∃ k : Fin 4, u = ⟨2, s1.data.set 4 k.val⟩ := by
    intro t
    cases t with
    | zero => intro u hu; exact Or.inl (by simpa [evalRand] using hu)
    | succ t =>
      intro u hu
      simp only [evalRand, runRand_succ, hst0, pure_bind] at hu
      cases t with
      | zero => exact Or.inr (Or.inl (by simpa [runRand_zero, s1, s0, State.init] using hu))
      | succ t =>
        change RandCfg.running u ∈ (runRand 6 fiveRegRandProg (t + 1) (.running s1)).eval.support
          at hu
        rw [runRand_succ, hst1] at hu
        simp only [bind_assoc, pure_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hu
        rcases hu with ⟨k, _, hk⟩
        cases t with
        | zero => exact Or.inr (Or.inr ⟨k, by simpa [runRand_zero, s1] using hk⟩)
        | succ t =>
          have hpc2 : fiveRegRandProg[State.pc ⟨s1.pc + 1, s1.data.set 4 k.val⟩]? =
              some (.halt 4) := rfl
          simp [runRand_succ, stepRand_halt hpc2, runRand_halted] at hk
  have hb : RandAccessBounded 6 (2 ^ 6) fiveRegRandProg (.init []) := by
    intro t u hu
    rcases hst t u hu with rfl | rfl | ⟨k, rfl⟩
    · exact ⟨by simp [hst0], fun o hop => by cases hop; trivial⟩
    · exact ⟨by simp [hst1], fun o hop => by cases hop⟩
    · have hpc2 : fiveRegRandProg[State.pc ⟨2, s1.data.set 4 k.val⟩]? = some (.halt 4) := rfl
      exact ⟨by simp [stepRand_halt hpc2], fun o hop => by cases hop⟩
  have hff : RandFaultFree 6 fiveRegRandProg (.init []) := randFaultFree_of_accessBounded hb
  have hlay := FitsLayout.of_succWidth (r := 5) (w := 6) (base := 1) (off := 0) (slots := 5)
    (Nat.zero_add 5).le (by decide) (by decide)
  exact ⟨reduceProgram_iSup_halted_eq exactAdditiveSimStandard (hArity := arity_le_two_standard)
      (subWidth := true) (fun _ => widthSuccSpec_standard 6) hlay hb A,
    reduceProgram_expectedTime_le_succ_width exactAdditiveSimStandard
      (hArity := arity_le_two_standard) (widthSuccSpec_standard 6)
      (by decide) (by decide : InputFits 6 []) hff⟩

end WordRAMRegisterReduceRandTests
