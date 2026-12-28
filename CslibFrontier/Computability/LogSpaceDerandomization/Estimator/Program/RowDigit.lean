/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowEstimate
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowOutput
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedReads

/-!
# The row digit procedure

The digits of a row call (`cappedRowRead`) are zero unless the port has a position after the cut
(`cappedPositionRead`): a valid frame and port, the source mask, the capacity, the position of the
ordinal and, for a correction row, the exposure filter. With a position, they are the guarded row
estimate (`rowEstimateDigit`) of the task as the estimator reads it, over the row output, the
incoming gate and the terminal multiplier (`cappedRowOperand`). So the row digit procedure gates
the estimate procedure of `rowEstimate_digitProc` on a test of the cut (the private
`cappedRowRead_eq` states this split).

## Main definitions

* `RowCallData.estimateTask`: the task of a stored call as the estimator reads it.
* `cappedOperandRead`: the operands of the row estimate on a stored call.
* `cappedFitRead`: the fit of the terminal at the position of a stored call.

## Main results

* `abs_streamVal_cappedOperandRead_le`: the operands are in `[-1, 1]` for all reads.
* `rowDigit_digitProc`: from the cut test, the fit test and the procedures of the three operands,
  the gated estimate is a row digit procedure (`RowDigitProc`).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits

variable (P : ℕ) [Fact P.Prime]

/-- The task of a stored call as the estimator reads it: through the task over the input field
if the frame is valid, and the stored task otherwise. Both have the stored kind, preparation bit,
stage and exponents. -/
@[expose] noncomputable def RowCallData.estimateTask (r : RowCallData concreteParams.m) :
    RowTaskData concreteParams.m :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t then
    .ofTask (r.task.toTask (P := P) (HP := concreteParams) h.1 h.2)
  else r.task

/-- The operands of the row estimate of a stored call at cursor `z`, at its position after the
cut (`0` without one). A call that stores an invalid frame or a port of at least `N` reads zero. -/
@[expose] noncomputable def cappedOperandRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : NarrowOutputInput → ℕ → Dig :=
  if h : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N then
    cappedRowOperand read p N ζBits ηBits c margin (r.task.toTask h.1 h.2.1) r.clock
      (toEnv P r.environment) ⟨r.port, h.2.2⟩ z
      ((cappedPositionRead P read p N ζBits ηBits c margin precision K r z).getD 0)
  else fun _ _ => zeroDig

/-- The operands of the row estimate, with the row output of the stored task over the operands
`rowOutputInput`. -/
private noncomputable def rowOperands (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : NarrowOutputInput → ℕ → Dig
  | .row => (r.task.outputExpr (c + 4 + margin + 3) c ζBits concreteParams.k).digits
      (rowOutputInput P read p N ζBits ηBits c margin r z)
  | i => cappedOperandRead P read p N ζBits ηBits c margin precision K r z i

variable {P}

/-- A position after the cut is the position of the ordinal. -/
private theorem encodedPos_of_cappedPos {read : DescriptorRead concreteParams.m}
    {p : EstimatorParams} {N ζBits ηBits c margin precision K M : ℕ}
    {τ : RowTask P concreteParams} {σ : Environment P 3} {x y : ZMod P} {i : Fin N}
    (h : cappedPos read p N ζBits ηBits c margin precision K τ M σ x i = some y) :
    encodedPos read p N ζBits ηBits c margin τ M σ x i.val = some y := by
  unfold cappedPos at h
  dsimp only at h
  split_ifs at h
  all_goals first | exact (Option.filter_eq_some_iff.1 h).1 | exact h | simp at h

/-- **The row digits by the cut.** The row digits of a stored call are the row estimate of its
task over the operands of the row output (`rowOperands`) where the cut leaves a position, and
zero elsewhere. -/
private theorem cappedRowRead_eq (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
    (N ζBits ηBits c margin precision K : ℕ) (r : RowCallData concreteParams.m) (z t : ℕ) :
    cappedRowRead P read p N ζBits ηBits c margin precision K r z t =
      if (cappedPositionRead P read p N ζBits ηBits c margin precision K r z).isSome then
        rowEstimateDigit ((r.estimateTask P).estimateRequest P concreteParams.k p.A r.clock
          (ofEnv (toEnv P r.environment))
          ((cappedPositionRead P read p N ζBits ηBits c margin precision K r z).getD 0) t)
          (rowOperands P read p N ζBits ηBits c margin precision K r z)
      else zeroDig := by
  unfold cappedRowRead cappedPositionRead
  by_cases hv : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t ∧
      r.port < N
  swap
  · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv)]
    rfl
  have hv' : r.task.frame.source ≠ r.task.frame.terminal ∧ r.task.frame.a ≤ r.task.frame.t :=
    ⟨hv.1, hv.2.1⟩
  rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]
  rcases hq : cappedPos read p N ζBits ηBits c margin precision K (r.task.toTask hv.1 hv.2.1)
    r.clock (toEnv P r.environment) (z : ZMod P) ⟨r.port, hv.2.2⟩ with _ | y
  · simp [cappedRowDigits, hq]
  simp only [cappedRowDigits, hq, Option.elim_some, Option.map_some, Option.isSome_some,
    ↓reduceIte, Option.getD_some]
  rw [show r.estimateTask P = .ofTask (r.task.toTask hv.1 hv.2.1) from
    dite_eq_left_of_eq_true (eq_true hv')]
  congr 1
  funext i t'
  cases i
  · have he : encodedPos read p N ζBits ηBits c margin (r.task.toTask hv.1 hv.2.1) r.clock
        (toEnv P r.environment) (z : ZMod P) r.port = some y := encodedPos_of_cappedPos hq
    have hout : (RowTaskData.ofTask (r.task.toTask (P := P) hv.1 hv.2.1)).outputExpr
        (c + 4 + margin + 3) c ζBits concreteParams.k =
        r.task.outputExpr (c + 4 + margin + 3) c ζBits concreteParams.k := by
      rw [RowTaskData.outputExpr_eq_select, RowTaskData.outputExpr_eq_select]
      rfl
    have hin : rowOutputInput P read p N ζBits ηBits c margin r z =
        (encodedStreams read p N ζBits ηBits c margin (r.task.toTask hv.1 hv.2.1) r.clock
          (toEnv P r.environment) z).rowOutputOperand (encodedPos read p N ζBits ηBits c margin
          (r.task.toTask hv.1 hv.2.1) r.clock (toEnv P r.environment) z) concreteParams.K
          (NormalizedMoments.compatibleCapacity concreteParams.K 1 0) (some y) := by
      funext i
      simp only [rowOutputInput, RowCallData.taskRead, dite_eq_left_of_eq_true (eq_true hv'), he]
    simp only [cappedRowOperand, RetentionInputDigits.rowOutputDigits, rowOperands, hout, hin]
  all_goals simp only [rowOperands, cappedOperandRead, dite_eq_left_of_eq_true (eq_true hv),
    cappedPositionRead, hq, Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]

/-- The fit of the terminal of a stored call at cursor `z`: the terminal test of the task as the
estimator reads it, at its position after the cut (`0` without one). -/
@[expose] noncomputable def cappedFitRead (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) : Bool :=
  (r.estimateTask P).frame.terminalFits P concreteParams.m (r.estimateTask P).frame.t []
    (ofEnv (toEnv P r.environment))
    ((cappedPositionRead P read p N ζBits ηBits c margin precision K r z).getD 0)

omit [Fact (Nat.Prime P)] in
/-- The task as the estimator reads it has the stored kind, preparation bit, stage and
exponents. -/
private theorem estimateTask_fields (r : RowCallData concreteParams.m) :
    (r.estimateTask P).kind = r.task.kind ∧ (r.estimateTask P).prep = r.task.prep ∧
      (r.estimateTask P).stage = r.task.stage ∧ (r.estimateTask P).frame.a = r.task.frame.a ∧
      (r.estimateTask P).frame.u = r.task.frame.u := by
  unfold RowCallData.estimateTask
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The operands are in `[-1, 1]`** for all reads: the row output by
`RowTaskData.abs_streamVal_outputExpr_digits_le`, and the gate and the multiplier as cutoffs
(`coSwitch`), whose digits are those of a clipped sum, or the constant one. -/
theorem abs_streamVal_cappedOperandRead_le (read : DescriptorRead concreteParams.m)
    (p : EstimatorParams) (N ζBits ηBits c margin precision K : ℕ)
    (r : RowCallData concreteParams.m) (z : ℕ) (i : NarrowOutputInput) :
    |streamVal fun t => (cappedOperandRead P read p N ζBits ηBits c margin precision K r z i
      t).val| ≤ 1 := by
  unfold cappedOperandRead
  split_ifs
  swap
  · exact abs_streamVal_zeroDig
  cases i with
  | row =>
    simp only [cappedRowOperand, RetentionInputDigits.rowOutputDigits]
    exact RowTaskData.abs_streamVal_outputExpr_digits_le _ _ _ _ _ _
  | gate =>
    obtain ⟨v, q, a, b, h⟩ := NumExpr.exists_add_eq_coSwitch (ι := Unit) (1 / 128) (1 / 64) 0
      (.leaf ())
    simp only [cappedRowOperand, columnGateFromRankDigits, columnGateExpr, h]
    exact NumExpr.abs_streamVal_digits_add_le _ _ _ _ _
  | multiplier =>
    simp only [cappedRowOperand, RowCallData.columnMultiplierDigits]
    cases (RowTaskData.ofTask _).multiplierCount concreteParams.k with
    | none => exact NumExpr.abs_streamVal_digits_le (e := .const 1 1) ⟨le_rfl, one_pos⟩
    | some n =>
      obtain ⟨v, q, a, b, h⟩ := exists_add_eq_exprγ 0 (detectorMaxExpr n)
      simp only [columnMultiplierExpr, h]
      exact NumExpr.abs_streamVal_digits_add_le _ _ _ _ _

variable {Q : WithCalls} {w : List Bool} {W G pl : ℕ}

/-- **The row digit procedure.** Let `d` gate the estimate procedure `V.top` of
`rowEstimate_digitProc` on the test `tcut` of a position after the cut. Let the leaf `row` answer
the row output of the stored task over the operands `rowOutputInput`, the other two leaves the
gate and the multiplier of `cappedOperandRead` (both in `[-1, 1]`,
`abs_streamVal_cappedOperandRead_le`), and `tfit` the fit `cappedFitRead` of the terminal at the
position, each at every budget `M` with need `α * M + c₁`, and each only where the cut leaves a
position and `rowEstimate_digitProc` calls it: at open estimates, the leaves where the preparation
bit, the score kind or the fit holds (the gate and the multiplier for corrections), `tfit` where
neither of the first two holds. With the six registers that the tests read below `2 ^ s`, `d` is a
row digit procedure, with need `α * M` plus a constant. -/
theorem rowDigit_digitProc {V : RowEstimateProcs} {A : RowArgIdx} {Y : RowCallIdx}
    {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
    {N ζBits ηBits c margin precision K d tcut J J' D α c₁ n B s : ℕ} {Ok : List ℕ → Prop}
    (hV : V.Wired Q A pl concreteParams.m concreteParams.k p.A)
    (hd : Q.body d = gateBody tcut V.top)
    (hcut : ∀ M, TestProc Q w W G pl tcut (fun g => Ok g ∧ g.getD A.budget 0 = M)
      (fun g => (cappedPositionRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)).isSome) J' n)
    (hrow : ∀ M, DigitProc Q w W G pl (V.lf .row) (fun g => ((Ok g ∧ g.getD A.budget 0 = M) ∧
      (cappedPositionRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true) ∧
      estimateOpen A concreteParams.m concreteParams.k p.A Y g = true ∧
      ((A.call concreteParams.m Y g).task.prep || (A.call concreteParams.m Y g).task.kind.isScore ||
        cappedFitRead (P := P) read p N ζBits ηBits c margin precision K
          (A.call concreteParams.m Y g)
          (Y.curAt g)) = true)
      (fun g t => (((A.call concreteParams.m Y g).task.outputExpr (c + 4 + margin + 3) c ζBits
        concreteParams.k).digits (rowOutputInput P read p N ζBits ηBits c margin
          (A.call concreteParams.m Y g) (Y.curAt g)) t).val) J D (α * M + c₁))
    (hop : ∀ i, i ≠ .row → ∀ M, DigitProc Q w W G pl (V.lf i)
      (fun g => ((Ok g ∧ g.getD A.budget 0 = M) ∧
        (cappedPositionRead P read p N ζBits ηBits c margin precision K
          (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true) ∧
        estimateOpen A concreteParams.m concreteParams.k p.A Y g = true ∧
        ((A.call concreteParams.m Y g).task.prep ||
          (A.call concreteParams.m Y g).task.kind.isScore ||
          cappedFitRead (P := P) read p N ζBits ηBits c margin precision K
            (A.call concreteParams.m Y g)
            (Y.curAt g)) = true ∧
        (A.call concreteParams.m Y g).task.kind.isCorrection = true)
      (fun g t => (cappedOperandRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g) i t).val) J D (α * M + c₁))
    (hfit : ∀ M, TestProc Q w W G pl V.tfit (fun g => ((Ok g ∧ g.getD A.budget 0 = M) ∧
      (cappedPositionRead P read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true) ∧
      estimateOpen A concreteParams.m concreteParams.k p.A Y g = true ∧
      ((A.call concreteParams.m Y g).task.prep ||
        (A.call concreteParams.m Y g).task.kind.isScore) = false)
      (fun g => cappedFitRead (P := P) read p N ζBits ηBits c margin precision K
        (A.call concreteParams.m Y g) (Y.curAt g)) J' n)
    (hsm : ∀ g, Ok g → ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u,
      A.budget], g.getD r 0 < 2 ^ s)
    (hpl : ∀ r ∈ [A.task.kind, A.task.roles, A.task.stage, A.task.a, A.task.u, A.budget],
      pl ≠ r)
    (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W) (hB : J / 4 + 24 ≤ B) (hWs : 2 * (2 * s + 1) ≤ W)
    (hJ : J' + exprNeed narrowOutputExpr ≤ J) :
    RowDigitProc P Q w W G pl d Ok Y A read p J' D α
      (c₁ + exprCost D narrowOutputExpr + n + 20) N ζBits ηBits c margin precision K := by
  intro M
  have hW12 : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ W :=
    (by decide : 2 * (Turing.MultiTapeTM.encNat 12).length + 1 ≤ 36).trans (by omega)
  have hest := rowEstimate_digitProc (P := P) (b := α * M + c₁)
    (Ok := fun g => (Ok g ∧ g.getD A.budget 0 = M) ∧ (cappedPositionRead P read p N ζBits ηBits c
      margin precision K (A.call concreteParams.m Y g) (Y.curAt g)).isSome = true)
    (τf := fun g => (A.call concreteParams.m Y g).estimateTask P)
    (σf := fun g => ofEnv (toEnv P (A.call concreteParams.m Y g).environment))
    (yf := fun g => (cappedPositionRead P read p N ζBits ηBits c margin precision K
      (A.call concreteParams.m Y g) (Y.curAt g)).getD 0)
    (op := fun g => rowOperands P read p N ζBits ηBits c margin precision K
      (A.call concreteParams.m Y g) (Y.curAt g)) hV
    (fun g _ => estimateTask_fields _) (fun i => ?_) (fun g _ _ _ _ i => ?_) (hfit M)
    (fun g h j hj => (hcut M g h.1 j hj _ rfl).choose_spec.1.fits_start.1)
    (fun g h => hsm g h.1.1) hpl hD hW hB hWs hJ
  · refine ((gateBody_digitProc hd (hcut M) hest (fun _ _ _ => isSignedStream_val _)
      hW12).mono (by omega)).congr fun g h => ?_
    funext t
    rw [cappedRowRead_eq]
    split_ifs <;> rfl
  · cases i
    · exact (hrow M).of_imp fun g h => ⟨h.1, h.2.1, h.2.2.1⟩
    · exact (hop .gate nofun M).of_imp fun g h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.resolve_left nofun⟩
    · exact (hop .multiplier nofun M).of_imp fun g h =>
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.resolve_left nofun⟩
  · cases i
    · exact RowTaskData.abs_streamVal_outputExpr_digits_le _ _ _ _ _ _
    all_goals exact abs_streamVal_cappedOperandRead_le _ _ _ _ _ _ _ _ _ _ _ _

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
