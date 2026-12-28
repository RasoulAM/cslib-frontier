/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowOutputDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.BinOutputDigits

/-!
# Task selection for the row output expression

The task kind selects a score, preparation, plain bin, copy bin, or correction
expression. All of these branches return a stream in the same port-value unit.
The auxiliary score used by the incoming gate retains its unit-interval scale.

## Main definitions

* `RowTaskData.outputExpr`: the row output expression of a stored task.
* `RowTaskData.outputCode`, `binCode`: two small codes that select the expression, from the kind
  and the preparation bit, and from the bin exponent and the stage.
* `selectOutputExpr`, `selectEntryExpr`: the expression of the two codes, and the entry of its
  row decoder.

## Main results

* `RowTaskData.outputExpr_eq_select`: the expression of a task is the expression of its codes.
* `selectOutputExpr_unit`, `selectEntryExpr_spec`: the selected unit outputs and decoder entries
  are normalized on operands in `[-1, 1]`, and plain except for the correction entry.
* `RowTaskData.abs_streamVal_outputExpr_digits_le`: the digits of the expression of a task are
  in `[-1, 1]` on any streams.
* `RowTaskData.outputExpr_spec`: the expression computes the task's row function.
* `RetentionInputDigits.taskOutputDigits_value`: on the streams of a clamped row, its digits
  represent the row function of the task.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.RowCompression Cslib.SignedDigitStream
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow

/-- Select the row expression using the stored task and fixed constants. -/
def RowTaskData.outputExpr {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds : ℕ) :
    NumExpr RowOutputInput :=
  let score := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .score)
  let prep := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s .preparation)
  let bin routing := rowDecoderExpr s ζBits
    (binEntryExpr s c rounds m (decide (τ.frame.a = 0)) routing)
  let corr := rowDecoderExpr s ζBits (correctionEntryExpr s c rounds)
  match τ.kind, τ.prep with
  | .score _, _ => score
  | _, true => prep
  | .bin, false => bin .unrouted
  | .copyBin j, false => bin (copyBinRouting τ.stage τ.frame.a (decide (j = 0)))
  | .pilotCorr _, false | .corr _, false => corr

/-- The first code of the row output: score `0`, preparation `1`, plain bin `2`, copy bin of the
primary copy `3`, of another copy `4`, and correction `5`. -/
@[expose] def RowTaskData.outputCode {m : ℕ} : RowKind (Fin (m + 1)) → Bool → ℕ
  | .score _, _ => 0
  | _, true => 1
  | .bin, false => 2
  | .copyBin j, false => if j = 0 then 3 else 4
  | .pilotCorr _, false | .corr _, false => 5

/-- The second code of the row output, from the bin exponent `a` and the stage: the top bin `0`,
and otherwise the routing case of a copy bin: uniform `1`, transition `2`, primary only `3`. -/
@[expose] def binCode (a stage : ℕ) : ℕ :=
  if a = 0 then 0 else if a ≤ stage + 1 then 1 else if a = stage + 2 then 2 else 3

/-- The routing of a copy bin of the second code `k`. -/
@[expose] def binCodeRouting (k : ℕ) (primary : Bool) : BinRouting :=
  if k ≤ 1 then .uniform else if k = 2 then .transition primary else .onlyPrimary primary

/-- The entry of the row decoder for the first code `j` and the second code `k`: for `j` from `2`
to `4` a bin entry routed by the two codes, and the correction entry for larger `j`. -/
@[expose] def selectEntryExpr (m s c rounds j k : ℕ) : NumExpr RowOutputInput :=
  let bin routing := binEntryExpr s c rounds m (decide (k = 0)) routing
  match j with
  | 2 => bin .unrouted
  | 3 => bin (binCodeRouting k true)
  | 4 => bin (binCodeRouting k false)
  | _ => correctionEntryExpr s c rounds

/-- The row output expression of the first code `j` and the second code `k`. -/
@[expose] def selectOutputExpr (m s c ζBits rounds j k : ℕ) : NumExpr RowOutputInput :=
  match j with
  | 0 => .mul (.const 1 (2 ^ c)) (unitRowExpr s .score)
  | 1 => .mul (.const 1 (2 ^ c)) (unitRowExpr s .preparation)
  | _ => rowDecoderExpr s ζBits (selectEntryExpr m s c rounds j k)

/-- **The expression of a task is the expression of its codes.** -/
theorem RowTaskData.outputExpr_eq_select {m : ℕ} (τ : RowTaskData m) (s c ζBits rounds : ℕ) :
    τ.outputExpr s c ζBits rounds = selectOutputExpr m s c ζBits rounds
      (outputCode τ.kind τ.prep) (binCode τ.frame.a τ.stage) := by
  have htop : decide (τ.frame.a = 0) = decide (binCode τ.frame.a τ.stage = 0) := by
    unfold binCode
    split_ifs <;> simp_all
  have hroute (p : Bool) : copyBinRouting τ.stage τ.frame.a p =
      binCodeRouting (binCode τ.frame.a τ.stage) p := by
    unfold copyBinRouting binCodeRouting binCode
    split_ifs <;> first | rfl | omega
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp only [outputExpr, outputCode, selectOutputExpr, selectEntryExpr, hk, hp, htop]
  next j =>
    by_cases hj : j = 0 <;> simp [hj, hroute]

/-- The concrete parameters run more than `2048` iterations. -/
private theorem concrete_k_gt : (2048 : ℝ) < concreteParams.k := by
  have h := concreteParams.div_θ_lt_k (by norm_num)
  rw [show concreteParams.L = 1 from concrete_L _ _,
    show concreteParams.θ = 1 / (128 * 16) from concrete_θ _ _] at h
  norm_num at h
  exact_mod_cast h

/-- A power of two room for the rounds bounds the entries. -/
private theorem entryCap_le_of_rounds {s : ℕ} (h : concreteParams.k + 2 ≤ 2 ^ s) :
    max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ s := by
  have hk := concrete_k_gt
  have h' : (concreteParams.k : ℝ) + 2 ≤ 2 ^ s := by exact_mod_cast h
  unfold entryCap
  exact max_le (by linarith) (by linarith)

/-- A power of two room for twice the atom cutoff is room for twice the entries. -/
private theorem entryCap_le_of_atomCap {c : ℕ}
    (h : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    2 * max (entryCap concreteParams) 16 ≤ (2 : ℝ) ^ c := by
  have hk := concrete_k_gt
  have hQ := concreteParams.le_Q concreteParams.toHierarchyParams.atomCap
  have hθ₂ := concreteParams.θ₂_lt
  have hk1 := le_max_left ((concreteParams.k : ℝ) + 1) concreteParams.θ₂
  unfold HierarchyParams.atomCap at hQ h
  unfold entryCap
  rw [max_eq_left (by linarith)]
  linarith

/-- For the codes `j ≥ 2`, the expression is the row decoder of the selected entry. -/
theorem selectOutputExpr_of_two_le (m s c ζBits rounds : ℕ) {j : ℕ} (k : ℕ) (hj : 2 ≤ j) :
    selectOutputExpr m s c ζBits rounds j k =
      rowDecoderExpr s ζBits (selectEntryExpr m s c rounds j k) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

/-- **The unit outputs of the codes `j ≤ 1`** are plain, and normalized on operands in
`[-1, 1]`. -/
theorem selectOutputExpr_unit (m s c ζBits rounds : ℕ) {j : ℕ} (k : ℕ) (hj : j ≤ 1)
    {a : RowOutputInput → ℝ} (hx : |a .first| ≤ 1) (hr : |a .rank| ≤ 1) :
    (selectOutputExpr m s c ζBits rounds j k).Plain (fun _ => True) ∧
      (selectOutputExpr m s c ζBits rounds j k).Valid a := by
  have hc : (NumExpr.const 1 (2 ^ c) : NumExpr RowOutputInput).Valid a :=
    ⟨one_le_pow₀ (by decide), by positivity⟩
  interval_cases j
  · exact ⟨⟨trivial, plain_unitRowExpr s .score⟩, hc, (unitRowExpr_spec s .score hx hr).1⟩
  · exact ⟨⟨trivial, plain_unitRowExpr s .preparation⟩, hc,
      (unitRowExpr_spec s .preparation hx hr).1⟩

/-- **The entries of the codes `j ≥ 2`** are normalized and at most `1 / 2` in absolute value on
operands in `[-1, 1]`, and plain for `j ≤ 4`. -/
theorem selectEntryExpr_spec (s c : ℕ) {j : ℕ} (k : ℕ) (hj : 2 ≤ j) {a : RowOutputInput → ℝ}
    (hx : |a .first| ≤ 1) (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    let entry := selectEntryExpr concreteParams.m s c concreteParams.k j k
    entry.Valid a ∧ |entry.eval a| ≤ 1 / 2 ∧ (j ≤ 4 → entry.Plain fun _ => True) := by
  have hbin (routing : BinRouting) :=
    binEntryExpr_valid s c k routing hx (entryCap_le_of_rounds hrounds)
      (entryCap_le_of_atomCap hcQ)
  match j, hj with
  | 2, _ => exact ⟨(hbin _).1, (hbin _).2, fun _ => plain_binEntryExpr _ _ _ _ _ _⟩
  | 3, _ => exact ⟨(hbin _).1, (hbin _).2, fun _ => plain_binEntryExpr _ _ _ _ _ _⟩
  | 4, _ => exact ⟨(hbin _).1, (hbin _).2, fun _ => plain_binEntryExpr _ _ _ _ _ _⟩
  | j + 5, _ =>
    have h := correctionEntryExpr_spec s c hx hrounds hcQ
    exact ⟨h.1, h.2.1, fun h5 => absurd h5 (by omega)⟩

/-- **The digits of the expression of a task are in `[-1, 1]`** on any streams: the unit outputs
are a constant in `[0, 1]` times a row function (`abs_streamVal_unitRowExpr_digits_le`), and the
row decoder of the other codes is a scaled sum, whose digits are clipped. -/
theorem RowTaskData.abs_streamVal_outputExpr_digits_le {m : ℕ} (τ : RowTaskData m)
    (s c ζBits rounds : ℕ) (x : RowOutputInput → ℕ → Dig) :
    |streamVal fun t => ((τ.outputExpr s c ζBits rounds).digits x t).val| ≤ 1 := by
  rw [RowTaskData.outputExpr_eq_select]
  rcases Nat.lt_or_ge (outputCode τ.kind τ.prep) 2 with hj | hj
  · have hc : |streamVal fun t => ((NumExpr.const 1 (2 ^ c) : NumExpr RowOutputInput).digits x
        t).val| ≤ 1 := NumExpr.abs_streamVal_digits_le ⟨one_le_pow₀ (by decide), by positivity⟩
    interval_cases h : outputCode τ.kind τ.prep
    · exact NumExpr.abs_streamVal_digits_mul_le _ hc (abs_streamVal_unitRowExpr_digits_le _ _ _)
    · exact NumExpr.abs_streamVal_digits_mul_le _ hc (abs_streamVal_unitRowExpr_digits_le _ _ _)
  obtain ⟨v, r, a, b, h⟩ := exists_add_eq_rowDecoderExpr s ζBits
    (selectEntryExpr m s c rounds (outputCode τ.kind τ.prep) (binCode τ.frame.a τ.stage))
  rw [selectOutputExpr_of_two_le _ _ _ _ _ _ hj, h]
  exact NumExpr.abs_streamVal_digits_add_le _ _ _ _ _

/-- The selected expression gives the task's row function on the final signals and rank.
The second-signal unit includes the exact dyadic sensitivity of the estimator. -/
theorem RowTaskData.outputExpr_spec {P : ℕ} (τ : RowTask P concreteParams)
    (p : EstimatorParams) (s c ζBits : ℕ) {a : RowOutputInput → ℝ}
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) (ha : ∀ i, |a i| ≤ 1)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c) :
    let expr := (ofTask τ).outputExpr s c ζBits concreteParams.k
    expr.Valid a ∧
      (2 : ℝ) ^ c * expr.eval a =
        taskFn p τ (2 ^ s * a .first) (2 ^ s * a .second) (2 ^ s * a .rank) := by
  let x := (2 : ℝ) ^ s * a .first
  let q := (2 : ℝ) ^ s * a .rank
  have hdecoded (entry : NumExpr RowOutputInput) (φ : ℝ → ℝ) h :=
    rowDecoderExpr_value s c ζBits hζ (entry := entry) φ h (ha .second) (ha .rank)
  have hunit (kind : UnitRowOutput) :
      let expr := NumExpr.mul (.const 1 (2 ^ c)) (unitRowExpr s kind)
      expr.Valid a ∧ (2 : ℝ) ^ c * expr.eval a = (unitRowExpr s kind).eval a := by
    obtain ⟨hv, -⟩ := unitRowExpr_spec s kind (ha .first) (ha .rank)
    refine ⟨⟨⟨one_le_pow₀ (by decide), by positivity⟩, hv⟩, ?_⟩
    simp only [NumExpr.eval, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ c ≠ 0), one_mul]
  have hscore : (unitRowExpr s .score).eval a = concreteParams.ϕ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .score (ha .first) (ha .rank)).2
  have hprep : (unitRowExpr s .preparation).eval a =
      polynomialPrepCutoff4 concreteParams.θ x * concreteParams.ρ q :=
    (unitRowExpr_spec s .preparation (ha .first) (ha .rank)).2
  have hbin (symbol : Option (Fin (concreteParams.m + 1))) :=
    let routing := symbol.elim BinRouting.unrouted fun j =>
      copyBinRouting τ.stage τ.frame.a (decide (j = 0))
    let entry := binEntryExpr s c concreteParams.k concreteParams.m (decide (τ.frame.a = 0)) routing
    let route := symbol.elim (fun _ : ℝ => 1) (copyRoute concreteParams τ.stage)
    hdecoded entry (binFn concreteParams τ.frame.a route)
      (binEntryExpr_spec s c τ.stage τ.frame.a symbol (ha .first)
        (entryCap_le_of_rounds hrounds) (entryCap_le_of_atomCap hcQ))
  have hcorr := hdecoded (correctionEntryExpr s c concreteParams.k)
    concreteParams.toHierarchyParams.atomCutoff
    (correctionEntryExpr_spec s c (ha .first) hrounds hcQ)
  cases hk : τ.kind <;> cases hp : τ.prep <;>
    simp only [outputExpr, ofTask, RowFrameData.ofFrame, hk, hp, taskFn, RowTask.entryFn] <;>
    first
    | exact ⟨(hunit .score).1, (hunit .score).2.trans hscore⟩
    | exact ⟨(hunit .preparation).1, (hunit .preparation).2.trans hprep⟩
    | exact hbin none
    | exact hbin (some _)
    | exact hcorr

/-- The selected task's digit stream on the clamped row and its retained positions, a
normalised stream. Column gates and the table-budget guard are applied by the caller. Only the
default, the first signals of the listed positions and both signals of the queried position are
read. -/
theorem RetentionInputDigits.taskOutputDigits_value {ι : Type*} (x : RetentionInputDigits ι)
    {P : ℕ} (τ : RowTask P concreteParams) (p : EstimatorParams)
    (s c ζBits : ℕ) {mask : Finset ι} {z : ℝ} {w : ι → Fin 2 → ℝ}
    {pos : ℕ → Option ι} {K count : ℕ}
    (hlist : PosList mask z w count pos) (hK : 0 < K) (hz0 : 0 ≤ z)
    (hnorm : ∀ i < count, ∀ y, pos i = some y → streamVal (fun t => (x.entry y 0 t).val) ≤ 1)
    (hw : ∀ i < count, ∀ y, pos i = some y →
      (2 : ℝ) ^ s * streamVal (fun t => (x.entry y 0 t).val) = w y 0)
    (hzNorm : |streamVal (fun t => (x.oldDefault t).val)| ≤ 1)
    (hz : (2 : ℝ) ^ s * streamVal (fun t => (x.oldDefault t).val) = z)
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹)
    (hrounds : concreteParams.k + 2 ≤ 2 ^ s)
    (hcQ : 2 * concreteParams.Q concreteParams.toHierarchyParams.atomCap ≤ (2 : ℝ) ^ c)
    (y : ι) (hy : ∀ i, |streamVal (fun t => (x.entry y i t).val)| ≤ 1)
    (hy' : ∀ i, (2 : ℝ) ^ s * streamVal (fun t => (x.entry y i t).val) = w y i) :
    let expr := (RowTaskData.ofTask τ).outputExpr s c ζBits concreteParams.k
    |streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val)| ≤ 1 ∧
      (2 : ℝ) ^ c * streamVal (fun t => (x.rowOutputDigits expr pos K count (some y) t).val) =
        taskFn p τ (w y 0) (w y 1) (firstRank mask K z w) := by
  intro expr
  obtain ⟨hrNorm, hr⟩ :=
    x.finalRankDigits_spec hlist hK (by positivity) hz0 hnorm hw hzNorm hz
  let a i := streamVal fun t => (x.rowOutputOperand pos K count (some y) i t).val
  have ha (i : RowOutputInput) : |a i| ≤ 1 := by
    cases i
    · exact hy 0
    · exact hy 1
    · exact hrNorm
  obtain ⟨hvalid, hval⟩ := RowTaskData.outputExpr_spec τ p s c ζBits hζ ha hrounds hcQ
  unfold RetentionInputDigits.rowOutputDigits
  rw [NumExpr.streamVal_digits _ hvalid]
  refine ⟨NumExpr.abs_eval_le_one hvalid, ?_⟩
  rw [hval, show (2 : ℝ) ^ s * a .first = _ from hy' 0,
    show (2 : ℝ) ^ s * a .second = _ from hy' 1, show (2 : ℝ) ^ s * a .rank = _ from hr]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
