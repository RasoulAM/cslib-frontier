/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.RothRuckensteinCZ
public import CslibFrontier.Computability.PolyTime.FieldOps.WeightedListDecoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# End-to-end binary-prime strict PPT Reed-Solomon list decoders

This module combines binary-field-size bivariate interpolation (`FieldOps.BivariateInterp`),
multi-symbol weighted soft-decision and list-recovery reductions (`FieldOps.WeightedListDecoding`),
and sample-driven Cantor-Zassenhaus Roth-Ruckenstein root finding (`FieldOps.RothRuckensteinCZ`) to
obtain end-to-end zero-error strict PPT decoders over prime fields `ZMod p` in binary modulus
encoding `encBinPrime`:

1. **Sample-driven `FieldOps` decoders (`rsDecodeOfSamples`, `gsSoftDecodeOfSamples`,
   `gsDecodeOfSamples`, `rsListRecoverOfSamples`)**: computable decoders over an arbitrary
   represented field `ops : FieldOps α` using support-only `k = 1` constant checking (independent of
   field size `q`), the impossible-threshold guard `softWeightSum pts < T`, and
   `FieldOps.rrRootsOfSamples` at `k ≠ 1`. On every `some rows`, membership is exact and list size
   satisfies the algebraic degree bound (`Lawful.mem_sudanDecodeOfSamples_iff`,
   `Lawful.mem_gsDecodeOfSamples_iff`, `Lawful.mem_gsSoftDecodeOfSamples_iff`,
   `Lawful.mem_rsListRecoverOfSamples_iff`).
2. **Automatic Cantor-Zassenhaus round count (`czRounds`)**: sets
   `rounds = 3 * (Nat.log 2 (k * d ^ 2 + 1) + 1 + secParam)` where `d = Q.length - 1` bounds the
   `Y`-degree of the computed interpolant `Q`, driving the tree-wide failure bound
   `k * d ^ 2 * (3 / 4) ^ rounds` strictly below `(1 / 2) ^ secParam`
   (`mul_three_fourths_pow_czRounds_lt`) unconditionally for all primes `p` (including `p = 2`).
3. **Binary-prime strict PPT decoders (`sudanDecodeBin`, `gsDecodeBin`, `gsSoftDecodeBin`,
   `rsListRecoverBin`)**: zero-error `Option`-returning `ProbComp` decoders over `ZMod p` with:
   - exact membership on every supported `some rows` (`mem_sudanDecodeBin_iff`,
     `mem_gsDecodeBin_iff`, `mem_gsSoftDecodeBin_iff`, `mem_rsListRecoverBin_iff`),
   - list-size bounds (`length_sudanDecodeBin_mul_le`, `length_gsDecodeBin_mul_le`,
     `length_gsSoftDecodeBin_mul_le`, `length_rsListRecoverBin_mul_le`),
   - unconditional failure probability `< (1 / 2) ^ secParam` (`sudanDecodeBin_none_lt`,
     `gsDecodeBin_none_lt`, `gsSoftDecodeBin_none_lt`, `rsListRecoverBin_none_lt`), and
   - uniform strict PPT certificates (`sudanDecodeBin_isPPT`, `gsDecodeBin_isPPT`,
     `gsSoftDecodeBin_isPPT`, `rsListRecoverBin_isPPT`) over documented `enc_structure` inputs
     `RSBinInput`, `RSSoftBinInput`, and `RSListRecoveryBinInput` using binary `encBinPrime`
     (polynomial in `(n, k, secParam, log p)` and unary soft weights `S₁`).

## Scope and boundaries

* This is an unregistered intermediate step toward `#13700` (deterministic binary extension field
  `F_{2^r}` decoding and results-registry updates follow separately).
* At the degenerate boundary `k = 1` with `T = 0` (or `e ≥ n`), support-only constant checking
  omits field elements absent from the received symbols to avoid `O(p)` output blowup; all four
  exactness theorems require the standard Sudan/Johnson/weighted inequalities, which force `1 ≤ T`.

## Main definitions

* `Cslib.FieldOps.encBinPrime`, `Cslib.FieldOps.encDecodedOption`: binary prime modulus and
  optional decoded coefficient-table encodings.
* `Cslib.FieldOps.unitWeightedPoints`, `Cslib.FieldOps.czRounds`: unit-weight hard-decision
  embedding and automatic Cantor-Zassenhaus round count.
* `Cslib.FieldOps.rsDecodeOfSamples`, `Cslib.FieldOps.gsSoftDecodeOfSamples`,
  `Cslib.FieldOps.gsDecodeOfSamples`, `Cslib.FieldOps.rsListRecoverOfSamples`: computable
  sample-driven zero-error decoders over `FieldOps`.
* `Cslib.FieldOps.sudanDecodeBin`, `Cslib.FieldOps.gsSoftDecodeBin`, `Cslib.FieldOps.gsDecodeBin`,
  `Cslib.FieldOps.rsListRecoverBin`: zero-error strict PPT binary-prime decoders over `ZMod p`.
* `Cslib.FieldOps.RSBinInput`, `Cslib.FieldOps.encRSBinInput`,
  `Cslib.FieldOps.RSSoftBinInput`, `Cslib.FieldOps.encRSSoftBinInput`,
  `Cslib.FieldOps.RSListRecoveryBinInput`, `Cslib.FieldOps.encRSListRecoveryBinInput`.

## Main results

* `Cslib.FieldOps.mul_three_fourths_pow_czRounds_lt`: strict failure-bound inequality for
  `czRounds`.
* `Cslib.FieldOps.Lawful.mem_sudanDecodeOfSamples_iff`,
  `Cslib.FieldOps.Lawful.mem_gsDecodeOfSamples_iff`,
  `Cslib.FieldOps.Lawful.mem_gsSoftDecodeOfSamples_iff`,
  `Cslib.FieldOps.Lawful.mem_rsListRecoverOfSamples_iff`, and corresponding `length_*_mul_le`
  bounds.
* `Cslib.FieldOps.sudanDecodeBin_none_lt`, `Cslib.FieldOps.gsDecodeBin_none_lt`,
  `Cslib.FieldOps.gsSoftDecodeBin_none_lt`, `Cslib.FieldOps.rsListRecoverBin_none_lt`.
* `Cslib.FieldOps.mem_sudanDecodeBin_iff`, `Cslib.FieldOps.mem_gsDecodeBin_iff`,
  `Cslib.FieldOps.mem_gsSoftDecodeBin_iff`, `Cslib.FieldOps.mem_rsListRecoverBin_iff`, and
  `length_*_mul_le`.
* `Cslib.FieldOps.sudanDecodeBin_isPPT`, `Cslib.FieldOps.gsDecodeBin_isPPT`,
  `Cslib.FieldOps.gsSoftDecodeBin_isPPT`, `Cslib.FieldOps.rsListRecoverBin_isPPT`.

## References

* Built on `CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp` (Samuel Schlesinger,
  Phillipp Schoppmann), `CslibFrontier.Computability.PolyTime.FieldOps.CantorZassenhaus` (Edward
  Lockhart, Samuel Schlesinger), `CslibFrontier.Computability.PolyTime.FieldOps.RothRuckensteinCZ`
  (Phillipp Schoppmann, Edward Lockhart, Samuel Schlesinger),
  `CslibFrontier.Computability.PolyTime.FieldOps.WeightedListDecoding`,
  `CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding`, and
  `CslibFrontier.Foundations.Data.Code.GuruswamiSudan` (Mayank Rathee, Samuel Schlesinger).
* [M. Sudan, *Decoding of Reed Solomon Codes beyond the Error-Correction Bound*][Sudan1997]
* [V. Guruswami, M. Sudan, *Improved Decoding of Reed-Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed-Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib.FieldOps

open Cslib.Probability Finset Polynomial Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Encodings, round count, and unit-weight embedding -/

/-- Binary encoding of a prime modulus, erasing the primality proof from the encoded word. -/
abbrev encBinPrime : {p : ℕ // p.Prime} ↪ List Bool :=
  ⟨fun p => encNat p.val, fun _ _ h => Subtype.ext (encNat.injective h)⟩

/-- Silent-option encoding of a framed decoded polynomial coefficient table
(`Option (List (List α))`). -/
abbrev encDecodedOption {α : Type} (encα : α ↪ List Bool) :
    Option (List (List α)) ↪ List Bool :=
  encSilentOption (encCoeffTable encα)

/-- Embed hard-decision `(point, symbol)` observations as unit-weight `WeightedPoint` entries. -/
@[expose] def unitWeightedPoints {α : Type} (pts : List (α × α)) : List (WeightedPoint α) :=
  pts.map fun p => ⟨p.1, p.2, 1⟩

/-- Empty list embeds to empty list under `unitWeightedPoints`. -/
@[simp, scoped grind =]
theorem unitWeightedPoints_nil {α : Type} :
    unitWeightedPoints ([] : List (α × α)) = [] := rfl

/-- Head pair embeds with weight `1` under `unitWeightedPoints`. -/
@[simp, scoped grind =]
theorem unitWeightedPoints_cons {α : Type} (p : α × α) (pts : List (α × α)) :
    unitWeightedPoints (p :: pts) = ⟨p.1, p.2, 1⟩ :: unitWeightedPoints pts := rfl

/-- `unitWeightedPoints` preserves list length. -/
@[simp, scoped grind =]
theorem length_unitWeightedPoints {α : Type} (pts : List (α × α)) :
    (unitWeightedPoints pts).length = pts.length :=
  List.length_map _

/-- Total weight of `unitWeightedPoints pts` equals `pts.length`. -/
@[simp, scoped grind =]
theorem softWeightSum_unitWeightedPoints {α : Type} (pts : List (α × α)) :
    softWeightSum (unitWeightedPoints pts) = pts.length := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    simp [ih]
    omega

/-- Sum of squared weights of `unitWeightedPoints pts` equals `pts.length`. -/
@[simp, scoped grind =]
theorem softWeightSqSum_unitWeightedPoints {α : Type} (pts : List (α × α)) :
    softWeightSqSum (unitWeightedPoints pts) = pts.length := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    simp [ih]
    omega

/-- `softDegreeBound` on `unitWeightedPoints pts` at threshold `pts.length - e` matches the
Johnson-radius Guruswami-Sudan degree bound. -/
theorem softDegreeBound_unitWeightedPoints {α : Type} (k e : ℕ) (pts : List (α × α)) :
    softDegreeBound k (pts.length - e) (unitWeightedPoints pts) =
      (pts.length * (k - 1) / ((pts.length - e) ^ 2 - pts.length * (k - 1)) + 1) *
        (pts.length - e) - 1 := by
  have hnot : ¬ pts.length < pts.length - e := Nat.not_lt.mpr (Nat.sub_le _ _)
  simp [softDegreeBound, softScale, hnot, mul_comm]

/-- Automatic Cantor-Zassenhaus round count `3 * (Nat.log 2 (k * d ^ 2 + 1) + 1 + secParam)`
ensuring failure probability strictly below `(1 / 2) ^ secParam` for dimension `k` and interpolant
`Y`-degree bound `d`. -/
@[expose] def czRounds (k d secParam : ℕ) : ℕ :=
  3 * (Nat.log 2 (k * d ^ 2 + 1) + 1 + secParam)

/-- The automatic round count `czRounds k d secParam` drives the tree-wide union bound
`k * d ^ 2 * (3 / 4) ^ rounds` strictly below `(1 / 2) ^ secParam` unconditionally for all `k`,
`d`, and `secParam`. -/
theorem mul_three_fourths_pow_czRounds_lt (k d secParam : ℕ) :
    (k * d ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ (czRounds k d secParam) <
      ((1 : ℝ≥0∞) / 2) ^ secParam := by
  set M := k * d ^ 2
  set l := Nat.log 2 (M + 1) + 1
  have h34_coe : ((3 : ℝ≥0∞) / 4) = (((3 : ℝ≥0) / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    rfl
  have h12_coe : ((1 : ℝ≥0∞) / 2) = (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    rfl
  have hM_coe : (k * d ^ 2 : ℝ≥0∞) = ((M : ℝ≥0) : ℝ≥0∞) := by
    simp [M]
  rw [hM_coe, h34_coe, h12_coe]
  norm_cast
  have hpow3 : ((3 : ℝ≥0) / 4) ^ 3 ≤ (1 : ℝ≥0) / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hstep1 : ((3 : ℝ≥0) / 4) ^ (czRounds k d secParam) ≤
      ((1 : ℝ≥0) / 2) ^ (l + secParam) := by
    rw [czRounds, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hpow3 _
  have hM_lt : (M : ℝ≥0) < (2 : ℝ≥0) ^ l := by
    have hnat : M < 2 ^ l :=
      (Nat.lt_succ_self M).trans (Nat.lt_pow_succ_log_self Nat.one_lt_two (M + 1))
    exact_mod_cast hnat
  have hprod_lt : (M : ℝ≥0) * ((1 : ℝ≥0) / 2) ^ l < 1 := by
    calc (M : ℝ≥0) * ((1 : ℝ≥0) / 2) ^ l
        < (2 : ℝ≥0) ^ l * ((1 : ℝ≥0) / 2) ^ l :=
          mul_lt_mul_of_pos_right hM_lt (by positivity)
      _ = ((2 : ℝ≥0) * ((1 : ℝ≥0) / 2)) ^ l := (mul_pow _ _ _).symm
      _ = 1 := by norm_num
  calc (M : ℝ≥0) * ((3 : ℝ≥0) / 4) ^ (czRounds k d secParam)
      ≤ (M : ℝ≥0) * ((1 : ℝ≥0) / 2) ^ (l + secParam) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = ((M : ℝ≥0) * ((1 : ℝ≥0) / 2) ^ l) * ((1 : ℝ≥0) / 2) ^ secParam := by
        rw [pow_add, mul_assoc]
    _ < 1 * ((1 : ℝ≥0) / 2) ^ secParam :=
        mul_lt_mul_of_pos_right hprod_lt (by positivity)
    _ = ((1 : ℝ≥0) / 2) ^ secParam := one_mul _

/-! ### Computable sample-driven zero-error `FieldOps` decoders -/

section SampleDecoders

variable {α : Type} [DecidableEq α]

/-- Sample-driven zero-error Reed-Solomon list decoder at radius `e` and multiplicity `m` over
`ops`. Uses support-only constant checking at `k = 1` (independent of `q`) and
`FieldOps.rrRootsOfSamples` on `ops.gsInterpolant m (k - 1) (m * (pts.length - e) - 1) pts` at
`k ≠ 1`, returning `none` if univariate splitting fails along the Roth-Ruckenstein tree. -/
@[expose] def rsDecodeOfSamples (ops : FieldOps α) (q k e m : ℕ) (samples : List α)
    (pts : List (α × α)) : Option (List (List α)) :=
  let wpts := unitWeightedPoints pts
  let T := pts.length - e
  if k = 1 then
    some (ops.filterWeightedScore T wpts (ops.supportConstCandidates wpts))
  else
    let Q := ops.gsInterpolant m (k - 1) (m * T - 1) pts
    (ops.rrRootsOfSamples q samples Q k).map (ops.filterWeightedScore T wpts)

/-- Sample-driven zero-error weighted soft-decision Guruswami-Sudan decoder over `ops`. Guards
impossible thresholds `softWeightSum pts < T` with `some []`, uses support-only constant checking
at `k = 1`, and delegates bivariate root finding at `k ≠ 1` to `FieldOps.rrRootsOfSamples`. -/
@[expose] def gsSoftDecodeOfSamples (ops : FieldOps α) (q k T : ℕ) (samples : List α)
    (pts : List (WeightedPoint α)) : Option (List (List α)) :=
  if softWeightSum pts < T then some []
  else if k = 1 then
    some (ops.filterWeightedScore T pts (ops.supportConstCandidates pts))
  else
    (ops.rrRootsOfSamples q samples (ops.softInterpolant k T pts) k).map
      (ops.filterWeightedScore T pts)

/-- When `softWeightSum pts < T`, `ops.gsSoftDecodeOfSamples` returns `some []` immediately. -/
@[simp, scoped grind =]
theorem gsSoftDecodeOfSamples_of_lt (ops : FieldOps α) (q k T : ℕ) (samples : List α)
    {pts : List (WeightedPoint α)} (hlt : softWeightSum pts < T) :
    ops.gsSoftDecodeOfSamples q k T samples pts = some [] := by
  simp [gsSoftDecodeOfSamples, hlt]

/-- Sample-driven zero-error Guruswami-Sudan decoder at Johnson radius `e`, reducing hard-decision
received pairs to unit-weight soft-decision decoding with threshold `pts.length - e`. -/
@[expose] def gsDecodeOfSamples (ops : FieldOps α) (q k e : ℕ) (samples : List α)
    (pts : List (α × α)) : Option (List (List α)) :=
  ops.gsSoftDecodeOfSamples q k (pts.length - e) samples (unitWeightedPoints pts)

/-- Sample-driven zero-error Reed-Solomon list recovery over `ops`, reducing coordinate symbol
lists to unit-weight soft-decision decoding with threshold `pts.length - e`. -/
@[expose] def rsListRecoverOfSamples (ops : FieldOps α) (q k e : ℕ) (samples : List α)
    (pts : List (RecoveryPoint α)) : Option (List (List α)) :=
  ops.gsSoftDecodeOfSamples q k (pts.length - e) samples (ops.recoveryWeightedPoints pts)

private theorem weightedScore_le_softWeightSum (ops : FieldOps α) (cs : List α)
    (pts : List (WeightedPoint α)) :
    ops.weightedScore cs pts ≤ softWeightSum pts := by
  induction pts with
  | nil => simp [weightedScore]
  | cons p pts ih =>
    dsimp only [weightedScore] at ih ⊢
    rw [List.filter_cons, softWeightSum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      omega
    · omega

private theorem filterWeightedScore_eq_gsSoftDecodeWith (ops : FieldOps α) (T : ℕ)
    (pts : List (WeightedPoint α)) (cands : List (List α)) :
    ops.filterWeightedScore T pts cands = ops.gsSoftDecodeWith (fun _ _ => cands) 2 T pts := by
  by_cases hlt : softWeightSum pts < T
  · rw [gsSoftDecodeWith, ite_eq_left hlt, filterWeightedScore, List.filter_eq_nil_iff]
    intro cs _
    have hle := ops.weightedScore_le_softWeightSum cs pts
    simp [show ¬ T ≤ ops.weightedScore cs pts by omega]
  · simp [gsSoftDecodeWith, hlt]

private theorem filterWeightedScore_support_eq_gsSoftDecodeWith (ops : FieldOps α) (T : ℕ)
    (pts : List (WeightedPoint α)) :
    ops.filterWeightedScore T pts (ops.supportConstCandidates pts) =
      ops.gsSoftDecodeWith (fun _ _ => []) 1 T pts := by
  by_cases hlt : softWeightSum pts < T
  · rw [gsSoftDecodeWith, ite_eq_left hlt, filterWeightedScore, List.filter_eq_nil_iff]
    intro cs _
    have hle := ops.weightedScore_le_softWeightSum cs pts
    simp [show ¬ T ≤ ops.weightedScore cs pts by omega]
  · simp [gsSoftDecodeWith, hlt]

end SampleDecoders

/-! ### Algebraic exactness and list-size bounds for sample-driven decoders -/

namespace Lawful

private theorem pair_injective_unitWeightedPoints {α : Type} {F : Type*} {toField : α → F}
    {pts : List (α × α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1) :
    Function.Injective fun i : Fin (unitWeightedPoints pts).length =>
      (toField (unitWeightedPoints pts)[i].point, toField (unitWeightedPoints pts)[i].symbol) := by
  intro i j heq
  have hi : i.val < pts.length := by simpa using i.isLt
  have hj : j.val < pts.length := by simpa using j.isLt
  have h1 : toField pts[i.val].1 = toField pts[j.val].1 := by
    have h := (Prod.mk.inj heq).1
    change toField (unitWeightedPoints pts)[i.val].point =
      toField (unitWeightedPoints pts)[j.val].point at h
    simpa only [unitWeightedPoints, List.getElem_map] using h
  exact Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) h1))

private theorem sum_unitWeightedPoints_eq_card {α : Type} {F : Type*} [Field F] [DecidableEq F]
    {toField : α → F} (pts : List (α × α)) (P : F[X]) :
    (∑ i ∈ {i : Fin (unitWeightedPoints pts).length |
        P.eval (toField (unitWeightedPoints pts)[i].point) =
          toField (unitWeightedPoints pts)[i].symbol},
        (unitWeightedPoints pts)[i].weight) =
      #{i : Fin pts.length | P.eval (toField pts[i].1) = toField pts[i].2} := by
  have hw1 : ∀ i : Fin (unitWeightedPoints pts).length, (unitWeightedPoints pts)[i].weight = 1 :=
    fun i => by
      change (unitWeightedPoints pts)[i.val].weight = 1
      simp only [unitWeightedPoints, List.getElem_map]
  rw [Finset.sum_eq_card_nsmul (b := 1) (fun i _ => hw1 i), smul_eq_mul, mul_one]
  refine Finset.card_bij (fun i _ => i.cast (length_unitWeightedPoints pts))
    (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ⟨j.cast (length_unitWeightedPoints pts).symm, ?_, by ext; rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change P.eval (toField (unitWeightedPoints pts)[i.val].point) =
      toField (unitWeightedPoints pts)[i.val].symbol at hi
    simp only [unitWeightedPoints, List.getElem_map] at hi
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change P.eval (toField (unitWeightedPoints pts)[j.val].point) =
      toField (unitWeightedPoints pts)[j.val].symbol
    simp only [unitWeightedPoints, List.getElem_map]
    exact hj

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
  {ops : FieldOps α} {toField : α → F} {q₀ : ℕ}

/-- Row-count bound for sample-driven weighted soft-decision decoding: every `some rows` output
satisfies `rows.length * (k - 1) ≤ softDegreeBound k T pts`. -/
theorem length_gsSoftDecodeOfSamples_mul_le [Fintype F] (h : ops.Lawful toField q₀)
    {k T : ℕ} {samples : List α} {pts : List (WeightedPoint α)} {rows : List (List α)}
    (hsome : ops.gsSoftDecodeOfSamples (Fintype.card F) k T samples pts = some rows) :
    rows.length * (k - 1) ≤ softDegreeBound k T pts := by
  unfold gsSoftDecodeOfSamples at hsome
  split_ifs at hsome with hlt hk1
  · injection hsome with hr
    subst hr
    simp
  · injection hsome with hr
    subst hr
    simp [hk1]
  · rw [Option.map_eq_some_iff] at hsome
    obtain ⟨roots, hrr, rfl⟩ := hsome
    have hrew : ops.filterWeightedScore T pts roots =
        ops.gsSoftDecodeWith (fun _ _ => roots) k T pts := by
      simp [gsSoftDecodeWith, hlt, hk1]
    rw [hrew]
    exact h.length_gsSoftDecodeWith_mul_le k T pts fun _ _ =>
      h.length_rrRootsOfSamples_le hrr

/-- **Zero-error exactness** of sample-driven weighted soft-decision decoding: whenever
`ops.gsSoftDecodeOfSamples (Fintype.card F) k T samples pts = some rows`, `rows` lists exactly the
polynomials of degree `< k` with weighted agreement score at least `T`. -/
theorem mem_gsSoftDecodeOfSamples_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {k T : ℕ} {samples : List α} {pts : List (WeightedPoint α)} {rows : List (List α)}
    (hpair : Function.Injective fun i : Fin pts.length =>
      (toField pts[i].point, toField pts[i].symbol))
    (hk : 1 ≤ k) (hT : (k - 1) * softWeightSqSum pts < T ^ 2)
    (hsome : ops.gsSoftDecodeOfSamples (Fintype.card F) k T samples pts = some rows) (P : F[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        T ≤ ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
          pts[i].weight := by
  unfold gsSoftDecodeOfSamples at hsome
  split_ifs at hsome with hlt hk1
  · injection hsome with hr
    subst hr
    have hrew : ([] : List (List α)) = ops.gsSoftDecodeWith (fun _ _ => []) k T pts := by
      simp [gsSoftDecodeWith, hlt]
    rw [hrew]
    exact h.mem_gsSoftDecodeWith_iff hpair hk hT (fun _ hle => absurd hle (not_le.mpr hlt))
      (fun _ hle => absurd hle (not_le.mpr hlt)) P
  · injection hsome with hr
    subst hr
    have hrew : ops.filterWeightedScore T pts (ops.supportConstCandidates pts) =
        ops.gsSoftDecodeWith (fun _ _ => []) k T pts := by
      simp [gsSoftDecodeWith, hlt, hk1]
    rw [hrew]
    exact h.mem_gsSoftDecodeWith_iff hpair hk hT (fun h2 => by omega) (fun h2 => by omega) P
  · rw [Option.map_eq_some_iff] at hsome
    obtain ⟨roots, hrr, rfl⟩ := hsome
    have hrew : ops.filterWeightedScore T pts roots =
        ops.gsSoftDecodeWith (fun _ _ => roots) k T pts := by
      simp [gsSoftDecodeWith, hlt, hk1]
    rw [hrew]
    exact h.mem_gsSoftDecodeWith_iff hpair hk hT
      (fun _ _ _ hcs => (h.eval_eq_zero_of_mem_rrRootsOfSamples hrr hcs).2.1)
      (fun {P'} _ _ hQ hd hroot =>
        List.mem_map.mp (((h.rrRootsOfSamples_spec hQ hrr).2.2 P').mpr ⟨hd, hroot⟩)) P

/-- Row-count bound for sample-driven fixed-multiplicity decoding `rsDecodeOfSamples`. -/
theorem length_rsDecodeOfSamples_mul_le [Fintype F] (h : ops.Lawful toField q₀)
    {k e m : ℕ} {samples : List α} {pts : List (α × α)} {rows : List (List α)}
    (hsome : ops.rsDecodeOfSamples (Fintype.card F) k e m samples pts = some rows) :
    rows.length * (k - 1) ≤ m * (pts.length - e) - 1 := by
  unfold rsDecodeOfSamples at hsome
  dsimp only at hsome
  split_ifs at hsome with hk1
  · injection hsome with hr
    subst hr
    simp [hk1]
  · rw [Option.map_eq_some_iff] at hsome
    obtain ⟨roots, hrr, rfl⟩ := hsome
    have hw := h.weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant (k - 1)
      (m * (pts.length - e) - 1) (pts.map fun p => (p.1, p.2, m))
    exact (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
      (h.length_rrRootsOfSamples_le hrr))).trans hw.natDegree_mul_le

private theorem mem_rsDecodeOfSamples [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {k e m : ℕ} {samples : List α} {pts : List (α × α)} {rows : List (List α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (he : e < pts.length)
    (hsize : pts.length * (k - 1) * m * (m + 1) <
      (m * (pts.length - e) - 1 + 1) * (m * (pts.length - e) - 1 + 2))
    (hsome : ops.rsDecodeOfSamples (Fintype.card F) k e m samples pts = some rows) (P : F[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
          (fun i => toField pts[i].2) ≤ e := by
  have hsum := card_filter_eq_add_hammingDist
    (fun i : Fin pts.length => P.eval (toField pts[i].1)) (fun i => toField pts[i].2)
  rw [Fintype.card_fin] at hsum
  unfold rsDecodeOfSamples at hsome
  dsimp only at hsome
  split_ifs at hsome with hk1
  · subst hk1
    injection hsome with hr
    subst hr
    rw [ops.filterWeightedScore_support_eq_gsSoftDecodeWith,
      h.mem_gsSoftDecodeWith_iff (pair_injective_unitWeightedPoints hinj) le_rfl
        (by simp only [Nat.sub_self, zero_mul]; exact Nat.pow_pos (Nat.sub_pos_of_lt he))
        (fun h2 => by omega) (fun h2 => by omega) P,
      sum_unitWeightedPoints_eq_card]
    exact and_congr_right fun _ => by omega
  · rw [Option.map_eq_some_iff] at hsome
    obtain ⟨roots, hrr, rfl⟩ := hsome
    have hQ := h.isInterpolant_bivariateOfCoeffs_gsInterpolant_of_lt (by omega) hsize
    have hspec := h.rrRootsOfSamples_spec hQ.ne_zero hrr
    simp only [filterWeightedScore, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨cs, ⟨hcs, hsc⟩, rfl⟩
      rw [h.weightedScore_eq_sum_fin, sum_unitWeightedPoints_eq_card] at hsc
      exact ⟨(h.eval_eq_zero_of_mem_rrRootsOfSamples hrr hcs).2.1, by omega⟩
    · rintro ⟨hd, hdist⟩
      have hroot : (bivariateOfCoeffs toField
          (ops.gsInterpolant m (k - 1) (m * (pts.length - e) - 1) pts)).eval P = 0 := by
        apply Code.GuruswamiSudan.IsInterpolant.eval_eq_zero hinj hQ
          (natDegree_le_pred_of_degree_lt hd)
        have hpos : 0 < m * (pts.length - e) := Nat.mul_pos hm (Nat.sub_pos_of_lt he)
        have hmul : m * (pts.length - e) ≤
            m * #{i : Fin pts.length | P.eval (toField pts[i].1) = toField pts[i].2} :=
          Nat.mul_le_mul_left m (by omega)
        exact lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one) hmul
      obtain ⟨cs, hcs, hc⟩ := List.mem_map.mp ((hspec.2.2 P).mpr ⟨hd, hroot⟩)
      refine ⟨cs, ⟨hcs, ?_⟩, hc⟩
      rw [h.weightedScore_eq_sum_fin, hc, sum_unitWeightedPoints_eq_card]
      omega

/-- **Zero-error exactness** of sample-driven Sudan decoding (`m = 1`): whenever
`ops.rsDecodeOfSamples (Fintype.card F) k e 1 samples pts = some rows` and
`pts.length * (k - 1) * 2 < (pts.length - e) ^ 2`, `rows` lists exactly the polynomials of degree
`< k` within Hamming distance `e` of `pts`. -/
theorem mem_sudanDecodeOfSamples_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {k e : ℕ} {samples : List α} {pts : List (α × α)} {rows : List (List α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * 2 < (pts.length - e) ^ 2)
    (hsome : ops.rsDecodeOfSamples (Fintype.card F) k e 1 samples pts = some rows) (P : F[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
          (fun i => toField pts[i].2) ≤ e := by
  have ht : e < pts.length := by
    by_contra! hn
    simp [Nat.sub_eq_zero_of_le hn] at he
  apply h.mem_rsDecodeOfSamples hinj hk le_rfl ht _ hsome P
  rw [mul_one, one_mul, Nat.sub_add_cancel (Nat.sub_pos_of_lt ht)]
  exact he.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))

/-- Row-count bound for sample-driven Guruswami-Sudan decoding at Johnson radius `e`. -/
theorem length_gsDecodeOfSamples_mul_le [Fintype F] (h : ops.Lawful toField q₀)
    {k e : ℕ} {samples : List α} {pts : List (α × α)} {rows : List (List α)}
    (hsome : ops.gsDecodeOfSamples (Fintype.card F) k e samples pts = some rows) :
    let b := pts.length * (k - 1)
    rows.length * (k - 1) ≤ (b / ((pts.length - e) ^ 2 - b) + 1) * (pts.length - e) - 1 := by
  simpa only [softDegreeBound_unitWeightedPoints] using
    h.length_gsSoftDecodeOfSamples_mul_le hsome

/-- **Zero-error exactness** of sample-driven Guruswami-Sudan decoding at every integer radius
strictly below the Johnson bound. -/
theorem mem_gsDecodeOfSamples_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {k e : ℕ} {samples : List α} {pts : List (α × α)} {rows : List (List α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].1)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) < (pts.length - e) ^ 2)
    (hsome : ops.gsDecodeOfSamples (Fintype.card F) k e samples pts = some rows) (P : F[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (toField pts[i].1))
          (fun i => toField pts[i].2) ≤ e := by
  have hT : (k - 1) * softWeightSqSum (unitWeightedPoints pts) < (pts.length - e) ^ 2 := by
    simpa [mul_comm] using he
  have hsum := card_filter_eq_add_hammingDist
    (fun i : Fin pts.length => P.eval (toField pts[i].1)) (fun i => toField pts[i].2)
  rw [Fintype.card_fin] at hsum
  rw [h.mem_gsSoftDecodeOfSamples_iff (pair_injective_unitWeightedPoints hinj) hk hT hsome P,
    sum_unitWeightedPoints_eq_card]
  exact and_congr_right fun _ => by omega

/-- Row-count bound for sample-driven Reed-Solomon list recovery. -/
theorem length_rsListRecoverOfSamples_mul_le [Fintype F] (h : ops.Lawful toField q₀)
    {k e : ℕ} {samples : List α} {pts : List (RecoveryPoint α)} {rows : List (List α)}
    (hsome : ops.rsListRecoverOfSamples (Fintype.card F) k e samples pts = some rows) :
    rows.length * (k - 1) ≤
      softDegreeBound k (pts.length - e) (ops.recoveryWeightedPoints pts) :=
  h.length_gsSoftDecodeOfSamples_mul_le hsome

/-- **Zero-error exactness** of sample-driven Reed-Solomon list recovery. -/
theorem mem_rsListRecoverOfSamples_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {k e ℓ : ℕ} {samples : List α} {pts : List (RecoveryPoint α)} {rows : List (List α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].point)
    (hbound : ∀ i : Fin pts.length, (pts[i].symbols.map toField).toFinset.card ≤ ℓ)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2)
    (hsome : ops.rsListRecoverOfSamples (Fintype.card F) k e samples pts = some rows) (P : F[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        #{i : Fin pts.length |
          P.eval (toField pts[i].point) ∉ (pts[i].symbols.map toField).toFinset} ≤ e := by
  unfold rsListRecoverOfSamples gsSoftDecodeOfSamples at hsome
  split_ifs at hsome with hlt hk1
  · injection hsome with hr
    subst hr
    have hrew : ([] : List (List α)) = ops.rsListRecoverWith (fun _ _ => []) k e pts := by
      simp [rsListRecoverWith, gsSoftDecodeWith, hlt]
    rw [hrew]
    exact h.mem_rsListRecoverWith_iff hinj hbound hk he
      (fun _ hle => absurd hle (not_le.mpr hlt)) (fun _ hle => absurd hle (not_le.mpr hlt)) P
  · injection hsome with hr
    subst hr
    have hrew : ops.filterWeightedScore (pts.length - e) (ops.recoveryWeightedPoints pts)
          (ops.supportConstCandidates (ops.recoveryWeightedPoints pts)) =
        ops.rsListRecoverWith (fun _ _ => []) k e pts := by
      simp [rsListRecoverWith, gsSoftDecodeWith, hlt, hk1]
    rw [hrew]
    exact h.mem_rsListRecoverWith_iff hinj hbound hk he (fun h2 => by omega) (fun h2 => by omega) P
  · rw [Option.map_eq_some_iff] at hsome
    obtain ⟨roots, hrr, rfl⟩ := hsome
    have hrew : ops.filterWeightedScore (pts.length - e) (ops.recoveryWeightedPoints pts) roots =
        ops.rsListRecoverWith (fun _ _ => roots) k e pts := by
      simp [rsListRecoverWith, gsSoftDecodeWith, hlt, hk1]
    rw [hrew]
    exact h.mem_rsListRecoverWith_iff hinj hbound hk he
      (fun _ _ _ hcs => (h.eval_eq_zero_of_mem_rrRootsOfSamples hrr hcs).2.1)
      (fun {P'} _ _ hQ hd hroot =>
        List.mem_map.mp (((h.rrRootsOfSamples_spec hQ hrr).2.2 P').mpr ⟨hd, hroot⟩)) P

end Lawful

/-! ### Binary-prime strict PPT decoders over `ZMod p` -/

section ZModBinDecoders

/-- Zero-error strict PPT binary-prime Sudan decoder (`m = 1`) over `ZMod p`. Uses support-only
constant checking at `k = 1` (zero failure probability) and `zmodBinOpsRRRootsCZ` with automatic
round count `czRounds k (Q.length - 1) secParam` at `k ≠ 1`. -/
@[expose] noncomputable def sudanDecodeBin (p k e secParam : ℕ) (pts : List (ℕ × ℕ)) :
    ProbComp (Option (List (List ℕ))) :=
  let wpts := unitWeightedPoints pts
  let T := pts.length - e
  if k = 1 then
    pure (some ((zmodBinOps p).filterWeightedScore T wpts
      ((zmodBinOps p).supportConstCandidates wpts)))
  else
    let Q := (zmodBinOps p).sudanInterpolant (k - 1) (T - 1) pts
    Option.map ((zmodBinOps p).filterWeightedScore T wpts) <$>
      zmodBinOpsRRRootsCZ p (czRounds k (Q.length - 1) secParam) Q k

/-- Zero-error strict PPT binary-prime weighted soft-decision Guruswami-Sudan decoder over
`ZMod p`. Guards impossible thresholds `softWeightSum pts < T` with `pure (some [])`, uses
support-only constant checking at `k = 1`, and runs `zmodBinOpsRRRootsCZ` on
`(zmodBinOps p).softInterpolant k T pts` with automatic round count
`czRounds k (Q.length - 1) secParam` at `k ≠ 1`. -/
@[expose] noncomputable def gsSoftDecodeBin (p k T secParam : ℕ)
    (pts : List (WeightedPoint ℕ)) : ProbComp (Option (List (List ℕ))) :=
  if softWeightSum pts < T then pure (some [])
  else if k = 1 then
    pure (some ((zmodBinOps p).filterWeightedScore T pts
      ((zmodBinOps p).supportConstCandidates pts)))
  else
    let Q := (zmodBinOps p).softInterpolant k T pts
    Option.map ((zmodBinOps p).filterWeightedScore T pts) <$>
      zmodBinOpsRRRootsCZ p (czRounds k (Q.length - 1) secParam) Q k

/-- Zero-error strict PPT binary-prime Guruswami-Sudan decoder at Johnson radius `e` over `ZMod p`,
reducing hard-decision observations to unit-weight soft-decision decoding with threshold
`pts.length - e`. -/
@[expose] noncomputable def gsDecodeBin (p k e secParam : ℕ) (pts : List (ℕ × ℕ)) :
    ProbComp (Option (List (List ℕ))) :=
  gsSoftDecodeBin p k (pts.length - e) secParam (unitWeightedPoints pts)

/-- Zero-error strict PPT binary-prime Reed-Solomon list recovery over `ZMod p`, reducing
coordinate symbol lists to unit-weight soft-decision decoding with threshold `pts.length - e`. -/
@[expose] noncomputable def rsListRecoverBin (p k e secParam : ℕ)
    (pts : List (RecoveryPoint ℕ)) : ProbComp (Option (List (List ℕ))) :=
  gsSoftDecodeBin p k (pts.length - e) secParam ((zmodBinOps p).recoveryWeightedPoints pts)

private theorem pure_some_none_lt {β : Type} (a : β) (secParam : ℕ) :
    (ProbComp.eval (pure (some a) : ProbComp (Option β))).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam := by
  have hzero : (ProbComp.eval (pure (some a) : ProbComp (Option β))).toOuterMeasure {none} = 0 := by
    simp
  rw [hzero]
  exact ENNReal.pow_pos (ENNReal.div_pos one_ne_zero (by norm_num)) _

private theorem optionMap_zmodBinOpsRRRootsCZ_none_lt {p k secParam : ℕ} [Fact p.Prime]
    (Q : List (List ℕ)) (f : List (List ℕ) → List (List ℕ)) :
    (ProbComp.eval (Option.map f <$>
      zmodBinOpsRRRootsCZ p (czRounds k (Q.length - 1) secParam) Q k)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam := by
  have hpre : Option.map f ⁻¹' ({none} : Set (Option (List (List ℕ)))) = {none} := by
    ext o
    cases o <;> simp
  rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply, hpre]
  exact (zmodBinOpsRRRootsCZ_none_le _ Q k (natDegree_bivariateOfCoeffs_le _ Q)).trans_lt
    (mul_three_fourths_pow_czRounds_lt k (Q.length - 1) secParam)

/-- **Unconditional failure probability bound for `sudanDecodeBin`**: returns `none` with
probability strictly below `(1 / 2) ^ secParam` for every prime `p` (including `p = 2`). -/
theorem sudanDecodeBin_none_lt {p : ℕ} [Fact p.Prime] (k e secParam : ℕ) (pts : List (ℕ × ℕ)) :
    (ProbComp.eval (sudanDecodeBin p k e secParam pts)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam := by
  unfold sudanDecodeBin
  dsimp only
  split_ifs
  · exact pure_some_none_lt _ secParam
  · exact optionMap_zmodBinOpsRRRootsCZ_none_lt _ _

/-- **Unconditional failure probability bound for `gsSoftDecodeBin`**: returns `none` with
probability strictly below `(1 / 2) ^ secParam` for every prime `p` (including `p = 2`). -/
theorem gsSoftDecodeBin_none_lt {p : ℕ} [Fact p.Prime] (k T secParam : ℕ)
    (pts : List (WeightedPoint ℕ)) :
    (ProbComp.eval (gsSoftDecodeBin p k T secParam pts)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam := by
  unfold gsSoftDecodeBin
  split_ifs
  · exact pure_some_none_lt _ secParam
  · exact pure_some_none_lt _ secParam
  · exact optionMap_zmodBinOpsRRRootsCZ_none_lt _ _

/-- **Unconditional failure probability bound for `gsDecodeBin`**: returns `none` with
probability strictly below `(1 / 2) ^ secParam` for every prime `p` (including `p = 2`). -/
theorem gsDecodeBin_none_lt {p : ℕ} [Fact p.Prime] (k e secParam : ℕ) (pts : List (ℕ × ℕ)) :
    (ProbComp.eval (gsDecodeBin p k e secParam pts)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam :=
  gsSoftDecodeBin_none_lt k (pts.length - e) secParam (unitWeightedPoints pts)

/-- **Unconditional failure probability bound for `rsListRecoverBin`**: returns `none` with
probability strictly below `(1 / 2) ^ secParam` for every prime `p` (including `p = 2`). -/
theorem rsListRecoverBin_none_lt {p : ℕ} [Fact p.Prime] (k e secParam : ℕ)
    (pts : List (RecoveryPoint ℕ)) :
    (ProbComp.eval (rsListRecoverBin p k e secParam pts)).toOuterMeasure {none} <
      ((1 : ℝ≥0∞) / 2) ^ secParam :=
  gsSoftDecodeBin_none_lt k (pts.length - e) secParam ((zmodBinOps p).recoveryWeightedPoints pts)

private theorem exists_samples_of_mem_support_sudanDecodeBin {p k e secParam : ℕ}
    {pts : List (ℕ × ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (sudanDecodeBin p k e secParam pts)).support) :
    ∃ samples, (zmodBinOps p).rsDecodeOfSamples p k e 1 samples pts = some rows := by
  unfold sudanDecodeBin at hmem
  dsimp only at hmem
  split_ifs at hmem with hk1
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq]
      at hmem
    exact ⟨[], by simp [rsDecodeOfSamples, hk1, hmem]⟩
  · rw [zmodBinOpsRRRootsCZ, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨o, ho, hmap⟩ := hmem
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨samples, _, rfl⟩ := ho
    exact ⟨samples, by simp [rsDecodeOfSamples, hk1, hmap]⟩

private theorem exists_samples_of_mem_support_gsSoftDecodeBin {p k T secParam : ℕ}
    {pts : List (WeightedPoint ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (gsSoftDecodeBin p k T secParam pts)).support) :
    ∃ samples, (zmodBinOps p).gsSoftDecodeOfSamples p k T samples pts = some rows := by
  unfold gsSoftDecodeBin at hmem
  split_ifs at hmem with hlt hk1
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq]
      at hmem
    exact ⟨[], by simp [gsSoftDecodeOfSamples, hlt, hmem]⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq]
      at hmem
    exact ⟨[], by simp [gsSoftDecodeOfSamples, hlt, hk1, hmem]⟩
  · dsimp only at hmem
    rw [zmodBinOpsRRRootsCZ, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
    obtain ⟨o, ho, hmap⟩ := hmem
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at ho
    obtain ⟨samples, _, rfl⟩ := ho
    exact ⟨samples, by simp [gsSoftDecodeOfSamples, hlt, hk1, hmap]⟩

/-- List-size bound for every supported `some rows` output of `sudanDecodeBin`. -/
theorem length_sudanDecodeBin_mul_le {p : ℕ} [Fact p.Prime] {k e secParam : ℕ}
    {pts : List (ℕ × ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (sudanDecodeBin p k e secParam pts)).support) :
    rows.length * (k - 1) ≤ pts.length - e - 1 := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_sudanDecodeBin hmem
  have h := (zmodBinOps_lawful (p := p)).length_rsDecodeOfSamples_mul_le
    (by simpa [ZMod.card] using hsome)
  simpa only [one_mul] using h

/-- **Zero-error exactness of `sudanDecodeBin`**: every supported `some rows` output lists exactly
the polynomials over `ZMod p` of degree `< k` within Hamming distance `e` of `pts`. -/
theorem mem_sudanDecodeBin_iff {p : ℕ} [Fact p.Prime] {k e secParam : ℕ}
    {pts : List (ℕ × ℕ)} {rows : List (List ℕ)}
    (hinj : Function.Injective fun i : Fin pts.length => (pts[i].1 : ZMod p))
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * 2 < (pts.length - e) ^ 2)
    (hmem : some rows ∈ (ProbComp.eval (sudanDecodeBin p k e secParam pts)).support)
    (P : (ZMod p)[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (pts[i].1 : ZMod p))
          (fun i => (pts[i].2 : ZMod p)) ≤ e := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_sudanDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).mem_sudanDecodeOfSamples_iff hinj hk he
    (by simpa [ZMod.card] using hsome) P

/-- List-size bound for every supported `some rows` output of `gsSoftDecodeBin`. -/
theorem length_gsSoftDecodeBin_mul_le {p : ℕ} [Fact p.Prime] {k T secParam : ℕ}
    {pts : List (WeightedPoint ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (gsSoftDecodeBin p k T secParam pts)).support) :
    rows.length * (k - 1) ≤ softDegreeBound k T pts := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).length_gsSoftDecodeOfSamples_mul_le
    (by simpa [ZMod.card] using hsome)

/-- **Zero-error exactness of `gsSoftDecodeBin`**: every supported `some rows` output lists exactly
the polynomials over `ZMod p` of degree `< k` with weighted agreement score at least `T`. -/
theorem mem_gsSoftDecodeBin_iff {p : ℕ} [Fact p.Prime] {k T secParam : ℕ}
    {pts : List (WeightedPoint ℕ)} {rows : List (List ℕ)}
    (hpair : Function.Injective fun i : Fin pts.length =>
      ((pts[i].point : ZMod p), (pts[i].symbol : ZMod p)))
    (hk : 1 ≤ k) (hT : (k - 1) * softWeightSqSum pts < T ^ 2)
    (hmem : some rows ∈ (ProbComp.eval (gsSoftDecodeBin p k T secParam pts)).support)
    (P : (ZMod p)[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) ↔
      P.degree < k ∧
        T ≤ ∑ i ∈ {i : Fin pts.length |
            P.eval (pts[i].point : ZMod p) = (pts[i].symbol : ZMod p)},
          pts[i].weight := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).mem_gsSoftDecodeOfSamples_iff hpair hk hT
    (by simpa [ZMod.card] using hsome) P

/-- List-size bound for every supported `some rows` output of `gsDecodeBin`. -/
theorem length_gsDecodeBin_mul_le {p : ℕ} [Fact p.Prime] {k e secParam : ℕ}
    {pts : List (ℕ × ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (gsDecodeBin p k e secParam pts)).support) :
    let b := pts.length * (k - 1)
    rows.length * (k - 1) ≤ (b / ((pts.length - e) ^ 2 - b) + 1) * (pts.length - e) - 1 := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).length_gsDecodeOfSamples_mul_le
    (by simpa [ZMod.card, gsDecodeOfSamples] using hsome)

/-- **Zero-error exactness of `gsDecodeBin`**: every supported `some rows` output lists exactly the
polynomials over `ZMod p` of degree `< k` within Hamming distance `e` of `pts` at every integer
radius strictly below the Johnson bound. -/
theorem mem_gsDecodeBin_iff {p : ℕ} [Fact p.Prime] {k e secParam : ℕ}
    {pts : List (ℕ × ℕ)} {rows : List (List ℕ)}
    (hinj : Function.Injective fun i : Fin pts.length => (pts[i].1 : ZMod p))
    (hk : 1 ≤ k) (he : pts.length * (k - 1) < (pts.length - e) ^ 2)
    (hmem : some rows ∈ (ProbComp.eval (gsDecodeBin p k e secParam pts)).support)
    (P : (ZMod p)[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) ↔
      P.degree < k ∧
        hammingDist (fun i : Fin pts.length => P.eval (pts[i].1 : ZMod p))
          (fun i => (pts[i].2 : ZMod p)) ≤ e := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).mem_gsDecodeOfSamples_iff hinj hk he
    (by simpa [ZMod.card, gsDecodeOfSamples] using hsome) P

/-- List-size bound for every supported `some rows` output of `rsListRecoverBin`. -/
theorem length_rsListRecoverBin_mul_le {p : ℕ} [Fact p.Prime] {k e secParam : ℕ}
    {pts : List (RecoveryPoint ℕ)} {rows : List (List ℕ)}
    (hmem : some rows ∈ (ProbComp.eval (rsListRecoverBin p k e secParam pts)).support) :
    rows.length * (k - 1) ≤
      softDegreeBound k (pts.length - e) ((zmodBinOps p).recoveryWeightedPoints pts) := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).length_rsListRecoverOfSamples_mul_le
    (by simpa [ZMod.card, rsListRecoverOfSamples] using hsome)

/-- **Zero-error exactness of `rsListRecoverBin`**: every supported `some rows` output lists
exactly the polynomials over `ZMod p` of degree `< k` disagreeing with the coordinate symbol lists
on at most `e` coordinates. -/
theorem mem_rsListRecoverBin_iff {p : ℕ} [Fact p.Prime] {k e ℓ secParam : ℕ}
    {pts : List (RecoveryPoint ℕ)} {rows : List (List ℕ)}
    (hinj : Function.Injective fun i : Fin pts.length => (pts[i].point : ZMod p))
    (hbound : ∀ i : Fin pts.length, (pts[i].symbols.map (Nat.cast : ℕ → ZMod p)).toFinset.card ≤ ℓ)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2)
    (hmem : some rows ∈ (ProbComp.eval (rsListRecoverBin p k e secParam pts)).support)
    (P : (ZMod p)[X]) :
    P ∈ rows.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) ↔
      P.degree < k ∧
        #{i : Fin pts.length |
          P.eval (pts[i].point : ZMod p) ∉
            (pts[i].symbols.map (Nat.cast : ℕ → ZMod p)).toFinset} ≤ e := by
  obtain ⟨samples, hsome⟩ := exists_samples_of_mem_support_gsSoftDecodeBin hmem
  exact (zmodBinOps_lawful (p := p)).mem_rsListRecoverOfSamples_iff hinj hbound hk he
    (by simpa [ZMod.card, rsListRecoverOfSamples] using hsome) P

end ZModBinDecoders

/-! ### Input structures and uniform strict PPT certificates -/

section UniformPPT

open ComputableInPolyTime

/-- Binary-prime input for hard-decision Reed-Solomon list decoding (`sudanDecodeBin` and
`gsDecodeBin`). -/
structure RSBinInput where
  /-- Prime modulus (encoded in binary via `encBinPrime`). -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Maximum Hamming distance (encoded in binary). -/
  radius : ℕ
  /-- Security parameter ensuring failure probability `< (1 / 2) ^ secParam` (encoded in unary). -/
  secParam : ℕ
  /-- Evaluation points paired with received symbols modulo the prime. -/
  received : List (ℕ × ℕ)

/-- Framed binary prime modulus, unary dimension, binary radius, unary security parameter, and
binary point/symbol pairs. -/
enc_structure encRSBinInput : RSBinInput where
  modulus : encBinPrime,
  dimension : encUnary,
  radius : encNat,
  secParam : encUnary,
  received : (encReceived encNat)

private example (x : RSBinInput) : encRSBinInput x =
    encProd encNat (encProd encUnary (encProd encNat (encProd encUnary (encReceived encNat))))
      (x.modulus.val, x.dimension, x.radius, x.secParam, x.received) := rfl

/-- Binary-prime input for weighted soft-decision Guruswami-Sudan decoding (`gsSoftDecodeBin`). -/
structure RSSoftBinInput where
  /-- Prime modulus (encoded in binary via `encBinPrime`). -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Target weighted agreement threshold (encoded in binary). -/
  threshold : ℕ
  /-- Security parameter ensuring failure probability `< (1 / 2) ^ secParam` (encoded in unary). -/
  secParam : ℕ
  /-- Weighted `(point, symbol, weight)` observations (binary field elements, unary weights). -/
  points : List (WeightedPoint ℕ)

/-- Framed binary prime modulus, unary dimension, binary threshold, unary security parameter, and
weighted observations (binary points/symbols, unary weights). -/
enc_structure encRSSoftBinInput : RSSoftBinInput where
  modulus : encBinPrime,
  dimension : encUnary,
  threshold : encNat,
  secParam : encUnary,
  points : (encWeightedPoints encNat)

private example (x : RSSoftBinInput) : encRSSoftBinInput x =
    encProd encNat (encProd encUnary (encProd encNat (encProd encUnary (encWeightedPoints encNat))))
      (x.modulus.val, x.dimension, x.threshold, x.secParam, x.points) := rfl

/-- Binary-prime input for Reed-Solomon list recovery (`rsListRecoverBin`). -/
structure RSListRecoveryBinInput where
  /-- Prime modulus (encoded in binary via `encBinPrime`). -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages (encoded in unary). -/
  dimension : ℕ
  /-- Maximum number of coordinates disagreeing with the input symbol lists (encoded in binary). -/
  radius : ℕ
  /-- Security parameter ensuring failure probability `< (1 / 2) ^ secParam` (encoded in unary). -/
  secParam : ℕ
  /-- Evaluation points paired with candidate symbol lists modulo the prime. -/
  received : List (RecoveryPoint ℕ)

/-- Framed binary prime modulus, unary dimension, binary error budget, unary security parameter,
and binary coordinate symbol lists. -/
enc_structure encRSListRecoveryBinInput : RSListRecoveryBinInput where
  modulus : encBinPrime,
  dimension : encUnary,
  radius : encNat,
  secParam : encUnary,
  received : (encRecoveryPoints encNat)

private example (x : RSListRecoveryBinInput) : encRSListRecoveryBinInput x =
    encProd encNat (encProd encUnary (encProd encNat (encProd encUnary
      (encRecoveryPoints encNat))))
      (x.modulus.val, x.dimension, x.radius, x.secParam, x.received) := rfl

private theorem czRounds_pt {γ : Type} {encIn : γ ↪ List Bool}
    {k d secParam : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hsec : ComputableInPolyTime secParam encIn encUnary) :
    ComputableInPolyTime (fun x => czRounds (k x) (d x) (secParam x)) encIn encUnary := by
  unfold czRounds
  simp only [sq]
  polytime

/-- Embedding hard-decision `(point, symbol)` pairs into unit-weight `WeightedPoint` entries runs
in polynomial time for any encoded alphabet. -/
@[fun_prop]
theorem unitWeightedPoints_pt {α γ : Type} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {pts : γ → List (α × α)} (hpts : ComputableInPolyTime pts encIn (encReceived encα)) :
    ComputableInPolyTime (fun x => unitWeightedPoints (pts x)) encIn
      (encWeightedPoints encα) := by
  unfold unitWeightedPoints
  polytime

private theorem filterWeightedScore_zmod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p T : γ → ℕ} {pts : γ → List (WeightedPoint ℕ)} {cands : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encNat) (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encNat))
    (hcands : ComputableInPolyTime cands encIn (encCoeffTable encNat)) :
    ComputableInPolyTime (fun x => (zmodBinOps (p x)).filterWeightedScore (T x) (pts x) (cands x))
      encIn (encCoeffTable encNat) :=
  (zmodBinOps_isPolyTime.gsSoftDecodeWith (findRoots := fun x _ _ => cands x)
    hp (const 2) hT hpts hcands).of_enc_eq fun x =>
      congrArg (encCoeffTable encNat)
        ((zmodBinOps (p x)).filterWeightedScore_eq_gsSoftDecodeWith (T x) (pts x) (cands x))

private theorem filterSupport_zmod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p T : γ → ℕ} {pts : γ → List (WeightedPoint ℕ)}
    (hp : ComputableInPolyTime p encIn encNat) (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encNat)) :
    ComputableInPolyTime (fun x => (zmodBinOps (p x)).filterWeightedScore (T x) (pts x)
        ((zmodBinOps (p x)).supportConstCandidates (pts x)))
      encIn (encCoeffTable encNat) :=
  (zmodBinOps_isPolyTime.gsSoftDecodeWith (findRoots := fun _ _ _ => [])
    hp (const 1) hT hpts (const [])).of_enc_eq fun x =>
      congrArg (encCoeffTable encNat)
        ((zmodBinOps (p x)).filterWeightedScore_support_eq_gsSoftDecodeWith (T x) (pts x))

attribute [local fun_prop] czRounds_pt filterWeightedScore_zmod_pt filterSupport_zmod_pt

private theorem isPPTOn_gsSoftDecodeBin {γ : Type} {encIn : γ ↪ List Bool}
    {p k T secParam : γ → ℕ} {pts : γ → List (WeightedPoint ℕ)}
    (hp : ComputableInPolyTime p encIn encNat) (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat) (hsec : ComputableInPolyTime secParam encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encNat)) :
    IsPPTOn encIn (encDecodedOption encNat) (fun x =>
      gsSoftDecodeBin (p x) (k x) (T x) (secParam x) (pts x)) := by
  have hS₁ : ComputableInPolyTime (fun x => softWeightSum (pts x)) encIn encUnary := by
    unfold softWeightSum
    polytime
  have hQ := zmodBinOps_isPolyTime.softInterpolant hp hk hT hpts
  unfold gsSoftDecodeBin
  realize_ppt

private theorem rsBinModulus_pt :
    ComputableInPolyTime (fun x : RSBinInput => x.modulus.val) encRSBinInput encNat :=
  (show ComputableInPolyTime RSBinInput.modulus encRSBinInput encBinPrime from by
    polytime).of_enc_eq fun _ => rfl

/-- **Uniform strict PPT certificate for binary-prime Sudan decoding** (`sudanDecodeBin`),
polynomial in `(n, k, secParam, log p, log e)` over binary prime modulus `encBinPrime`. -/
theorem sudanDecodeBin_isPPT :
    IsPPTOn encRSBinInput (encDecodedOption encNat) (fun x =>
      sudanDecodeBin x.modulus.val x.dimension x.radius x.secParam x.received) := by
  have hp := rsBinModulus_pt
  have hk : ComputableInPolyTime RSBinInput.dimension encRSBinInput encUnary := by polytime
  have he : ComputableInPolyTime RSBinInput.radius encRSBinInput encNat := by polytime
  have hsec : ComputableInPolyTime RSBinInput.secParam encRSBinInput encUnary := by polytime
  have hpts : ComputableInPolyTime RSBinInput.received encRSBinInput (encReceived encNat) := by
    polytime
  have hTbin : ComputableInPolyTime (fun x : RSBinInput => x.received.length - x.radius)
      encRSBinInput encNat := by polytime
  have hTun : ComputableInPolyTime (fun x : RSBinInput => x.received.length - x.radius)
      encRSBinInput encUnary :=
    binary_to_unary_bounded hTbin hpts.length_list' fun _ => Nat.sub_le _ _
  have hQ := zmodBinOps_isPolyTime.gsInterpolant hp (const 1) (unary_sub' hk (const 1))
    (unary_sub' hTun (const 1)) hpts
  unfold sudanDecodeBin
  realize_ppt

/-- **Uniform strict PPT certificate for binary-prime Guruswami-Sudan decoding** (`gsDecodeBin`),
polynomial in `(n, k, secParam, log p, log e)` over binary prime modulus `encBinPrime`. -/
theorem gsDecodeBin_isPPT :
    IsPPTOn encRSBinInput (encDecodedOption encNat) (fun x =>
      gsDecodeBin x.modulus.val x.dimension x.radius x.secParam x.received) := by
  have hpts : ComputableInPolyTime RSBinInput.received encRSBinInput (encReceived encNat) := by
    polytime
  have he : ComputableInPolyTime RSBinInput.radius encRSBinInput encNat := by polytime
  exact isPPTOn_gsSoftDecodeBin rsBinModulus_pt (by polytime) (by polytime) (by polytime)
    (by polytime)

/-- **Uniform strict PPT certificate for binary-prime weighted soft-decision Guruswami-Sudan
decoding** (`gsSoftDecodeBin`), polynomial in `(S₁, k, secParam, log p, log T)` over binary prime
modulus `encBinPrime`. -/
theorem gsSoftDecodeBin_isPPT :
    IsPPTOn encRSSoftBinInput (encDecodedOption encNat) (fun x =>
      gsSoftDecodeBin x.modulus.val x.dimension x.threshold x.secParam x.points) := by
  have hp : ComputableInPolyTime (fun x : RSSoftBinInput => x.modulus.val)
      encRSSoftBinInput encNat :=
    (show ComputableInPolyTime RSSoftBinInput.modulus encRSSoftBinInput encBinPrime from by
      polytime).of_enc_eq fun _ => rfl
  exact isPPTOn_gsSoftDecodeBin hp (by polytime) (by polytime) (by polytime) (by polytime)

/-- **Uniform strict PPT certificate for binary-prime Reed-Solomon list recovery**
(`rsListRecoverBin`), polynomial in `(total symbols, k, secParam, log p, log e)` over binary prime
modulus `encBinPrime`. -/
theorem rsListRecoverBin_isPPT :
    IsPPTOn encRSListRecoveryBinInput (encDecodedOption encNat) (fun x =>
      rsListRecoverBin x.modulus.val x.dimension x.radius x.secParam x.received) := by
  have hp : ComputableInPolyTime (fun x : RSListRecoveryBinInput => x.modulus.val)
      encRSListRecoveryBinInput encNat :=
    (show ComputableInPolyTime RSListRecoveryBinInput.modulus encRSListRecoveryBinInput
      encBinPrime from by polytime).of_enc_eq fun _ => rfl
  have hrpts : ComputableInPolyTime RSListRecoveryBinInput.received
      encRSListRecoveryBinInput (encRecoveryPoints encNat) := by polytime
  have he : ComputableInPolyTime RSListRecoveryBinInput.radius
      encRSListRecoveryBinInput encNat := by polytime
  exact isPPTOn_gsSoftDecodeBin hp (by polytime) (by polytime) (by polytime)
    (zmodBinOps_isPolyTime.recoveryWeightedPoints hp hrpts)

end UniformPPT

end Cslib.FieldOps
