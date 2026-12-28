/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp
public import CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding
public import CslibFrontier.Computability.PolyTime.FieldOps.RothRuckenstein
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.PolyTime

/-!
# Executable weighted soft-decision Reed–Solomon decoding and list recovery

Implements executable weighted soft-decision Guruswami–Sudan decoding and Reed–Solomon list
recovery over an arbitrary represented field `ops : Cslib.FieldOps α`
([GuruswamiSudan1999], [GuruswamiRudraSudan2019, §12.3, Theorem 12.3.1, Definition 12.3.2,
Definition 12.3.3, Theorem 12.3.4, Exercise 12.13], [RothRuckenstein2000]).

## Architecture

* `Cslib.FieldOps.WeightedPoint` and `Cslib.FieldOps.RecoveryPoint` are documented records with
  `enc_structure` encodings (`encWeightedPoint`, `encRecoveryPoint`), avoiding nested tuple
  projection chains.
* The impossible-threshold guard `softWeightSum pts < T` returns `[]` before computing the
  scaling factor `s = (k - 1) * S₁ / (T ^ 2 - (k - 1) * S₂) + 1` and degree bound
  `D = s * T - 1`. Whenever `T ≤ S₁`, both `s` and `D` are bounded polynomially in `(k, S₁)` even
  when `T` is encoded in binary (`encNat`).
* The `k = 1` branch checks only support constants (`Cslib.FieldOps.supportConstCandidates`,
  deduplicated modulo `ops.norm`), which is independent of the field size `q` and exact whenever
  `1 ≤ T` (automatically implied by `(k - 1) * S₂ < T ^ 2`). At the degenerate boundary
  `k = 1, T = 0`, support-only checking omits symbols absent from `pts` (since all `q` constants
  would otherwise qualify, which is exponential in `log q`).
* `Cslib.FieldOps.gsSoftDecodeWith` and `Cslib.FieldOps.rsListRecoverWith` are parameterized over
  an arbitrary bivariate root extractor `findRoots`, so the unary `ops.rrRoots (ops.nodeEnum q)`
  decoders (`gsSoftDecode`, `rsListRecover`) and future binary-field-size root extractors share
  one algebraic and interpolation core.

## Main definitions

* `Cslib.FieldOps.WeightedPoint`, `Cslib.FieldOps.encWeightedPoint`,
  `Cslib.FieldOps.encWeightedPoints`: weighted `(point, symbol, weight)` observations.
* `Cslib.FieldOps.RecoveryPoint`, `Cslib.FieldOps.encRecoveryPoint`,
  `Cslib.FieldOps.encRecoveryPoints`: coordinate symbol lists for list recovery.
* `Cslib.FieldOps.softWeightSum`, `Cslib.FieldOps.softWeightSqSum`,
  `Cslib.FieldOps.softScale`, `Cslib.FieldOps.softDegreeBound`,
  `Cslib.FieldOps.softInterpolant`, `Cslib.FieldOps.supportConstCandidates`,
  `Cslib.FieldOps.weightedScore`, `Cslib.FieldOps.filterWeightedScore`.
* `Cslib.FieldOps.gsSoftDecodeWith`, `Cslib.FieldOps.gsSoftDecode`: parameterized and unary
  weighted soft-decision Guruswami–Sudan decoders.
* `Cslib.FieldOps.recoveryWeightedPoints`, `Cslib.FieldOps.rsListRecoverWith`,
  `Cslib.FieldOps.rsListRecover`: parameterized and unary Reed–Solomon list recovery decoders.
* `Cslib.FieldOps.RSSoftInput`, `Cslib.FieldOps.encRSSoftInput`,
  `Cslib.FieldOps.RSListRecoveryInput`, `Cslib.FieldOps.encRSListRecoveryInput`.

## Main results

* `Cslib.FieldOps.Lawful.weightedScore_eq_sum_fin`: algebraic sum characterization of
  `weightedScore`.
* `Cslib.FieldOps.Lawful.isWeightedInterpolant_bivariateOfCoeffs_softInterpolant`: algebraic
  interpolant certificate for `softInterpolant`.
* `Cslib.FieldOps.Lawful.mem_gsSoftDecodeWith_iff`,
  `Cslib.FieldOps.Lawful.length_gsSoftDecodeWith_mul_le`,
  `Cslib.FieldOps.Lawful.mem_gsSoftDecode_iff`,
  `Cslib.FieldOps.Lawful.length_gsSoftDecode_mul_le`: exact membership and list-size bounds for
  weighted soft-decision decoding.
* `Cslib.FieldOps.Lawful.mem_rsListRecoverWith_iff`,
  `Cslib.FieldOps.Lawful.mem_rsListRecover_iff`,
  `Cslib.FieldOps.Lawful.length_rsListRecover_mul_le`: exact membership and list-size bounds for
  Reed–Solomon list recovery.
* `Cslib.FieldOps.IsPolyTime.gsSoftDecodeWith`, `Cslib.FieldOps.IsPolyTime.gsSoftDecode`,
  `Cslib.FieldOps.IsPolyTime.rsListRecoverWith`, `Cslib.FieldOps.IsPolyTime.rsListRecover`:
  compositional multi-tape polynomial-time certificates.
* `Cslib.FieldOps.gsSoftDecode_polyTime`, `Cslib.FieldOps.rsListRecover_polyTime`: uniform
  prime-field polynomial-time certificates (unary modulus, binary field elements and threshold,
  unary dimension and weights).

## References

* [V. Guruswami, M. Sudan, *Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes*]
  [GuruswamiSudan1999]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, §12.3, Theorem 12.3.1,
  Definition 12.3.2, Definition 12.3.3, Theorem 12.3.4, Exercise 12.13][GuruswamiRudraSudan2019]
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* Built on `CslibFrontier.Foundations.Data.Code.GuruswamiSudan` (Mayank Rathee),
  `CslibFrontier.Computability.PolyTime.FieldOps.BivariateInterp` (Samuel Schlesinger,
  Phillipp Schoppmann), `CslibFrontier.Computability.PolyTime.FieldOps.RothRuckenstein`
  (Phillipp Schoppmann), and `CslibFrontier.Computability.PolyTime.FieldOps.ListDecoding`.
-/

public section

namespace Cslib.FieldOps

open Finset Polynomial Turing.MultiTapeTM

/-! ### Domain records and encodings -/

/-- A weighted `(point, symbol, weight)` observation for soft-decision Reed–Solomon decoding. -/
structure WeightedPoint (α : Type) where
  /-- Evaluation point in the represented field. -/
  point : α
  /-- Candidate received symbol at `point`. -/
  symbol : α
  /-- Nonnegative integer weight assigned to `(point, symbol)`. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `WeightedPoint α`: element-encoded `point` and `symbol` followed by unary
`weight`. -/
enc_structure encWeightedPoint (α : Type) (encα : α ↪ List Bool) : WeightedPoint α where
  point : encα,
  symbol : encα,
  weight : encUnary

private example (α : Type) (encα : α ↪ List Bool) (p : WeightedPoint α) :
    encWeightedPoint α encα p =
      encProd encα (encProd encα encUnary) (p.point, p.symbol, p.weight) := rfl

/-- Framed list of weighted point-symbol observations. -/
abbrev encWeightedPoints {α : Type} (encα : α ↪ List Bool) :
    List (WeightedPoint α) ↪ List Bool :=
  encList (encWeightedPoint α encα)

/-- A coordinate observation for list recovery: an evaluation point paired with its list of
candidate received symbols. -/
structure RecoveryPoint (α : Type) where
  /-- Evaluation point in the represented field. -/
  point : α
  /-- Candidate received symbols at `point`. -/
  symbols : List α
  deriving DecidableEq, Repr

/-- Framed encoding of `RecoveryPoint α`: element-encoded `point` followed by a framed list of
element-encoded candidate `symbols`. -/
enc_structure encRecoveryPoint (α : Type) (encα : α ↪ List Bool) : RecoveryPoint α where
  point : encα,
  symbols : (encList encα)

private example (α : Type) (encα : α ↪ List Bool) (r : RecoveryPoint α) :
    encRecoveryPoint α encα r =
      encProd encα (encList encα) (r.point, r.symbols) := rfl

/-- Framed list of coordinate symbol lists for Reed–Solomon list recovery. -/
abbrev encRecoveryPoints {α : Type} (encα : α ↪ List Bool) :
    List (RecoveryPoint α) ↪ List Bool :=
  encList (encRecoveryPoint α encα)

/-! ### Executable soft-decision and list-recovery definitions -/

section Defs

variable {α : Type}

/-- Total weight `S₁ = ∑ p ∈ pts, p.weight`. -/
@[expose] def softWeightSum (pts : List (WeightedPoint α)) : ℕ :=
  (pts.map WeightedPoint.weight).sum

/-- Sum of squared weights `S₂ = ∑ p ∈ pts, p.weight ^ 2`. -/
@[expose] def softWeightSqSum (pts : List (WeightedPoint α)) : ℕ :=
  (pts.map fun p => p.weight * p.weight).sum

/-- Total weight of the empty list is `0`. -/
@[simp, scoped grind =]
theorem softWeightSum_nil : softWeightSum ([] : List (WeightedPoint α)) = 0 := rfl

/-- Total weight of a cons list adds the head weight. -/
@[simp, scoped grind =]
theorem softWeightSum_cons (p : WeightedPoint α) (pts : List (WeightedPoint α)) :
    softWeightSum (p :: pts) = p.weight + softWeightSum pts := rfl

/-- Sum of squared weights of the empty list is `0`. -/
@[simp, scoped grind =]
theorem softWeightSqSum_nil : softWeightSqSum ([] : List (WeightedPoint α)) = 0 := rfl

/-- Sum of squared weights of a cons list adds the squared head weight. -/
@[simp, scoped grind =]
theorem softWeightSqSum_cons (p : WeightedPoint α) (pts : List (WeightedPoint α)) :
    softWeightSqSum (p :: pts) = p.weight * p.weight + softWeightSqSum pts := rfl

/-- Integer multiplicity scaling factor `s = (k - 1) * S₁ / (T ^ 2 - (k - 1) * S₂) + 1`, guarded
to `0` when `S₁ < T` so `s ≤ (k - 1) * S₁ + 1` holds unconditionally even for binary `T`. -/
@[expose] def softScale (k T : ℕ) (pts : List (WeightedPoint α)) : ℕ :=
  let S₁ := softWeightSum pts
  if S₁ < T then 0
  else
    let S₂ := softWeightSqSum pts
    let b := (k - 1) * S₂
    (k - 1) * S₁ / (T ^ 2 - b) + 1

/-- Weighted degree bound `D = s * T - 1` for soft-decision interpolation, guarded to `0` when
`S₁ < T`. -/
@[expose] def softDegreeBound (k T : ℕ) (pts : List (WeightedPoint α)) : ℕ :=
  if softWeightSum pts < T then 0 else softScale k T pts * T - 1

variable [DecidableEq α]

/-- Executable weighted-multiplicity Guruswami–Sudan interpolant for soft-decision decoding with
threshold `T` and dimension `k`, returning `[]` immediately when `softWeightSum pts < T`. -/
@[expose] def softInterpolant (ops : FieldOps α) (k T : ℕ)
    (pts : List (WeightedPoint α)) : List (List α) :=
  if softWeightSum pts < T then []
  else
    let s := softScale k T pts
    let D := softDegreeBound k T pts
    ops.gsWeightedInterpolant (k - 1) D
      (pts.map fun p => (p.point, p.symbol, s * p.weight))

/-- Support-only constant-polynomial candidates `[a]` from positive-weight observations,
deduplicated modulo `ops.norm`. Independent of field size `q` and exact whenever `1 ≤ T`. -/
@[expose] def supportConstCandidates (ops : FieldOps α)
    (pts : List (WeightedPoint α)) : List (List α) :=
  ((((pts.filter fun p => decide (0 < p.weight)).map WeightedPoint.symbol).eraseDupsBy
      fun a b => decide (ops.norm a = ops.norm b)).map fun a => [a])

/-- Weighted agreement score of a candidate polynomial `cs` on `pts`, summing `p.weight` over all
observations where `ops.peval cs p.point` matches `p.symbol` modulo `ops.norm`. -/
@[expose] def weightedScore (ops : FieldOps α) (cs : List α)
    (pts : List (WeightedPoint α)) : ℕ :=
  ((pts.filter fun p =>
    decide (ops.norm (ops.peval cs p.point) = ops.norm p.symbol)).map WeightedPoint.weight).sum

/-- Filter candidate coefficient rows to those achieving weighted agreement score at least `T`. -/
@[expose] def filterWeightedScore (ops : FieldOps α) (T : ℕ)
    (pts : List (WeightedPoint α)) (candidates : List (List α)) : List (List α) :=
  candidates.filter fun cs => decide (T ≤ ops.weightedScore cs pts)

/-- Parameterized weighted soft-decision Guruswami–Sudan decoder. Guards impossible thresholds
`softWeightSum pts < T`, uses support-only constant checking at `k = 1`, and delegates bivariate
root finding at `k ≥ 2` to `findRoots`. -/
@[expose] def gsSoftDecodeWith (ops : FieldOps α)
    (findRoots : List (List α) → ℕ → List (List α))
    (k T : ℕ) (pts : List (WeightedPoint α)) : List (List α) :=
  if softWeightSum pts < T then []
  else
    let candidates :=
      if k = 1 then ops.supportConstCandidates pts
      else findRoots (ops.softInterpolant k T pts) k
    ops.filterWeightedScore T pts candidates

/-- Executable weighted soft-decision Guruswami–Sudan decoder using exhaustive field enumeration
`ops.nodeEnum q` in Roth–Ruckenstein. -/
@[expose] def gsSoftDecode (ops : FieldOps α) (q k T : ℕ)
    (pts : List (WeightedPoint α)) : List (List α) :=
  ops.gsSoftDecodeWith (ops.rrRoots (ops.nodeEnum q)) k T pts

/-- Flatten list-recovery coordinate observations into unit-weight `WeightedPoint` entries,
deduplicating candidate symbols within each coordinate modulo `ops.norm`. -/
@[expose] def recoveryWeightedPoints (ops : FieldOps α)
    (pts : List (RecoveryPoint α)) : List (WeightedPoint α) :=
  pts.flatMap fun r =>
    (r.symbols.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).map fun y =>
      ⟨r.point, y, 1⟩

/-- Parameterized Reed–Solomon list recovery, reducing coordinate symbol lists to unit-weight
soft-decision decoding with threshold `pts.length - e`. -/
@[expose] def rsListRecoverWith (ops : FieldOps α)
    (findRoots : List (List α) → ℕ → List (List α))
    (k e : ℕ) (pts : List (RecoveryPoint α)) : List (List α) :=
  ops.gsSoftDecodeWith findRoots k (pts.length - e) (ops.recoveryWeightedPoints pts)

/-- Executable Reed–Solomon list recovery using exhaustive field enumeration `ops.nodeEnum q`
in Roth–Ruckenstein. -/
@[expose] def rsListRecover (ops : FieldOps α) (q k e : ℕ)
    (pts : List (RecoveryPoint α)) : List (List α) :=
  ops.rsListRecoverWith (ops.rrRoots (ops.nodeEnum q)) k e pts

end Defs

/-! ### Algebraic correspondence and correctness -/

section StructuralLemmas

variable {α : Type}

/-- `softWeightSum pts` equals the `Finset` sum of weights over `Fin pts.length`. -/
theorem softWeightSum_eq_sum_fin (pts : List (WeightedPoint α)) :
    softWeightSum pts = ∑ i : Fin pts.length, pts[i].weight := by
  rw [softWeightSum, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) (by simp))

/-- `softWeightSqSum pts` equals the `Finset` sum of squared weights over `Fin pts.length`. -/
theorem softWeightSqSum_eq_sum_fin (pts : List (WeightedPoint α)) :
    softWeightSqSum pts = ∑ i : Fin pts.length, pts[i].weight ^ 2 := by
  rw [softWeightSqSum, ← List.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp [sq])

/-- `softScale` is unconditionally bounded by `(k - 1) * softWeightSum pts + 1`. -/
theorem softScale_le (k T : ℕ) (pts : List (WeightedPoint α)) :
    softScale k T pts ≤ (k - 1) * softWeightSum pts + 1 := by
  unfold softScale
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.add_le_add_right (Nat.div_le_self _ _) 1

/-- `softDegreeBound` is unconditionally bounded by `((k - 1) * S₁ + 1) * S₁`. -/
theorem softDegreeBound_le (k T : ℕ) (pts : List (WeightedPoint α)) :
    softDegreeBound k T pts ≤ ((k - 1) * softWeightSum pts + 1) * softWeightSum pts := by
  unfold softDegreeBound
  split_ifs with hlt
  · exact Nat.zero_le _
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (softScale_le k T pts) (Nat.le_of_not_lt hlt))

end StructuralLemmas

namespace Lawful

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
  {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- `ops.weightedScore cs pts` equals the `Finset` sum of weights over all observations in `pts`
where `ofCoeffList (cs.map toField)` agrees with the received symbol. -/
theorem weightedScore_eq_sum_fin [DecidableEq F] (h : ops.Lawful toField q)
    (cs : List α) (pts : List (WeightedPoint α)) :
    ops.weightedScore cs pts =
      ∑ i ∈ {i : Fin pts.length |
          (ofCoeffList (cs.map toField)).eval (toField pts[i].point) = toField pts[i].symbol},
        pts[i].weight := by
  rw [weightedScore, List.sum_map_filter, Finset.sum_filter, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => ?_)
  simp [h.norm_eq_iff, h.toRingLawful.toRing_peval]

private theorem degree_lt_one_of_mem_supportConstCandidates
    {pts : List (WeightedPoint α)} {cs : List α} (hcs : cs ∈ ops.supportConstCandidates pts) :
    (ofCoeffList (cs.map toField)).degree < (1 : ℕ) := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hcs
  simpa only [List.length_map, List.length_cons, List.length_nil] using
    degree_ofCoeffList_lt ([a].map toField)

/-- Every constant polynomial achieving positive weighted score on `pts` has a representative
row `[a]` in `ops.supportConstCandidates pts`. -/
private theorem exists_mem_supportConstCandidates [DecidableEq F] (h : ops.Lawful toField q)
    {pts : List (WeightedPoint α)} {P : F[X]} (hd : P.degree < (1 : ℕ))
    (hpos : 1 ≤ ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
      pts[i].weight) :
    ∃ cs ∈ ops.supportConstCandidates pts, ofCoeffList (cs.map toField) = P := by
  have hex : ∃ i ∈ ({i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol} :
      Finset (Fin pts.length)), 0 < pts[i].weight := by
    by_contra! hall
    have hzero : ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
        pts[i].weight = 0 :=
      Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hall i hi)
    omega
  obtain ⟨i, hi, hwpos⟩ := hex
  have heval : P.eval (toField pts[i].point) = toField pts[i].symbol := (Finset.mem_filter.1 hi).2
  have hp0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero (natDegree_le_pred_of_degree_lt hd)
  have hPconst : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hp0
  have hcoeff : P.coeff 0 = toField pts[i].symbol := by
    rw [hPconst, eval_C] at heval
    exact heval
  have hmem_filt : pts[i].symbol ∈ (pts.filter fun p => decide (0 < p.weight)).map
      WeightedPoint.symbol :=
    List.mem_map.2 ⟨pts[i], List.mem_filter.2 ⟨List.getElem_mem i.isLt, decide_eq_true hwpos⟩, rfl⟩
  obtain ⟨a, ha, hrel⟩ := List.exists_mem_eraseDupsBy
    (r := fun x y => decide (ops.norm x = ops.norm y)) hmem_filt
  have ha_val : toField a = P.coeff 0 := by
    rcases hrel with rfl | hnorm
    · exact hcoeff.symm
    · rw [hcoeff, ← h.norm_eq_iff, (of_decide_eq_true hnorm).symm]
  refine ⟨[a], List.mem_map.2 ⟨a, ha, rfl⟩, ?_⟩
  rw [List.map_cons, List.map_nil, ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero, ha_val,
    ← hPconst]

/-- `softInterpolant` always has `(1, k - 1)`-weighted degree at most `softDegreeBound k T pts`. -/
theorem weightedDegreeLE_bivariateOfCoeffs_softInterpolant (h : ops.Lawful toField q)
    (k T : ℕ) (pts : List (WeightedPoint α)) :
    Code.Sudan.WeightedDegreeLE (k - 1) (softDegreeBound k T pts)
      (bivariateOfCoeffs toField (ops.softInterpolant k T pts)) := by
  unfold softInterpolant
  split_ifs
  · intro a b h0
    simp only [bivariateOfCoeffs, List.map_nil, ofCoeffList_nil, Polynomial.coeff_zero] at h0
    exact (h0 rfl).elim
  · exact h.weightedDegreeLE_bivariateOfCoeffs_gsWeightedInterpolant _ _ _

/-- **Algebraic interpolant certificate for `softInterpolant`.** Whenever `2 ≤ k`,
`T ≤ softWeightSum pts`, and `(k - 1) * softWeightSqSum pts < T ^ 2`, `softInterpolant` produces
a valid `IsWeightedInterpolant` with multiplicities `s * pts[i].weight` and weighted degree bound
`softDegreeBound k T pts`. -/
theorem isWeightedInterpolant_bivariateOfCoeffs_softInterpolant (h : ops.Lawful toField q)
    {k T : ℕ} {pts : List (WeightedPoint α)} (hk : 2 ≤ k) (hTle : T ≤ softWeightSum pts)
    (hT : (k - 1) * softWeightSqSum pts < T ^ 2) :
    Code.GuruswamiSudan.IsWeightedInterpolant
      (fun i : Fin pts.length => toField pts[i].point)
      (fun i : Fin pts.length => toField pts[i].symbol)
      (fun i : Fin pts.length => softScale k T pts * pts[i].weight)
      (k - 1) (softDegreeBound k T pts)
      (bivariateOfCoeffs toField (ops.softInterpolant k T pts)) := by
  have hnot : ¬ softWeightSum pts < T := Nat.not_lt.2 hTle
  have hs_eq : softScale k T pts =
      (k - 1) * softWeightSum pts / (T ^ 2 - (k - 1) * softWeightSqSum pts) + 1 := by
    simp [softScale, hnot]
  have hD_eq : softDegreeBound k T pts = softScale k T pts * T - 1 := by
    simp [softDegreeBound, hnot]
  obtain ⟨_, _, hineq⟩ := Code.guruswamiSudan_weighted_ineq (d := k - 1)
    (S₁ := softWeightSum pts) (S₂ := softWeightSqSum pts) hT
  set s := softScale k T pts
  set D := softDegreeBound k T pts
  have hineq' : (k - 1) * (s ^ 2 * softWeightSqSum pts + s * softWeightSum pts) <
      (D + 1) * (D + 2) := by
    simpa only [s, D, hs_eq, hD_eq] using hineq
  let ptsW := pts.map fun p => (p.point, p.symbol, s * p.weight)
  have hsum_lt : ∑ i : Fin ptsW.length,
      (Prod.snd ∘ Prod.snd) ptsW[i] * ((Prod.snd ∘ Prod.snd) ptsW[i] + 1) / 2 <
      #(Code.Sudan.monomials (k - 1) D) := by
    refine Code.GuruswamiSudan.sum_mul_succ_div_two_lt_card_monomials_of_lt (by omega) ?_
    have hsq : ∑ i : Fin ptsW.length, ((Prod.snd ∘ Prod.snd) ptsW[i]) ^ 2 =
        s ^ 2 * softWeightSqSum pts := by
      rw [softWeightSqSum_eq_sum_fin, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i.cast (List.length_map _)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.cast (List.length_map _).symm, Finset.mem_univ _, by ext; rfl⟩)
        fun i _ => ?_
      simp only [ptsW, Fin.getElem_fin, List.getElem_map, Function.comp_apply, Fin.val_cast]
      ring
    have hlin : ∑ i : Fin ptsW.length, (Prod.snd ∘ Prod.snd) ptsW[i] =
        s * softWeightSum pts := by
      rw [softWeightSum_eq_sum_fin, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i.cast (List.length_map _)) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.cast (List.length_map _).symm, Finset.mem_univ _, by ext; rfl⟩)
        fun i _ => by
          simp only [ptsW, Fin.getElem_fin, List.getElem_map, Function.comp_apply, Fin.val_cast]
    simpa only [hsq, hlin] using hineq'
  have hW := h.isWeightedInterpolant_bivariateOfCoeffs_gsWeightedInterpolant hsum_lt
  have hinterp_eq : ops.softInterpolant k T pts = ops.gsWeightedInterpolant (k - 1) D ptsW := by
    simp [softInterpolant, hnot, ptsW, s, D]
  rw [hinterp_eq]
  refine ⟨hW.ne_zero, hW.weightedDegree_le, fun i => ?_⟩
  have hvan := hW.vanishes (i.cast (List.length_map _).symm)
  simpa only [ptsW, Fin.getElem_fin, List.getElem_map, Fin.val_cast, Function.comp_apply] using hvan

/-- **Row-count bound for parameterized soft-decision decoding.** Whenever `findRoots` returns at
most the `Y`-degree of `softInterpolant` on the interpolation branch (`2 ≤ k` and
`T ≤ softWeightSum pts`), the output list size `L` satisfies
`L * (k - 1) ≤ softDegreeBound k T pts`. -/
theorem length_gsSoftDecodeWith_mul_le (h : ops.Lawful toField q)
    {findRoots : List (List α) → ℕ → List (List α)} (k T : ℕ) (pts : List (WeightedPoint α))
    (hlen : 2 ≤ k → T ≤ softWeightSum pts →
      (findRoots (ops.softInterpolant k T pts) k).length ≤
        (bivariateOfCoeffs toField (ops.softInterpolant k T pts)).natDegree) :
    (ops.gsSoftDecodeWith findRoots k T pts).length * (k - 1) ≤ softDegreeBound k T pts := by
  unfold gsSoftDecodeWith filterWeightedScore
  split_ifs with hlt hk1
  · simp
  · simp [hk1]
  · by_cases hk2 : 2 ≤ k
    · exact (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans
        (hlen hk2 (Nat.le_of_not_lt hlt)))).trans
        (h.weightedDegreeLE_bivariateOfCoeffs_softInterpolant k T pts).natDegree_mul_le
    · have hk0 : k - 1 = 0 := by omega
      simp [hk0]

/-- **Row-count bound for unary `gsSoftDecode`.** -/
theorem length_gsSoftDecode_mul_le (h : ops.Lawful toField q) (k T : ℕ)
    (pts : List (WeightedPoint α)) :
    (ops.gsSoftDecode q k T pts).length * (k - 1) ≤ softDegreeBound k T pts :=
  h.length_gsSoftDecodeWith_mul_le k T pts fun _ _ =>
    h.length_rrRoots_le h.nodup_map_nodeEnum _ k

/-- **Exact soundness and completeness of parameterized weighted soft-decision decoding.**
With pairwise distinct `(point, symbol)` pairs in `F`, `1 ≤ k`, `(k - 1) * S₂ < T ^ 2`, and any
root extractor `findRoots` that is sound and complete on `softInterpolant` when `2 ≤ k` and
`T ≤ softWeightSum pts`, `gsSoftDecodeWith` lists exactly the polynomials of degree less than `k`
with weighted agreement score at least `T` (returning `[]` when `softWeightSum pts < T`). -/
theorem mem_gsSoftDecodeWith_iff [DecidableEq F] (h : ops.Lawful toField q)
    {findRoots : List (List α) → ℕ → List (List α)}
    {k T : ℕ} {pts : List (WeightedPoint α)}
    (hpair : Function.Injective fun i : Fin pts.length =>
      (toField pts[i].point, toField pts[i].symbol))
    (hk : 1 ≤ k) (hT : (k - 1) * softWeightSqSum pts < T ^ 2)
    (hsound : 2 ≤ k → T ≤ softWeightSum pts →
      ∀ cs ∈ findRoots (ops.softInterpolant k T pts) k,
        (ofCoeffList (cs.map toField)).degree < k)
    (hcomp : ∀ {P : F[X]}, 2 ≤ k → T ≤ softWeightSum pts →
      bivariateOfCoeffs toField (ops.softInterpolant k T pts) ≠ 0 →
      P.degree < k → (bivariateOfCoeffs toField (ops.softInterpolant k T pts)).eval P = 0 →
      ∃ cs ∈ findRoots (ops.softInterpolant k T pts) k, ofCoeffList (cs.map toField) = P)
    (P : F[X]) :
    P ∈ (ops.gsSoftDecodeWith findRoots k T pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        T ≤ ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
          pts[i].weight := by
  by_cases hlt : softWeightSum pts < T
  · simp only [gsSoftDecodeWith, hlt, ↓reduceIte, List.map_nil, List.not_mem_nil, false_iff,
      not_and, not_le]
    intro _
    have hle : ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
        pts[i].weight ≤ softWeightSum pts := by
      rw [softWeightSum_eq_sum_fin]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hTle : T ≤ softWeightSum pts := Nat.le_of_not_lt hlt
  have hTpos : 1 ≤ T := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hT
  by_cases hk1 : k = 1
  · subst hk1
    simp only [gsSoftDecodeWith, filterWeightedScore, hlt, ↓reduceIte, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨cs, ⟨hcs, hsc⟩, rfl⟩
      rw [h.weightedScore_eq_sum_fin] at hsc
      exact ⟨degree_lt_one_of_mem_supportConstCandidates hcs, hsc⟩
    · rintro ⟨hd, hsc⟩
      obtain ⟨cs, hcs, hc⟩ := h.exists_mem_supportConstCandidates hd (hTpos.trans hsc)
      exact ⟨cs, ⟨hcs, by rw [h.weightedScore_eq_sum_fin, hc]; exact hsc⟩, hc⟩
  have hk2 : 2 ≤ k := by omega
  have hQ := h.isWeightedInterpolant_bivariateOfCoeffs_softInterpolant hk2 hTle hT
  have hD1 : softDegreeBound k T pts + 1 = softScale k T pts * T := by
    have hs1 : 1 ≤ softScale k T pts := by simp [softScale, hlt]
    have hD : softDegreeBound k T pts = softScale k T pts * T - 1 := by
      simp [softDegreeBound, hlt]
    rw [hD]
    exact Nat.sub_add_cancel (Nat.mul_pos hs1 hTpos)
  simp only [gsSoftDecodeWith, filterWeightedScore, hlt, hk1, ↓reduceIte, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨cs, ⟨hcs, hsc⟩, rfl⟩
    rw [h.weightedScore_eq_sum_fin] at hsc
    exact ⟨hsound hk2 hTle cs hcs, hsc⟩
  · rintro ⟨hd, hsc⟩
    have hagree : softDegreeBound k T pts <
        ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
          softScale k T pts * pts[i].weight := by
      rw [← Finset.mul_sum]
      have hmul := Nat.mul_le_mul_left (softScale k T pts) hsc
      omega
    have hroot : (bivariateOfCoeffs toField (ops.softInterpolant k T pts)).eval P = 0 :=
      hQ.eval_eq_zero_of_pair_injective hpair (natDegree_le_pred_of_degree_lt hd) hagree
    obtain ⟨cs, hcs, hc⟩ := hcomp hk2 hTle hQ.ne_zero hd hroot
    exact ⟨cs, ⟨hcs, by rw [h.weightedScore_eq_sum_fin, hc]; exact hsc⟩, hc⟩

/-- **Exact soundness and completeness of unary `gsSoftDecode`.** -/
theorem mem_gsSoftDecode_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q)
    (hq : Fintype.card F = q) {k T : ℕ} {pts : List (WeightedPoint α)}
    (hpair : Function.Injective fun i : Fin pts.length =>
      (toField pts[i].point, toField pts[i].symbol))
    (hk : 1 ≤ k) (hT : (k - 1) * softWeightSqSum pts < T ^ 2) (P : F[X]) :
    P ∈ (ops.gsSoftDecode q k T pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        T ≤ ∑ i ∈ {i : Fin pts.length | P.eval (toField pts[i].point) = toField pts[i].symbol},
          pts[i].weight :=
  h.mem_gsSoftDecodeWith_iff hpair hk hT
    (fun _ _ _ hcs => (h.eval_eq_zero_of_mem_rrRoots hcs).2.1)
    (fun _ _ hQ hd hroot =>
      let ⟨cs, hcs, _, hc⟩ :=
        h.exists_mem_rrRoots_of_eval_eq_zero (h.mem_map_nodeEnum hq) hQ hd hroot
      ⟨cs, hcs, hc⟩) P

/-! ### List recovery correspondence -/

private theorem eraseDupsBy_norm_nodup (h : ops.Lawful toField q) (l : List α) :
    ((l.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).map toField).Nodup := by
  have hnd := List.nodup_map_eraseDupsBy ops.norm l
  rw [List.Nodup, List.pairwise_map] at hnd ⊢
  exact hnd.imp fun hne heq => hne ((h.norm_eq_iff _ _).2 heq)

private theorem toFinset_map_eraseDupsBy_norm [DecidableEq F] (h : ops.Lawful toField q)
    (l : List α) :
    ((l.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).map toField).toFinset =
      (l.map toField).toFinset := by
  ext y
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, List.eraseDupsBy_sublist.subset ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hrel⟩ := List.exists_mem_eraseDupsBy
      (r := fun x y => decide (ops.norm x = ops.norm y)) ha
    rcases hrel with rfl | hnorm
    · exact ⟨a, hb, rfl⟩
    · exact ⟨b, hb, ((h.norm_eq_iff _ _).1 (of_decide_eq_true hnorm)).symm⟩

private theorem length_eraseDupsBy_norm [DecidableEq F] (h : ops.Lawful toField q) (l : List α) :
    (l.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).length =
      (l.map toField).toFinset.card := by
  rw [← List.length_map (f := toField),
    ← List.toFinset_card_of_nodup (h.eraseDupsBy_norm_nodup l),
    h.toFinset_map_eraseDupsBy_norm l]

/-- Squared weight sum of `ops.recoveryWeightedPoints pts` equals the total number of distinct
decoded symbols across all coordinates of `pts`. -/
theorem softWeightSqSum_recoveryWeightedPoints [DecidableEq F] (h : ops.Lawful toField q)
    (pts : List (RecoveryPoint α)) :
    softWeightSqSum (ops.recoveryWeightedPoints pts) =
      ∑ i : Fin pts.length, (pts[i].symbols.map toField).toFinset.card := by
  induction pts with
  | nil => simp [recoveryWeightedPoints]
  | cons r rs ih =>
    have hmap : ∀ l : List α,
        softWeightSqSum (l.map fun y => (⟨r.point, y, 1⟩ : WeightedPoint α)) = l.length := fun l =>
      by rw [softWeightSqSum, List.sum_map_eq_length_mul (R := ℕ) (c := 1) (by simp),
        List.length_map, mul_one, Nat.cast_id]
    have hsq_append : ∀ l₁ l₂ : List (WeightedPoint α),
        softWeightSqSum (l₁ ++ l₂) = softWeightSqSum l₁ + softWeightSqSum l₂ := by
      intro l₁ l₂
      simp [softWeightSqSum, List.map_append, List.sum_append]
    rw [recoveryWeightedPoints, List.flatMap_cons, hsq_append, hmap,
      h.length_eraseDupsBy_norm, ← recoveryWeightedPoints, ih]
    simpa only [List.length_cons, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ] using
      (Fin.sum_univ_succ (n := rs.length)
        fun i : Fin (rs.length + 1) => ((r :: rs)[i].symbols.map toField).toFinset.card).symm

/-- Flattening distinct-point coordinate lists via `ops.recoveryWeightedPoints` yields pairwise
distinct `(point, symbol)` pairs in `F`. -/
theorem pair_injective_recoveryWeightedPoints (h : ops.Lawful toField q)
    {pts : List (RecoveryPoint α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].point) :
    Function.Injective fun i : Fin (ops.recoveryWeightedPoints pts).length =>
      (toField (ops.recoveryWeightedPoints pts)[i].point,
        toField (ops.recoveryWeightedPoints pts)[i].symbol) := by
  have hpts_nodup : (pts.map fun r => toField r.point).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    have hi : i.val < pts.length := by simpa using i.isLt
    have hj : j.val < pts.length := by simpa using j.isLt
    simp only [List.getElem_map] at heq
    have hfin : (⟨i.val, hi⟩ : Fin pts.length) = ⟨j.val, hj⟩ := hinj heq
    exact Fin.ext (Fin.mk.inj hfin)
  have hnodup : ((ops.recoveryWeightedPoints pts).map fun p =>
      (toField p.point, toField p.symbol)).Nodup := by
    rw [recoveryWeightedPoints, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · rw [List.map_map]
      have hnd := h.eraseDupsBy_norm_nodup r.symbols
      rw [List.Nodup, List.pairwise_map] at hnd ⊢
      exact hnd.imp fun hne heq => hne (Prod.mk.inj heq).2
    · rw [List.Nodup, List.pairwise_map] at hpts_nodup
      refine hpts_nodup.imp fun hne z hz1 hz2 => ?_
      rw [List.mem_map] at hz1 hz2
      obtain ⟨_, hm1, rfl⟩ := hz1
      obtain ⟨_, hm2, heq⟩ := hz2
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm1
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hm2
      exact hne (Prod.mk.inj heq).1.symm
  intro i j heq
  have hi : i.val < ((ops.recoveryWeightedPoints pts).map fun p =>
      (toField p.point, toField p.symbol)).length := by simp
  have hj : j.val < ((ops.recoveryWeightedPoints pts).map fun p =>
      (toField p.point, toField p.symbol)).length := by simp
  exact Fin.ext ((hnodup.getElem_inj_iff (i := i.val) (j := j.val) (hi := hi) (hj := hj)).1
    (by simpa only [List.getElem_map, Fin.getElem_fin] using heq))

private theorem count_match_eraseDupsBy_norm [DecidableEq F] (h : ops.Lawful toField q)
    (l : List α) (val : F) :
    ((l.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).filter
        fun y => decide (val = toField y)).length =
      if val ∈ (l.map toField).toFinset then 1 else 0 := by
  set l' := l.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)
  have hnd : (l'.map toField).Nodup := h.eraseDupsBy_norm_nodup l
  have htf : (l'.map toField).toFinset = (l.map toField).toFinset :=
    h.toFinset_map_eraseDupsBy_norm l
  simp only [← htf, List.mem_toFinset]
  have hcount : (l'.filter fun y => decide (val = toField y)).length =
      (l'.map toField).count val := by
    rw [List.count_eq_length_filter, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun y _ => ?_
    simp [Bool.beq_eq_decide_eq, eq_comm]
  rw [hcount]
  split_ifs with hm
  · exact List.count_eq_one_of_mem hnd hm
  · exact List.count_eq_zero_of_not_mem hm

/-- Weighted agreement of `P` on `ops.recoveryWeightedPoints pts` equals the number of coordinates
where `P.eval (toField pts[i].point)` lies in the coordinate's candidate symbol set. -/
theorem sum_recoveryWeightedPoints_eq_card [DecidableEq F] (h : ops.Lawful toField q)
    (pts : List (RecoveryPoint α)) (P : F[X]) :
    (∑ i ∈ {i : Fin (ops.recoveryWeightedPoints pts).length |
        P.eval (toField (ops.recoveryWeightedPoints pts)[i].point) =
          toField (ops.recoveryWeightedPoints pts)[i].symbol},
        (ops.recoveryWeightedPoints pts)[i].weight) =
      #{i : Fin pts.length |
        P.eval (toField pts[i].point) ∈ (pts[i].symbols.map toField).toFinset} := by
  trans (((ops.recoveryWeightedPoints pts).filter fun p =>
      decide (P.eval (toField p.point) = toField p.symbol)).map WeightedPoint.weight).sum
  · rw [List.sum_map_filter, Finset.sum_filter, ← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) (by simp))
  induction pts with
  | nil => simp [recoveryWeightedPoints]
  | cons r rs ih =>
    rw [recoveryWeightedPoints, List.flatMap_cons, List.filter_append, List.map_append,
      List.sum_append, ← recoveryWeightedPoints, ih]
    have hhead :
        ((((r.symbols.eraseDupsBy fun a b => decide (ops.norm a = ops.norm b)).map
            fun y => (⟨r.point, y, 1⟩ : WeightedPoint α)).filter
              fun p => decide (P.eval (toField p.point) = toField p.symbol)).map
                WeightedPoint.weight).sum =
          if P.eval (toField r.point) ∈ (r.symbols.map toField).toFinset then 1 else 0 := by
      rw [List.filter_map, List.map_map,
        List.sum_map_eq_length_mul (R := ℕ)
          (f := WeightedPoint.weight ∘ fun y => (⟨r.point, y, 1⟩ : WeightedPoint α))
          (c := 1) (fun _ _ => rfl),
        mul_one, Nat.cast_id]
      exact h.count_match_eraseDupsBy_norm r.symbols (P.eval (toField r.point))
    rw [hhead, Finset.card_filter, Finset.card_filter]
    symm
    have hsucc := Fin.sum_univ_succ (n := rs.length) fun i : Fin (rs.length + 1) =>
      if P.eval (toField (r :: rs)[i].point) ∈ ((r :: rs)[i].symbols.map toField).toFinset
      then 1 else 0
    simp only [List.length_cons, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ] at hsucc ⊢
    exact hsucc

/-- **Exact soundness and completeness of parameterized Reed–Solomon list recovery.**
With distinct evaluation points `toField pts[i].point`, per-coordinate distinct symbol count
bounded by `ℓ`, `1 ≤ k`, `pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2`, and any root extractor
`findRoots` that is sound and complete on the interpolation branch (`2 ≤ k` and
`pts.length - e ≤ softWeightSum (ops.recoveryWeightedPoints pts)`), `rsListRecoverWith` lists
exactly the polynomials of degree less than `k` disagreeing with the coordinate lists on at most
`e` coordinates. -/
theorem mem_rsListRecoverWith_iff [DecidableEq F] (h : ops.Lawful toField q)
    {findRoots : List (List α) → ℕ → List (List α)}
    {k e ℓ : ℕ} {pts : List (RecoveryPoint α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].point)
    (hbound : ∀ i : Fin pts.length, (pts[i].symbols.map toField).toFinset.card ≤ ℓ)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2)
    (hsound : 2 ≤ k → pts.length - e ≤ softWeightSum (ops.recoveryWeightedPoints pts) →
      ∀ cs ∈ findRoots (ops.softInterpolant k (pts.length - e)
          (ops.recoveryWeightedPoints pts)) k,
        (ofCoeffList (cs.map toField)).degree < k)
    (hcomp : ∀ {P : F[X]}, 2 ≤ k →
      pts.length - e ≤ softWeightSum (ops.recoveryWeightedPoints pts) →
      bivariateOfCoeffs toField (ops.softInterpolant k (pts.length - e)
        (ops.recoveryWeightedPoints pts)) ≠ 0 →
      P.degree < k →
      (bivariateOfCoeffs toField (ops.softInterpolant k (pts.length - e)
        (ops.recoveryWeightedPoints pts))).eval P = 0 →
      ∃ cs ∈ findRoots (ops.softInterpolant k (pts.length - e)
        (ops.recoveryWeightedPoints pts)) k, ofCoeffList (cs.map toField) = P)
    (P : F[X]) :
    P ∈ (ops.rsListRecoverWith findRoots k e pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        #{i : Fin pts.length |
          P.eval (toField pts[i].point) ∉ (pts[i].symbols.map toField).toFinset} ≤ e := by
  have hS2_le : softWeightSqSum (ops.recoveryWeightedPoints pts) ≤ pts.length * ℓ := by
    rw [h.softWeightSqSum_recoveryWeightedPoints pts]
    calc ∑ i : Fin pts.length, (pts[i].symbols.map toField).toFinset.card
        ≤ ∑ _i : Fin pts.length, ℓ := Finset.sum_le_sum fun i _ => hbound i
      _ = pts.length * ℓ := by simp
  have hT : (k - 1) * softWeightSqSum (ops.recoveryWeightedPoints pts) < (pts.length - e) ^ 2 := by
    have hmul : (k - 1) * softWeightSqSum (ops.recoveryWeightedPoints pts) ≤
        pts.length * (k - 1) * ℓ := by
      have := Nat.mul_le_mul_left (k - 1) hS2_le
      nlinarith
    exact hmul.trans_lt he
  have he_lt : e < pts.length := by
    by_contra hle
    have hsub0 : pts.length - e = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hle)
    rw [hsub0] at he
    simp at he
  rw [rsListRecoverWith,
    h.mem_gsSoftDecodeWith_iff (h.pair_injective_recoveryWeightedPoints hinj) hk hT hsound hcomp P,
    h.sum_recoveryWeightedPoints_eq_card pts P]
  have hpart :
      #{i : Fin pts.length |
        P.eval (toField pts[i].point) ∈ (pts[i].symbols.map toField).toFinset} +
      #{i : Fin pts.length |
        P.eval (toField pts[i].point) ∉ (pts[i].symbols.map toField).toFinset} = pts.length := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun i : Fin pts.length =>
          P.eval (toField pts[i].point) ∈ (pts[i].symbols.map toField).toFinset)
  exact and_congr_right fun _ => by omega

/-- **Exact soundness and completeness of unary `rsListRecover`.** -/
theorem mem_rsListRecover_iff [Fintype F] [DecidableEq F] (h : ops.Lawful toField q)
    (hq : Fintype.card F = q) {k e ℓ : ℕ} {pts : List (RecoveryPoint α)}
    (hinj : Function.Injective fun i : Fin pts.length => toField pts[i].point)
    (hbound : ∀ i : Fin pts.length, (pts[i].symbols.map toField).toFinset.card ≤ ℓ)
    (hk : 1 ≤ k) (he : pts.length * (k - 1) * ℓ < (pts.length - e) ^ 2) (P : F[X]) :
    P ∈ (ops.rsListRecover q k e pts).map (fun cs => ofCoeffList (cs.map toField)) ↔
      P.degree < k ∧
        #{i : Fin pts.length |
          P.eval (toField pts[i].point) ∉ (pts[i].symbols.map toField).toFinset} ≤ e :=
  h.mem_rsListRecoverWith_iff hinj hbound hk he
    (fun _ _ _ hcs => (h.eval_eq_zero_of_mem_rrRoots hcs).2.1)
    (fun _ _ hQ hd hroot =>
      let ⟨cs, hcs, _, hc⟩ :=
        h.exists_mem_rrRoots_of_eval_eq_zero (h.mem_map_nodeEnum hq) hQ hd hroot
      ⟨cs, hcs, hc⟩) P

/-- **Row-count bound for unary `rsListRecover`.** -/
theorem length_rsListRecover_mul_le (h : ops.Lawful toField q) (k e : ℕ)
    (pts : List (RecoveryPoint α)) :
    (ops.rsListRecover q k e pts).length * (k - 1) ≤
      softDegreeBound k (pts.length - e) (ops.recoveryWeightedPoints pts) :=
  h.length_gsSoftDecode_mul_le k (pts.length - e) (ops.recoveryWeightedPoints pts)

end Lawful

/-! ### Compositional multi-tape polynomial-time certificates -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α}
  {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
  {s : γ → π} {q k T e : γ → ℕ} {pts : γ → List (WeightedPoint α)}

/-- Polynomial-time certificate for `softWeightSum` (unary output). -/
private theorem softWeightSum (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => FieldOps.softWeightSum (pts x)) encIn encUnary := by
  unfold FieldOps.softWeightSum
  exact unary_sum.comp (mapWithInput hpts (encWeightedPoint_weight_polyTime α encα (snd _ _)))

/-- Polynomial-time certificate for `softWeightSqSum` (unary output). -/
private theorem softWeightSqSum (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => FieldOps.softWeightSqSum (pts x)) encIn encUnary := by
  unfold FieldOps.softWeightSqSum
  have hw := encWeightedPoint_weight_polyTime α encα (snd encIn (encWeightedPoint α encα))
  exact unary_sum.comp (mapWithInput hpts (unary_mul' hw hw))

private theorem cappedThreshold_pt (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => if FieldOps.softWeightSum (pts x) < T x then 0 else T x)
      encIn encUnary := by
  have hS₁ := softWeightSum hpts
  have hcond : ComputableInPolyTime (fun x => decide (FieldOps.softWeightSum (pts x) < T x))
      encIn encBool := binary_lt' (unary_to_binary.comp hS₁) hT
  exact binary_to_unary_bounded (ite_decide hcond (const 0) hT) hS₁ fun x => by
    split_ifs <;> omega

/-- Polynomial-time certificate for `softScale` (unary `k`, binary `T`, unary output). -/
private theorem softScale (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => FieldOps.softScale (k x) (T x) (pts x)) encIn encUnary := by
  have hS₁ := softWeightSum hpts
  have hcond : ComputableInPolyTime (fun x => decide (FieldOps.softWeightSum (pts x) < T x))
      encIn encBool := binary_lt' (unary_to_binary.comp hS₁) hT
  have hTcap := cappedThreshold_pt hT hpts
  have hd := unary_sub' hk (const 1)
  have hb := unary_mul' hd (softWeightSqSum hpts)
  have hbody := unary_add'
    (unary_div' (unary_mul' hd hS₁) (unary_sub' (unary_mul' hTcap hTcap) hb)) (const 1)
  exact (ite_decide hcond (const 0) hbody).of_enc_eq fun x => by
    dsimp only [FieldOps.softScale]
    split_ifs <;> simp [sq]

/-- Polynomial-time certificate for `softDegreeBound` (unary `k`, binary `T`, unary output). -/
private theorem softDegreeBound (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => FieldOps.softDegreeBound (k x) (T x) (pts x))
      encIn encUnary := by
  have hcond : ComputableInPolyTime (fun x => decide (FieldOps.softWeightSum (pts x) < T x))
      encIn encBool := binary_lt' (unary_to_binary.comp (softWeightSum hpts)) hT
  have hbody := unary_sub'
    (unary_mul' (softScale hk hT hpts) (cappedThreshold_pt hT hpts)) (const 1)
  exact (ite_decide hcond (const 0) hbody).of_enc_eq fun x => by
    dsimp only [FieldOps.softDegreeBound]
    split_ifs <;> rfl

variable [DecidableEq α]

/-- Polynomial-time certificate for `softInterpolant` (arbitrary `encπ`, unary `k`, binary `T`). -/
theorem softInterpolant (h : IsPolyTime ops encπ encα)
    (hs : ComputableInPolyTime s encIn encπ)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).softInterpolant (k x) (T x) (pts x))
      encIn (encCoeffTable encα) := by
  have hS₁ := softWeightSum hpts
  have hcond : ComputableInPolyTime (fun x => decide (FieldOps.softWeightSum (pts x) < T x))
      encIn encBool := binary_lt' (unary_to_binary.comp hS₁) hT
  have hscale := softScale hk hT hpts
  have hdeg := softDegreeBound hk hT hpts
  have hpt := encWeightedPoint_point_polyTime α encα (snd encIn (encWeightedPoint α encα))
  have hsym := encWeightedPoint_symbol_polyTime α encα (snd encIn (encWeightedPoint α encα))
  have hwt := encWeightedPoint_weight_polyTime α encα (snd encIn (encWeightedPoint α encα))
  have hptsW : ComputableInPolyTime
      (fun x => (pts x).map fun p =>
        (p.point, p.symbol, FieldOps.softScale (k x) (T x) (pts x) * p.weight))
      encIn (encList (encProd encα (encProd encα encUnary))) :=
    mapWithInput hpts (hpt.prod (hsym.prod (unary_mul' (hscale.comp (fst _ _)) hwt)))
  have hinterp := h.gsWeightedInterpolant hs (unary_sub' hk (const 1)) hdeg hptsW
  exact (ite_decide hcond (const []) hinterp).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `supportConstCandidates` (independent of field size `q`). -/
private theorem supportConstCandidates (h : IsPolyTime ops encπ encα)
    (hs : ComputableInPolyTime s encIn encπ)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).supportConstCandidates (pts x))
      encIn (encCoeffTable encα) := by
  have hfilt : ComputableInPolyTime
      (fun x => (pts x).filter fun p => decide (0 < p.weight)) encIn (encWeightedPoints encα) :=
    filterWithInput hpts
      (unary_lt' (const 0) (encWeightedPoint_weight_polyTime α encα (snd _ _)))
  have hsyms : ComputableInPolyTime
      (fun x => ((pts x).filter fun p => decide (0 < p.weight)).map WeightedPoint.symbol)
      encIn (encList encα) :=
    mapWithInput hfilt (encWeightedPoint_symbol_polyTime α encα (snd _ _))
  have hdedup : ComputableInPolyTime
      (fun x =>
        (((pts x).filter fun p => decide (0 < p.weight)).map WeightedPoint.symbol).eraseDupsBy
          fun a b => decide ((ops (s x)).norm a = (ops (s x)).norm b))
      encIn (encList encα) := by
    refine eraseDupsByWithInput hsyms ?_
    have hpar := hs.comp (fst (encProd encIn encα) encα).fst'
    exact decide_eq' (h.norm hpar (fst (encProd encIn encα) encα).snd') (h.norm hpar (snd _ _))
  unfold FieldOps.supportConstCandidates
  exact mapWithInput hdedup (by polytime)

/-- Polynomial-time certificate for `weightedScore` (unary output). -/
private theorem weightedScore (h : IsPolyTime ops encπ encα)
    {cs : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcs : ComputableInPolyTime cs encIn (encList encα))
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).weightedScore (cs x) (pts x)) encIn encUnary := by
  have hfilt : ComputableInPolyTime
      (fun x => (pts x).filter fun p =>
        decide ((ops (s x)).norm ((ops (s x)).peval (cs x) p.point) = (ops (s x)).norm p.symbol))
      encIn (encWeightedPoints encα) := by
    refine filterWithInput hpts ?_
    have hpar := hs.comp (fst encIn (encWeightedPoint α encα))
    have hpt := encWeightedPoint_point_polyTime α encα (snd encIn (encWeightedPoint α encα))
    have hsym := encWeightedPoint_symbol_polyTime α encα (snd encIn (encWeightedPoint α encα))
    exact decide_eq'
      (h.norm hpar (h.peval hpar (hcs.comp (fst _ _)) hpt)) (h.norm hpar hsym)
  unfold FieldOps.weightedScore
  exact unary_sum.comp (mapWithInput hfilt (encWeightedPoint_weight_polyTime α encα (snd _ _)))

/-- Polynomial-time certificate for `filterWeightedScore` (binary `T`). -/
private theorem filterWeightedScore (h : IsPolyTime ops encπ encα)
    {cands : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα))
    (hcands : ComputableInPolyTime cands encIn (encCoeffTable encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).filterWeightedScore (T x) (pts x) (cands x))
      encIn (encCoeffTable encα) := by
  unfold FieldOps.filterWeightedScore
  refine filterWithInput hcands ?_
  have hsc := h.weightedScore (hs.comp (fst encIn (encList encα)))
    (snd encIn (encList encα)) (hpts.comp (fst encIn (encList encα)))
  exact binary_le' (hT.comp (fst encIn (encList encα))) (unary_to_binary.comp hsc)

/-- Compositional polynomial-time certificate for parameterized `gsSoftDecodeWith`
(arbitrary `encπ`, unary `k`, binary `T`). -/
theorem gsSoftDecodeWith (h : IsPolyTime ops encπ encα)
    {findRoots : γ → List (List α) → ℕ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα))
    (hfind : ComputableInPolyTime
      (fun x => findRoots x ((ops (s x)).softInterpolant (k x) (T x) (pts x)) (k x))
      encIn (encCoeffTable encα)) :
    ComputableInPolyTime
      (fun x => (ops (s x)).gsSoftDecodeWith (findRoots x) (k x) (T x) (pts x))
      encIn (encCoeffTable encα) := by
  have hcond : ComputableInPolyTime (fun x => decide (FieldOps.softWeightSum (pts x) < T x))
      encIn encBool := binary_lt' (unary_to_binary.comp (softWeightSum hpts)) hT
  have hcands := ite_decide (decide_eq' hk (const 1)) (h.supportConstCandidates hs hpts) hfind
  have hfilt := h.filterWeightedScore hs hT hpts hcands
  exact (ite_decide hcond (const []) hfilt).of_enc_eq fun _ => rfl

/-- Compositional polynomial-time certificate for unary `gsSoftDecode` (unary `q` and `k`, binary
`T`). -/
theorem gsSoftDecode (h : IsPolyTime ops encπ encα)
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hT : ComputableInPolyTime T encIn encNat)
    (hpts : ComputableInPolyTime pts encIn (encWeightedPoints encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).gsSoftDecode (q x) (k x) (T x) (pts x))
      encIn (encCoeffTable encα) :=
  h.gsSoftDecodeWith hs hk hT hpts
    (h.rrRootsNodeEnum hs hq hk (h.softInterpolant hs hk hT hpts) hLaw)

/-- Polynomial-time certificate for `recoveryWeightedPoints`. -/
theorem recoveryWeightedPoints (h : IsPolyTime ops encπ encα)
    {rpts : γ → List (RecoveryPoint α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hrpts : ComputableInPolyTime rpts encIn (encRecoveryPoints encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).recoveryWeightedPoints (rpts x))
      encIn (encWeightedPoints encα) := by
  unfold FieldOps.recoveryWeightedPoints
  refine flatMapWithInput hrpts ?_
  have hsyms := encRecoveryPoint_symbols_polyTime α encα (snd encIn (encRecoveryPoint α encα))
  have hdedup : ComputableInPolyTime
      (fun p : γ × RecoveryPoint α =>
        p.2.symbols.eraseDupsBy fun a b => decide ((ops (s p.1)).norm a = (ops (s p.1)).norm b))
      (encProd encIn (encRecoveryPoint α encα)) (encList encα) := by
    refine eraseDupsByWithInput hsyms ?_
    have hpar := hs.comp
      (fst (encProd (encProd encIn (encRecoveryPoint α encα)) encα) encα).fst'.fst'
    exact decide_eq'
      (h.norm hpar (fst (encProd (encProd encIn (encRecoveryPoint α encα)) encα) encα).snd')
      (h.norm hpar (snd _ _))
  refine mapWithInput hdedup ?_
  have hpt := encRecoveryPoint_point_polyTime α encα
    (fst (encProd encIn (encRecoveryPoint α encα)) encα).snd'
  exact encWeightedPoint_mk_polyTime α encα hpt (snd _ _) (const 1)

/-- Compositional polynomial-time certificate for parameterized `rsListRecoverWith`. -/
theorem rsListRecoverWith (h : IsPolyTime ops encπ encα)
    {rpts : γ → List (RecoveryPoint α)}
    {findRoots : γ → List (List α) → ℕ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hk : ComputableInPolyTime k encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary)
    (hrpts : ComputableInPolyTime rpts encIn (encRecoveryPoints encα))
    (hfind : ComputableInPolyTime
      (fun x => findRoots x ((ops (s x)).softInterpolant (k x) ((rpts x).length - e x)
        ((ops (s x)).recoveryWeightedPoints (rpts x))) (k x))
      encIn (encCoeffTable encα)) :
    ComputableInPolyTime
      (fun x => (ops (s x)).rsListRecoverWith (findRoots x) (k x) (e x) (rpts x))
      encIn (encCoeffTable encα) :=
  h.gsSoftDecodeWith hs hk
    (unary_to_binary.comp (unary_sub' hrpts.length_list' he))
    (h.recoveryWeightedPoints hs hrpts) hfind

/-- Compositional polynomial-time certificate for unary `rsListRecover`. -/
theorem rsListRecover (h : IsPolyTime ops encπ encα)
    {rpts : γ → List (RecoveryPoint α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary)
    (hrpts : ComputableInPolyTime rpts encIn (encRecoveryPoints encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).rsListRecover (q x) (k x) (e x) (rpts x))
      encIn (encCoeffTable encα) :=
  h.gsSoftDecode hs hq hk
    (unary_to_binary.comp (unary_sub' hrpts.length_list' he))
    (h.recoveryWeightedPoints hs hrpts) hLaw

end IsPolyTime

/-! ### Uniform prime-field polynomial-time certificates -/

/-- Prime-field input for weighted soft-decision Reed–Solomon decoding. -/
structure RSSoftInput where
  /-- The prime modulus. -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages. -/
  dimension : ℕ
  /-- Target weighted agreement threshold `T`. -/
  threshold : ℕ
  /-- Weighted `(point, symbol, weight)` observations, with residues modulo the prime. -/
  points : List (WeightedPoint ℕ)

/-- Framed unary prime modulus and dimension, binary threshold, and weighted observations (binary
points/symbols, unary weights). -/
enc_structure encRSSoftInput : RSSoftInput where
  modulus : encUnaryPrime,
  dimension : encUnary,
  threshold : encNat,
  points : (encWeightedPoints encNat)

private example (x : RSSoftInput) : encRSSoftInput x =
    encProd encUnary (encProd encUnary (encProd encNat (encWeightedPoints encNat)))
      (x.modulus.val, x.dimension, x.threshold, x.points) := rfl

private theorem softModulus_polyTime :
    ComputableInPolyTime (fun x : RSSoftInput => x.modulus.val) encRSSoftInput encUnary :=
  (show ComputableInPolyTime RSSoftInput.modulus encRSSoftInput encUnaryPrime from by
    polytime).of_enc_eq fun _ => rfl

private theorem softPrimeLaw (x : RSSoftInput) :
    ∃ (F : Type) (_ : Field F) (toField : ℕ → F),
      (zmodBinOps x.modulus.val).Lawful toField x.modulus.val := by
  let _ : Fact x.modulus.val.Prime := ⟨x.modulus.property⟩
  exact ⟨ZMod x.modulus.val, inferInstance, Nat.cast, zmodBinOps_lawful⟩

/-- **Uniform multi-tape polynomial time for weighted soft-decision Guruswami–Sudan decoding**
over prime fields (unary modulus, dimension, and weights; binary field elements and threshold). -/
theorem gsSoftDecode_polyTime :
    ComputableInPolyTime (fun x : RSSoftInput =>
      (zmodBinOps x.modulus.val).gsSoftDecode x.modulus.val x.dimension x.threshold x.points)
      encRSSoftInput (encCoeffTable encNat) :=
  zmodBinOps_isPolyTime.gsSoftDecode
    (ComputableInPolyTime.unary_to_binary.comp softModulus_polyTime)
    softModulus_polyTime (by polytime) (by polytime) (by polytime) softPrimeLaw

/-- Prime-field input for Reed–Solomon list recovery. -/
structure RSListRecoveryInput where
  /-- The prime modulus. -/
  modulus : {p : ℕ // p.Prime}
  /-- Strict degree bound for messages. -/
  dimension : ℕ
  /-- Maximum number of coordinates disagreeing with the input lists. -/
  radius : ℕ
  /-- Evaluation points paired with candidate symbol lists, represented modulo the prime. -/
  received : List (RecoveryPoint ℕ)

/-- Framed unary prime modulus, dimension, and error budget, followed by binary coordinate
lists. -/
enc_structure encRSListRecoveryInput : RSListRecoveryInput where
  modulus : encUnaryPrime,
  dimension : encUnary,
  radius : encUnary,
  received : (encRecoveryPoints encNat)

private example (x : RSListRecoveryInput) : encRSListRecoveryInput x =
    encProd encUnary (encProd encUnary (encProd encUnary (encRecoveryPoints encNat)))
      (x.modulus.val, x.dimension, x.radius, x.received) := rfl

private theorem recoveryModulus_polyTime :
    ComputableInPolyTime (fun x : RSListRecoveryInput => x.modulus.val)
      encRSListRecoveryInput encUnary :=
  (show ComputableInPolyTime RSListRecoveryInput.modulus encRSListRecoveryInput encUnaryPrime from
    by polytime).of_enc_eq fun _ => rfl

private theorem recoveryPrimeLaw (x : RSListRecoveryInput) :
    ∃ (F : Type) (_ : Field F) (toField : ℕ → F),
      (zmodBinOps x.modulus.val).Lawful toField x.modulus.val := by
  let _ : Fact x.modulus.val.Prime := ⟨x.modulus.property⟩
  exact ⟨ZMod x.modulus.val, inferInstance, Nat.cast, zmodBinOps_lawful⟩

/-- **Uniform multi-tape polynomial time for Reed–Solomon list recovery** over prime fields
(unary modulus, dimension, and error budget; binary field elements). -/
theorem rsListRecover_polyTime :
    ComputableInPolyTime (fun x : RSListRecoveryInput =>
      (zmodBinOps x.modulus.val).rsListRecover x.modulus.val x.dimension x.radius x.received)
      encRSListRecoveryInput (encCoeffTable encNat) :=
  zmodBinOps_isPolyTime.rsListRecover
    (ComputableInPolyTime.unary_to_binary.comp recoveryModulus_polyTime)
    recoveryModulus_polyTime (by polytime) (by polytime) (by polytime) recoveryPrimeLaw

end Cslib.FieldOps
