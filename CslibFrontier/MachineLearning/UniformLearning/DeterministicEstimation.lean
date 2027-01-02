/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketCounter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.BooleanAnalysis.DeterministicEstimation
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic polynomial-time Fourier coefficient and bucket-weight estimation

Combines the uniform deterministic polynomial-time AGHP small-bias generator
(`Cslib.BitString.poweringMasks`) with the small-bias accuracy analysis
(`CslibFrontier.Foundations.BooleanAnalysis.DeterministicEstimation`) to certify the two
deterministic `poly(n, L, 1 / ε)` query algorithms of
[O'Donnell, Propositions 6.40 and 6.41][ODonnell2014]:

* **Proposition 6.40** (`detCoeffOracle`, p. 157): given unary `(n, s, r, cap)` and a mask `U`,
  deterministically queries `f` on `detCoeffQueries n s r = poweringMasks n (s * r)` (at most
  `4 * (n * (s * r) + 1) ^ 2` points) and averages `f(x) * χ_U(x)` in exact rational arithmetic
  (`detCoeffTally`). Zero coin flips are used (`run_detCoeffOracle` yields `pure q`), both stages
  are uniform deterministic `MultiTapeTM` polynomial-time (`detCoeffQueries_polyTime`,
  `detCoeffTally_polyTime`), the combined oracle program runs in uniform polynomial time
  (`isOraclePPTOn_detCoeffOracle`; input length `O(n + L + 1 / ε + cap + 1)` at `s = ⌈L⌉₊`,
  `r = ⌈1 / ε⌉₊`, hence `poly(n, L, 1 / ε)` when replies have `poly(n, L, 1 / ε)` bit length), and
  it achieves additive error at most `ε` whenever `‖f̂‖₁ ≤ L` and replies fit in `cap` bits
  (`detCoeffOracle_accuracy`).
* **Proposition 6.41** (`detBucketOracle`, p. 158): given unary `(n, s, r)` and masks `J, S`,
  deterministically queries a Boolean function `f` on `BucketCounter.splice J x z` over
  `(z, x) ∈ detBucketSample n s r × detBucketSample n s r` (where
  `detBucketSample n s r = poweringMasks n ((2 * s + s * s) * r)` has length at most
  `4 * (n * ((2 * s + s * s) * r) + 1) ^ 2`, giving at most
  `(4 * (n * ((2 * s + s * s) * r) + 1) ^ 2) ^ 2` queries) and aggregates the squared restriction
  estimates in exact rational arithmetic (`detBucketTally`, reusing `coefficientTally` and
  `BucketCounter.splice`). Zero coin flips are used (`run_detBucketOracle` yields `pure q`), both
  stages are uniform deterministic `MultiTapeTM` polynomial-time (`detBucketSample_polyTime`,
  `detBucketTally_polyTime`), the combined oracle program runs in uniform polynomial time
  (`isOraclePPTOn_detBucketOracle`; input length `O(n + L + 1 / ε + 1)` at `s = ⌈L⌉₊`,
  `r = ⌈1 / ε⌉₊`), and it estimates `W^{S | J̄}[f]` to within `ε` whenever `‖f̂‖₁ ≤ L`
  (`detBucketOracle_accuracy`).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.detCoeffQueries`,
  `Cslib.MachineLearning.UniformLearning.detCoeffTally`,
  `Cslib.MachineLearning.UniformLearning.detCoeffOracle`: deterministic Fourier coefficient query
  generator, rational aggregator, and zero-coin oracle program.
* `Cslib.MachineLearning.UniformLearning.detBucketSample`,
  `Cslib.MachineLearning.UniformLearning.detBucketTally`,
  `Cslib.MachineLearning.UniformLearning.detBucketOracle`: deterministic bucket-weight sample-space
  generator, rational aggregator, and zero-coin oracle program.

## Main results

* `Cslib.MachineLearning.UniformLearning.detCoeffQueries_polyTime`,
  `Cslib.MachineLearning.UniformLearning.detCoeffQueries_length_le`,
  `Cslib.MachineLearning.UniformLearning.detCoeffTally_polyTime`,
  `Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detCoeffOracle`,
  `Cslib.MachineLearning.UniformLearning.run_detCoeffOracle`,
  `Cslib.MachineLearning.UniformLearning.detCoeffOracle_accuracy`: Proposition 6.40.
* `Cslib.MachineLearning.UniformLearning.detBucketSample_polyTime`,
  `Cslib.MachineLearning.UniformLearning.detBucketSample_length_le`,
  `Cslib.MachineLearning.UniformLearning.detBucketTally_polyTime`,
  `Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detBucketOracle`,
  `Cslib.MachineLearning.UniformLearning.run_detBucketOracle`,
  `Cslib.MachineLearning.UniformLearning.detBucketOracle_accuracy`: Proposition 6.41.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, pp. 157–158][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators

private def poweringSample (n k : ℕ) (i : Fin (poweringMasks n k).length) : BitString n :=
  ofList n ((poweringMasks n k).getD i [])

private theorem listDot_indicatorList_of_length {n : ℕ} {x : List Bool} (hx : x.length = n)
    (U : Finset (Fin n)) : listDot x (indicatorList U) = parityOn U (ofList n x) := by
  conv_lhs => rw [← ofFn_ofList hx]
  simp only [indicatorList, listDot_ofFn, dotProduct_eq_parityOn]
  congr 1
  ext i
  simp

/-! ### Proposition 6.40: Deterministic `poly(n, L, 1 / ε)` Fourier coefficient estimation -/

/-- Deterministic query points for estimating a Fourier coefficient on `n` bits with unary
spectral-norm bound `s` and inverse-accuracy parameter `r`. -/
@[expose] def detCoeffQueries (n s r : ℕ) : List (List Bool) :=
  poweringMasks n (s * r)

/-- Generating `detCoeffQueries n s r` runs in uniform deterministic polynomial time on unary
`(n, s, r)`. -/
theorem detCoeffQueries_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => detCoeffQueries p.1 p.2.1 p.2.2)
      encSearchParams (encList encBits) := by
  unfold detCoeffQueries encSearchParams
  simpa only [Function.comp_def] using poweringMasks_polyTime.comp
    (g := fun p : ℕ × ℕ × ℕ => (p.1, p.2.1 * p.2.2)) (by polytime)

/-- The deterministic coefficient estimator queries at most `4 * (n * (s * r) + 1) ^ 2` points. -/
theorem detCoeffQueries_length_le (n s r : ℕ) :
    (detCoeffQueries n s r).length ≤ 4 * (n * (s * r) + 1) ^ 2 :=
  (poweringMasks_size n (s * r)).2.1

/-- Deterministic rational aggregator for Proposition 6.40: averages `y * χ_U(x)` over a list of
queried point-value pairs `(x, y)`. -/
@[expose] def detCoeffTally (U : List Bool) (samples : List (List Bool × ℚ)) : ℚ :=
  ((samples.map fun p => if listDot p.1 U then -p.2 else p.2).sum) / (samples.length : ℚ)

/-- Computing `detCoeffTally` runs in uniform deterministic polynomial time under binary rational
encoding `encRat`. -/
theorem detCoeffTally_polyTime :
    ComputableInPolyTime (fun p : List Bool × List (List Bool × ℚ) => detCoeffTally p.1 p.2)
      (encProd encBits (encList (encProd encBits encRat))) encRat := by
  open ComputableInPolyTime in
  let encIn := encProd encBits (encList (encProd encBits encRat))
  have hterm : ComputableInPolyTime
      (fun p : (List Bool × List (List Bool × ℚ)) × (List Bool × ℚ) =>
        if listDot p.2.1 p.1.1 then -p.2.2 else p.2.2)
      (encProd encIn (encProd encBits encRat)) encRat :=
    ComputableInPolyTime.ite (encC := encBool)
      (bitsListDot ((fst _ _).comp (snd _ _)) ((fst _ _).comp (fst _ _)))
      (rat_neg' ((snd _ _).comp (snd _ _)))
      ((snd _ _).comp (snd _ _))
  unfold detCoeffTally
  exact rat_div' (rat_sum.comp (mapWithInput (snd _ _) hterm))
    (rat_natCast.comp (unary_to_binary.comp (by polytime)))

/-- Zero-coin deterministic oracle algorithm for Proposition 6.40: queries `f` on
`detCoeffQueries n s r`, reads at most `cap` bits per rational reply, and computes
`detCoeffTally U`. -/
@[expose] def detCoeffOracle (n s r cap : ℕ) (U : List Bool) : FunctionOracleComp Unit ℚ :=
  detCoeffTally U <$> (detCoeffQueries n s r).mapM fun x =>
    (fun w => (x, Decoder.rat.decode w)) <$> (List.take cap <$> ProbOracleComp.query ((), x))

/-- Right-nested encoding of four framed unary parameters `(n, s, r, cap)` followed by an unframed
bit-mask `U`. -/
abbrev encCoeffOracleInput :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encBits)))

/-- `detCoeffOracle` runs in uniform polynomial time in unary `(n, s, r, cap)` and the mask `U`
(input length `O(n + L + 1 / ε + cap + 1)` at `s = ⌈L⌉₊`, `r = ⌈1 / ε⌉₊`). -/
theorem isOraclePPTOn_detCoeffOracle :
    IsOraclePPTOn encCoeffOracleInput encRat
      (fun p => detCoeffOracle p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hq : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ × ℕ × List Bool => detCoeffQueries p.1 p.2.1 p.2.2.1)
      encCoeffOracleInput (encList encBits) := by
    unfold encCoeffOracleInput
    simpa only [Function.comp_def] using detCoeffQueries_polyTime.comp
      (g := fun p : ℕ × ℕ × ℕ × ℕ × List Bool => (p.1, p.2.1, p.2.2.1))
      (by unfold encSearchParams; polytime)
  have hstep : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encRat)
      (fun p : ℕ × List Bool =>
        (fun w => (p.2, Decoder.rat.decode w)) <$>
          (List.take p.1 <$> ProbOracleComp.query ((), p.2))) := by
    have hqt : IsOraclePPTOn (encProd encUnary encBits) encBits
        (fun p : ℕ × List Bool => List.take p.1 <$> ProbOracleComp.query ((), p.2)) :=
      IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
    have hdec := Decoder.rat.computableInPolyTime
    exact hqt.map_with (by polytime)
  have hmap : IsOraclePPTOn encCoeffOracleInput (encList (encProd encBits encRat))
      (fun p => (detCoeffQueries p.1 p.2.1 p.2.2.1).mapM fun x =>
        (fun w => (x, Decoder.rat.decode w)) <$>
          (List.take p.2.2.2.1 <$> ProbOracleComp.query ((), x))) := by
    apply IsOraclePPTOn.mapMWith (item := encBits) hq
    exact hstep.preprocess
      (prepare := fun p : (ℕ × ℕ × ℕ × ℕ × List Bool) × List Bool => (p.1.2.2.2.1, p.2))
      (by unfold encCoeffOracleInput; polytime)
  unfold detCoeffOracle
  exact hmap.map_with (detCoeffTally_polyTime.comp
    ((by unfold encCoeffOracleInput; polytime :
      ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × ℕ × List Bool) × List (List Bool × ℚ) =>
        p.1.2.2.2.2) (encProd encCoeffOracleInput (encList (encProd encBits encRat))) encBits).prod
      (ComputableInPolyTime.snd _ _)))

/-- Running `detCoeffOracle` on `rationalOracle f` with reply bound `cap` is completely
deterministic (`pure`). -/
theorem run_detCoeffOracle {n cap : ℕ} (s r : ℕ) (f : BitString n → ℚ) (U : List Bool)
    (hcap : ∀ x, (encRat (f x)).length ≤ cap) :
    (detCoeffOracle n s r cap U).run (rationalOracle f) =
      pure (detCoeffTally U ((detCoeffQueries n s r).map fun x => (x, f (ofList n x)))) := by
  have hdec (x : List Bool) :
      Decoder.rat.decode ((encRat (f (ofList n x))).take cap) = f (ofList n x) := by
    rw [List.take_of_length_le (hcap _), Decoder.rat.decode_enc]
  simp only [detCoeffOracle, ProbOracleComp.run_map, ProbOracleComp.run_mapM,
    ProbOracleComp.run_query, rationalOracle, map_pure, List.mapM_pure, hdec]

private theorem cast_detCoeffTally_powering {n : ℕ} (s r : ℕ) (f : BitString n → ℚ)
    (U : Finset (Fin n)) :
    ((detCoeffTally (indicatorList U)
        ((detCoeffQueries n s r).map fun x => (x, f (ofList n x))) : ℚ) : ℝ) =
      sampleSpaceCoeff (poweringSample n (s * r)) (fun x => (f x : ℝ)) U := by
  rw [detCoeffTally, detCoeffQueries, sampleSpaceCoeff_def, Finset.expect_eq_sum_div_card,
    Finset.card_univ, Fintype.card_fin]
  simp only [List.length_map, List.map_map, Rat.cast_div, Rat.cast_natCast, Function.comp_def]
  congr 1
  rw [Rat.cast_list_sum, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxlen : (poweringMasks n (s * r))[i.val].length = n :=
    (poweringMasks_size n (s * r)).2.2 _ (List.getElem_mem i.isLt)
  have hdot : listDot (poweringMasks n (s * r))[i.val] (indicatorList U) =
      parityOn U (poweringSample n (s * r) i) := by
    simpa only [poweringSample, List.getD_eq_getElem _ [] i.isLt] using
      listDot_indicatorList_of_length hxlen U
  simp only [Function.comp_def, hdot, chi_eq_signVal_parityOn, poweringSample,
    List.getD_eq_getElem _ [] i.isLt]
  cases parityOn U (ofList n (poweringMasks n (s * r))[i.val]) <;> simp

/-- **Deterministic Fourier coefficient estimation** [O'Donnell, Proposition 6.40,
p. 157][ODonnell2014]: for any `f : BitString n → ℚ` with `‖f̂‖₁ ≤ L` and replies of bit length at
most `cap`, and any `0 < ε`, running `detCoeffOracle n ⌈L⌉₊ ⌈1 / ε⌉₊ cap (indicatorList U)` on
`rationalOracle f` deterministically returns `pure q` within additive error `ε` of `f̂(U)`. -/
theorem detCoeffOracle_accuracy {n cap : ℕ} (f : BitString n → ℚ) (U : Finset (Fin n))
    {L ε : ℝ} (hε : 0 < ε) (hL : ∑ S, |fourierCoeff (fun x => (f x : ℝ)) S| ≤ L)
    (hcap : ∀ x, (encRat (f x)).length ≤ cap) :
    ∃ q : ℚ,
      (detCoeffOracle n ⌈L⌉₊ ⌈1 / ε⌉₊ cap (indicatorList U)).run (rationalOracle f) = pure q ∧
      |(q : ℝ) - fourierCoeff (fun x => (f x : ℝ)) U| ≤ ε := by
  refine ⟨_, run_detCoeffOracle ⌈L⌉₊ ⌈1 / ε⌉₊ f (indicatorList U) hcap, ?_⟩
  rw [cast_detCoeffTally_powering]
  have hL0 : 0 ≤ L := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL
  rcases hL0.eq_or_lt with rfl | hL_pos
  · have hf0 : ∀ x, (f x : ℝ) = 0 := fun x =>
      abs_nonpos_iff.mp ((abs_le_sum_abs_fourierCoeff (fun y => (f y : ℝ)) x).trans hL)
    simp [sampleSpaceCoeff_def, fourierCoeff, hf0, hε.le]
  · have hs1 : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.mpr hL_pos
    have hr1 : 1 ≤ ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hk : 1 ≤ ⌈L⌉₊ * ⌈1 / ε⌉₊ := Nat.mul_pos hs1 hr1
    have hbias : IsSmallBias (1 / ((⌈L⌉₊ * ⌈1 / ε⌉₊ : ℕ) : ℝ))
        ((PMF.uniformOfFintype (Fin (poweringMasks n (⌈L⌉₊ * ⌈1 / ε⌉₊)).length)).map
          (poweringSample n (⌈L⌉₊ * ⌈1 / ε⌉₊))) :=
      isSmallBias_poweringMasks n hk
    have : Nonempty (Fin (poweringMasks n (⌈L⌉₊ * ⌈1 / ε⌉₊)).length) :=
      Fin.pos_iff_nonempty.mp (NeZero.pos _)
    have hbound := abs_sampleSpaceCoeff_sub_fourierCoeff_le (by positivity) hbias
      (fun x => (f x : ℝ)) U
    refine hbound.trans ?_
    have hceil_L : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
    have hceil_r : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have hr_pos : (0 : ℝ) < ⌈1 / ε⌉₊ := by exact_mod_cast hr1
    have hs_pos' : (0 : ℝ) < ⌈L⌉₊ := by exact_mod_cast hs1
    calc (∑ S, |fourierCoeff (fun x => (f x : ℝ)) S|) *
            (1 / ((⌈L⌉₊ * ⌈1 / ε⌉₊ : ℕ) : ℝ))
        ≤ (⌈L⌉₊ : ℝ) * (1 / ((⌈L⌉₊ : ℝ) * (⌈1 / ε⌉₊ : ℝ))) := by
          push_cast; exact mul_le_mul_of_nonneg_right (hL.trans hceil_L) (by positivity)
      _ = 1 / (⌈1 / ε⌉₊ : ℝ) := by field_simp
      _ ≤ ε := by
          rw [div_le_iff₀ hr_pos]
          rw [div_le_iff₀ hε] at hceil_r
          linarith

/-! ### Proposition 6.41: Deterministic `poly(n, L, 1 / ε)` bucket-weight estimation -/

/-- The underlying `((2 * s + s ^ 2) * r)⁻¹`-biased sample space traversed by `detBucketOracle`
in both its outer and inner loops (`(detBucketSample n s r).length ^ 2` queries in total). -/
@[expose] def detBucketSample (n s r : ℕ) : List (List Bool) :=
  poweringMasks n ((2 * s + s * s) * r)

/-- Generating `detBucketSample n s r` runs in uniform deterministic polynomial time on unary
`(n, s, r)`. -/
theorem detBucketSample_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => detBucketSample p.1 p.2.1 p.2.2)
      encSearchParams (encList encBits) := by
  unfold detBucketSample encSearchParams
  simpa only [Function.comp_def] using poweringMasks_polyTime.comp
    (g := fun p : ℕ × ℕ × ℕ => (p.1, (2 * p.2.1 + p.2.1 * p.2.1) * p.2.2)) (by polytime)

/-- Each factor of the `detBucketOracle` query grid has at most
`4 * (n * ((2 * s + s * s) * r) + 1) ^ 2` points (so the total query count is at most its
square). -/
theorem detBucketSample_length_le (n s r : ℕ) :
    (detBucketSample n s r).length ≤ 4 * (n * ((2 * s + s * s) * r) + 1) ^ 2 :=
  (poweringMasks_size n ((2 * s + s * s) * r)).2.1

/-- Deterministic rational aggregator for Proposition 6.41: given parity mask `S` and a square table
`rows` of labeled restriction samples (`row.length = rows.length = m` for each `row ∈ rows`),
averages the squared empirical restriction estimates `((m - 2 * neg) / m) ^ 2` using exact integer
arithmetic and a single rational normalization by `m ^ 3`. -/
@[expose] def detBucketTally (S : List Bool) (rows : List (List (List Bool × Bool))) : ℚ :=
  let m : ℤ := rows.length
  let num : ℤ := (rows.map fun row =>
    let d : ℤ := m - 2 * (coefficientTally (S, row) : ℤ)
    d * d).sum
  Rat.divInt num (m * (m * m))

/-- Computing `detBucketTally` runs in uniform deterministic polynomial time under `encRat`. -/
theorem detBucketTally_polyTime :
    ComputableInPolyTime
      (fun p : List Bool × List (List (List Bool × Bool)) => detBucketTally p.1 p.2)
      (encProd encBits (encList (encList (encProd encBits encBool)))) encRat := by
  open ComputableInPolyTime in
  let encRow := encList (encProd encBits encBool)
  let encIn := encProd encBits (encList encRow)
  have hm : ComputableInPolyTime (fun p : List Bool × List (List (List Bool × Bool)) =>
      (p.2.length : ℤ)) encIn encIntBin :=
    intBin_natCast_unary.comp (by polytime)
  have hdiff : ComputableInPolyTime
      (fun p : (List Bool × List (List (List Bool × Bool))) × List (List Bool × Bool) =>
        (p.1.2.length : ℤ) - 2 * (coefficientTally (p.1.1, p.2) : ℤ))
      (encProd encIn encRow) encIntBin :=
    intBin_sub' (hm.comp (fst _ _))
      (intBin_mul' (const 2) (intBin_natCast_unary.comp (by unfold coefficientTally; polytime)))
  unfold detBucketTally
  exact rat_divInt' (intBin_sum.comp (mapWithInput (snd _ _) (intBin_mul' hdiff hdiff)))
    (intBin_mul' hm (intBin_mul' hm hm))

/-- Zero-coin deterministic oracle algorithm for Proposition 6.41: queries a Boolean oracle on
`BucketCounter.splice J x z` over `(z, x) ∈ detBucketSample n s r × detBucketSample n s r` and
computes `detBucketTally S`. -/
@[expose] def detBucketOracle (n s r : ℕ) (J S : List Bool) : FunctionOracleComp Unit ℚ :=
  let xs := detBucketSample n s r
  detBucketTally S <$> xs.mapM fun z =>
    xs.mapM fun x =>
      (fun w => (x, w.headD false)) <$>
        (List.take 1 <$> ProbOracleComp.query ((), BucketCounter.splice J x z))

/-- Framed `encSearchParams` `(n, s, r)` followed by framed fixed-coordinate mask `J` and unframed
parity mask `S`. -/
abbrev encBucketOracleInput := encProd encSearchParams (encProd encBits encBits)

/-- `detBucketOracle` runs in uniform polynomial time in unary `(n, s, r)` and the masks `(J, S)`
(input length `O(n + L + 1 / ε + 1)` at `s = ⌈L⌉₊`, `r = ⌈1 / ε⌉₊`). -/
theorem isOraclePPTOn_detBucketOracle :
    IsOraclePPTOn encBucketOracleInput encRat
      (fun p => detBucketOracle p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  let encRow := encList (encProd encBits encBool)
  have hxs : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List Bool × List Bool) => detBucketSample p.1.1 p.1.2.1 p.1.2.2)
      encBucketOracleInput (encList encBits) :=
    detBucketSample_polyTime.comp (ComputableInPolyTime.fst _ _)
  have hquery : IsOraclePPTOn (encProd encBits (encProd encBits encBits)) (encProd encBits encBool)
      (fun p : List Bool × List Bool × List Bool =>
        (fun w => (p.2.1, w.headD false)) <$>
          (List.take 1 <$> ProbOracleComp.query ((), BucketCounter.splice p.1 p.2.1 p.2.2))) := by
    have hqt : IsOraclePPTOn (encProd encBits (encProd encBits encBits)) encBits
        (fun p : List Bool × List Bool × List Bool =>
          List.take 1 <$> ProbOracleComp.query ((), BucketCounter.splice p.1 p.2.1 p.2.2)) :=
      IsOraclePPTOn.query_take () (by unfold BucketCounter.splice; polytime) (by polytime)
    exact hqt.map_with (by polytime)
  have hinner : IsOraclePPTOn (encProd encBucketOracleInput encBits) encRow
      (fun p => (detBucketSample p.1.1.1 p.1.1.2.1 p.1.1.2.2).mapM fun x =>
        (fun w => (x, w.headD false)) <$>
          (List.take 1 <$> ProbOracleComp.query ((), BucketCounter.splice p.1.2.1 x p.2))) := by
    apply IsOraclePPTOn.mapMWith (item := encBits) (hxs.comp (ComputableInPolyTime.fst _ _))
    exact hquery.preprocess
      (prepare := fun p : (((ℕ × ℕ × ℕ) × (List Bool × List Bool)) × List Bool) × List Bool =>
        (p.1.1.2.1, p.2, p.1.2))
      (by unfold encBucketOracleInput encSearchParams; polytime)
  have hrows : IsOraclePPTOn encBucketOracleInput (encList encRow)
      (fun p => (detBucketSample p.1.1 p.1.2.1 p.1.2.2).mapM fun z =>
        (detBucketSample p.1.1 p.1.2.1 p.1.2.2).mapM fun x =>
          (fun w => (x, w.headD false)) <$>
            (List.take 1 <$> ProbOracleComp.query ((), BucketCounter.splice p.2.1 x z))) :=
    IsOraclePPTOn.mapMWith (item := encBits) hxs hinner
  unfold detBucketOracle
  exact hrows.map_with (detBucketTally_polyTime.comp
    ((by unfold encBucketOracleInput encSearchParams; polytime :
      ComputableInPolyTime
        (fun p : ((ℕ × ℕ × ℕ) × (List Bool × List Bool)) × List (List (List Bool × Bool)) =>
          p.1.2.2)
        (encProd encBucketOracleInput (encList encRow)) encBits).prod
      (ComputableInPolyTime.snd _ _)))

/-- Running `detBucketOracle` on `membershipOracle f` is completely deterministic (`pure`). -/
theorem run_detBucketOracle {n : ℕ} (s r : ℕ) (f : BooleanFunction n) (J S : List Bool) :
    (detBucketOracle n s r J S).run (membershipOracle f) =
      pure (detBucketTally S ((detBucketSample n s r).map fun z =>
        (detBucketSample n s r).map fun x => (x, f (ofList n (BucketCounter.splice J x z))))) := by
  simp only [detBucketOracle, ProbOracleComp.run_map, ProbOracleComp.run_mapM,
    ProbOracleComp.run_query, membershipOracle, map_pure, List.mapM_pure]
  rfl

private theorem cast_detBucketTally_eq {n : ℕ} (xs : List (List Bool))
    (hxs : ∀ x ∈ xs, x.length = n) (hpos : 0 < xs.length) (f : BooleanFunction n)
    (J S : Finset (Fin n)) :
    ((detBucketTally (indicatorList S) (xs.map fun z =>
        xs.map fun x =>
          (x, f (ofList n (BucketCounter.splice (indicatorList J) x z)))) : ℚ) : ℝ) =
      sampleSpaceBucketWeight
        (fun i : Fin xs.length => ofList n (xs.getD i []))
        (fun i : Fin xs.length => ofList n (xs.getD i []))
        (fun x => signVal (f x)) J S := by
  have hm_ne : (xs.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [detBucketTally, Rat.divInt_eq_div, Rat.cast_div]
  simp only [List.length_map, List.map_map, Function.comp_def]
  rw [Rat.cast_intCast, Rat.cast_intCast, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
    sampleSpaceBucketWeight_def, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Fintype.card_fin, Int.cast_list_sum, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn,
    show (xs.length : ℝ) * ((xs.length : ℝ) * (xs.length : ℝ)) =
      (xs.length : ℝ) ^ 2 * (xs.length : ℝ) by ring, ← div_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hzlen : xs[j.val].length = n := hxs _ (List.getElem_mem j.isLt)
  let g : Fin xs.length → BitString n := fun i => ofList n (xs.getD i [])
  have hinner :
      ((xs.length : ℝ) - 2 * (coefficientTally (indicatorList S, xs.map fun x =>
        (x, f (ofList n (BucketCounter.splice (indicatorList J) x xs[j.val])))) : ℝ)) /
      (xs.length : ℝ) =
      sampleSpaceCoeff g (fun x => signVal (f (J.piecewise x (g j)))) S := by
    let e : PACLearning.LabeledSample (BitString n) Bool xs.length := fun i =>
      (g i, f (J.piecewise (g i) (g j)))
    have hbatch : (indicatorList S,
        xs.map fun x => (x, f (ofList n (BucketCounter.splice (indicatorList J) x xs[j.val])))) =
        coefficientBatch S e := by
      simp only [coefficientBatch, Prod.mk.injEq, true_and]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < xs.length := by simpa using hi
      have hxlen : xs[i].length = n := hxs _ (List.getElem_mem hi')
      have hsp : ofList n (BucketCounter.splice (indicatorList J) xs[i] xs[j.val]) =
          J.piecewise (ofList n xs[i]) (ofList n xs[j.val]) := by
        conv_lhs => rw [← ofFn_ofList hxlen, ← ofFn_ofList hzlen]
        rw [BucketCounter.splice_indicatorList, ofList_ofFn]
      simp only [List.getElem_map, List.getElem_ofFn, e, g,
        List.getD_eq_getElem _ [] hi', List.getD_eq_getElem _ [] j.isLt,
        ofFn_ofList hxlen, hsp]
    rw [hbatch, ← tallyMean, tallyMean_coefficientTally, empiricalCoeff, sampleSpaceCoeff_def,
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  simp only [Function.comp_def, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
  rw [← hinner]
  field_simp

/-- **Deterministic bucket-weight estimation** [O'Donnell, Proposition 6.41, p. 158][ODonnell2014]:
for any Boolean function `f : BooleanFunction n` with `‖f̂‖₁ ≤ L` and any `0 < ε`, running
`detBucketOracle n ⌈L⌉₊ ⌈1 / ε⌉₊ (indicatorList J) (indicatorList S)` on `membershipOracle f`
deterministically returns `pure q` within additive error `ε` of `W^{S | J̄}[f]`. -/
theorem detBucketOracle_accuracy {n : ℕ} (f : BooleanFunction n) (J S : Finset (Fin n))
    {L ε : ℝ} (hε : 0 < ε) (hL : ∑ U, |fourierCoeff (fun x => signVal (f x)) U| ≤ L) :
    ∃ q : ℚ,
      (detBucketOracle n ⌈L⌉₊ ⌈1 / ε⌉₊ (indicatorList J) (indicatorList S)).run
        (membershipOracle f) = pure q ∧
      |(q : ℝ) - bucketWeight (fun x => signVal (f x)) J S| ≤ ε := by
  refine ⟨_, run_detBucketOracle ⌈L⌉₊ ⌈1 / ε⌉₊ f (indicatorList J) (indicatorList S), ?_⟩
  set sn := ⌈L⌉₊
  set rn := ⌈1 / ε⌉₊
  set k := (2 * sn + sn * sn) * rn
  rw [detBucketSample, cast_detBucketTally_eq (poweringMasks n k) (poweringMasks_size n k).2.2
    (NeZero.pos _) f J S]
  have hL_pos : 0 < L := zero_lt_one.trans_le ((one_le_sum_abs_fourierCoeff_signVal f).trans hL)
  have hs1 : 1 ≤ sn := Nat.ceil_pos.mpr hL_pos
  have hr1 : 1 ≤ rn := Nat.ceil_pos.mpr (by positivity)
  have hk : 1 ≤ k := Nat.mul_pos (by omega) hr1
  have hbias : IsSmallBias (1 / (k : ℝ))
      ((PMF.uniformOfFintype (Fin (poweringMasks n k).length)).map (poweringSample n k)) :=
    isSmallBias_poweringMasks n hk
  have : Nonempty (Fin (poweringMasks n k).length) := Fin.pos_iff_nonempty.mp (NeZero.pos _)
  have hf1 : ∀ x, |signVal (f x)| ≤ 1 := fun x => by cases f x <;> norm_num
  have hbound := abs_sampleSpaceBucketWeight_sub_bucketWeight_le
    (by positivity) (by positivity) hbias hbias hf1 J S
  refine hbound.trans ?_
  have hceil_L : L ≤ (sn : ℝ) := Nat.le_ceil L
  have hceil_r : 1 / ε ≤ (rn : ℝ) := Nat.le_ceil (1 / ε)
  have hr_pos : (0 : ℝ) < rn := by exact_mod_cast hr1
  have hpoly_pos : (0 : ℝ) < 2 * (sn : ℝ) + (sn : ℝ) * (sn : ℝ) := by positivity
  have hL0 : 0 ≤ ∑ U, |fourierCoeff (fun x => signVal (f x)) U| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_le : ∑ U, |fourierCoeff (fun x => signVal (f x)) U| ≤ sn := hL.trans hceil_L
  calc 2 * (∑ U, |fourierCoeff (fun x => signVal (f x)) U|) * (1 / (k : ℝ)) +
          (∑ U, |fourierCoeff (fun x => signVal (f x)) U|) ^ 2 * (1 / (k : ℝ))
      ≤ 2 * (sn : ℝ) * (1 / (k : ℝ)) + (sn : ℝ) ^ 2 * (1 / (k : ℝ)) := by gcongr
    _ = (2 * (sn : ℝ) + (sn : ℝ) * (sn : ℝ)) /
          ((2 * (sn : ℝ) + (sn : ℝ) * (sn : ℝ)) * (rn : ℝ)) := by
        simp only [k]; push_cast; ring
    _ = 1 / (rn : ℝ) := by field_simp
    _ ≤ ε := by
        rw [div_le_iff₀ hr_pos]
        rw [div_le_iff₀ hε] at hceil_r
        linarith

end Cslib.MachineLearning.UniformLearning
