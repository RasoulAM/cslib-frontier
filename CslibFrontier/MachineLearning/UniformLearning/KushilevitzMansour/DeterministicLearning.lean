/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.CircuitLearning
import CslibFrontier.Computability.Communication.FourierFolding
import CslibFrontier.Computability.DecisionTree.SpectralNorm
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.BooleanAnalysis.DeterministicEstimation
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Kushilevitz–Mansour learning via small-bias sample spaces

Derandomizes the polynomial-time Kushilevitz–Mansour circuit learner
(`CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.CircuitLearning`) by replacing
random sample triples with the deterministic Cartesian cube `A × A × A` of the uniform
polynomial-time AGHP small-bias sample space `A = poweringMasks n k`
[O'Donnell, §6.4, Theorems 6.42 and 6.43, pp. 158–159][ODonnell2014].

On the cube `A × A × A`, the Goldreich–Levin triple bucket estimator `bucketMean` equals the
small-bias bucket-weight estimator `sampleSpaceBucketWeight` (`bucketMean_detTriple`) and the
first-coordinate empirical Fourier coefficient `empiricalCoeff` equals the small-bias coefficient
estimator `sampleSpaceCoeff` (`empiricalCoeff_detTriple`). Feeding the resulting deterministic
triple list (`detKMTriples`) directly into `querySpectrumFrom` and `compileVotes` produces a
zero-coin deterministic polynomial-time oracle algorithm (`detKMCode`, `isOraclePPTOn_detKMCode`)
that succeeds with certainty (probability `1`):

* **Theorem 6.42** (`detKMCode_learns_spectralNorm`, p. 158): deterministically learns any
  `f : BooleanFunction n` with `‖f̂‖₁ ≤ L` from membership queries to uniform error at most `ε` in
  `poly(n, L, 1 / ε)` time (and in particular decision trees of size at most `s`,
  `detKMCode_learns_decisionTree`).
* **Theorem 6.43** (`detKMCode_learns_sparse`, p. 159): deterministically learns any
  `f : BooleanFunction n` with Fourier sparsity at most `s` exactly (`0` error) from membership
  queries in `poly(n, s)` time (hence `poly(n, 2 ^ k)` time for sparsity `2 ^ O(k)`), and in
  particular depth-`k` decision trees (`detKMCode_learns_depth`) and `k`-juntas
  (`detKMCode_learns_junta`).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.detKMTriples`: deterministic small-bias triple list
  `A × A × A` for unary `(n, s, r)`.
* `Cslib.MachineLearning.UniformLearning.detKMCode`: zero-coin deterministic polynomial-time
  Kushilevitz–Mansour membership-query learner outputting a `Dense.System` circuit code.

## Main results

* `Cslib.MachineLearning.UniformLearning.detKMTriples_polyTime`,
  `Cslib.MachineLearning.UniformLearning.isOraclePPTOn_detKMCode`: uniform deterministic
  `MultiTapeTM` polynomial time for triple generation and uniform polynomial oracle runtime
  (`IsOraclePPTOn`) for the zero-coin deterministic oracle program `detKMCode` on unary `(n, s, r)`.
* `Cslib.MachineLearning.UniformLearning.detKMCode_learns_spectralNorm`,
  `Cslib.MachineLearning.UniformLearning.detKMCode_learns_decisionTree`: deterministic learning of
  bounded spectral 1-norm functions and small decision trees
  [O'Donnell, Theorem 6.42][ODonnell2014].
* `Cslib.MachineLearning.UniformLearning.detKMCode_learns_sparse`,
  `Cslib.MachineLearning.UniformLearning.detKMCode_learns_depth`,
  `Cslib.MachineLearning.UniformLearning.detKMCode_learns_junta`: deterministic exact learning of
  Fourier-sparse functions, low-depth decision trees, and juntas
  [O'Donnell, Theorem 6.43][ODonnell2014].

## References

* [R. O'Donnell, *Analysis of Boolean Functions*, §6.4, pp. 158–159][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM Circuits
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense BigOperators

/-- Deterministic triple list `A × A × A` built from the AGHP small-bias sample space
`A = poweringMasks n ((2 * s + s * s) * (kmPrecision s r + 1))` for unary parameters `(n, s, r)`. -/
@[expose] def detKMTriples (n s r : ℕ) : List KMTriplet :=
  let d := kmPrecision s r
  let xs := poweringMasks n ((2 * s + s * s) * (d + 1))
  xs.flatMap fun z => xs.flatMap fun x => xs.map fun y => (x, y, z)

/-- Generating the deterministic small-bias triple list `detKMTriples n s r` runs in uniform
deterministic polynomial time on unary `(n, s, r)`. -/
theorem detKMTriples_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => detKMTriples p.1 p.2.1 p.2.2)
      encSearchParams (encList encKMTriplet) := by
  open ComputableInPolyTime in
  have hxs : ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ =>
        poweringMasks p.1 ((2 * p.2.1 + p.2.1 * p.2.1) * (kmPrecision p.2.1 p.2.2 + 1)))
      encSearchParams (encList encBits) := by
    refine poweringMasks_polyTime.comp
      (g := fun p : ℕ × ℕ × ℕ =>
        (p.1, (2 * p.2.1 + p.2.1 * p.2.1) * (kmPrecision p.2.1 p.2.2 + 1))) ?_
    unfold kmPrecision encSearchParams
    simp only [sq]
    polytime
  have hcube : ComputableInPolyTime
      (fun xs : List (List Bool) =>
        xs.flatMap fun z => xs.flatMap fun x => xs.map fun y => (x, y, z))
      (encList encBits) (encList encKMTriplet) := by
    let e0 := encList encBits
    let e1 := encProd e0 encBits
    let e2 := encProd e1 encBits
    have hinner : ComputableInPolyTime
        (fun p : (List (List Bool) × List Bool) × List Bool =>
          p.1.1.map fun y => (p.2, y, p.1.2))
        e2 (encList encKMTriplet) := by
      refine mapWithInput ((fst e0 encBits).comp (fst e1 encBits)) ?_
      dsimp only [e2, e1, e0, encKMTriplet]
      polytime
    have hmid : ComputableInPolyTime
        (fun p : List (List Bool) × List Bool =>
          p.1.flatMap fun x => p.1.map fun y => (x, y, p.2))
        e1 (encList encKMTriplet) :=
      flatMapWithInput (fst e0 encBits) hinner
    have hid : ComputableInPolyTime (fun xs : List (List Bool) => xs) e0 e0 := by
      dsimp only [e0]
      polytime
    exact flatMapWithInput hid hmid
  exact hcube.comp hxs

/-- **Deterministic Kushilevitz–Mansour circuit learner**
[O'Donnell, Theorems 6.42 and 6.43, pp. 158–159][ODonnell2014]: zero-coin deterministic oracle
algorithm that runs `querySpectrumFrom` on `detKMTriples n s r` and compiles the resulting masks
and labeled points into a strict-majority parity circuit (`Dense.System`). -/
@[expose] def detKMCode (n s r : ℕ) : FunctionOracleComp Unit Dense.System :=
  compileVotes <$> querySpectrumFrom n (kmPrecision s r) (detKMTriples n s r)

/-- The zero-coin deterministic Kushilevitz–Mansour oracle program runs in uniform polynomial
oracle time (`IsOraclePPTOn`) on unary `(n, s, r)` (i.e., `poly(n, L, 1 / ε)` at
`(n, ⌈L⌉₊, ⌈1 / ε⌉₊)` and `poly(n, s)` at `(n, s, 0)`). -/
theorem isOraclePPTOn_detKMCode :
    IsOraclePPTOn encSearchParams Dense.encSystem
      (fun p => detKMCode p.1 p.2.1 p.2.2) := by
  have hd : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => kmPrecision p.2.1 p.2.2)
      encSearchParams encUnary := by
    unfold kmPrecision encSearchParams
    simp only [sq]
    polytime
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encSearchParams encUnary := by
    unfold encSearchParams
    polytime
  exact (isOraclePPTOn_querySpectrumFrom.map computableInPolyTime_compileVotes).preprocess
    (prepare := fun p : ℕ × ℕ × ℕ =>
      ((p.1, kmPrecision p.2.1 p.2.2), detKMTriples p.1 p.2.1 p.2.2))
    ((hn.prod hd).prod detKMTriples_polyTime)

private def detTriple {n M : ℕ} (g : Fin M → BitString n) (t : Fin (M * (M * M))) :
    KMTriple (Fin n) :=
  let p := finProdFinEquiv.symm t
  let q := finProdFinEquiv.symm p.2
  (g q.1, g q.2, g p.1)

private theorem detKMTriples_eq_ofFn {n : ℕ} (xs : List (List Bool))
    (hxs : ∀ x ∈ xs, x.length = n) :
    (xs.flatMap fun z => xs.flatMap fun x => xs.map fun y => (x, y, z)) =
      List.ofFn fun t : Fin (xs.length * (xs.length * xs.length)) =>
        tripleWords (detTriple (fun i : Fin xs.length => ofList n (xs.getD i [])) t) := by
  have hof (i : Fin xs.length) : List.ofFn (ofList n (xs.getD i [])) = xs[i] := by
    rw [List.getD_eq_getElem _ [] i.isLt]
    exact ofFn_ofList (hxs _ (List.getElem_mem i.isLt))
  have hmap_ofFn {α : Type} (F : List Bool → α) :
      xs.map F = List.ofFn fun i : Fin xs.length => F xs[i] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := xs)]
    rw [List.map_ofFn]
    rfl
  have hinner (z : List Bool) :
      (xs.flatMap fun x => xs.map fun y => (x, y, z)) =
        List.ofFn fun q : Fin (xs.length * xs.length) =>
          (xs[(finProdFinEquiv.symm q).1], xs[(finProdFinEquiv.symm q).2], z) := by
    change (xs.map fun x => xs.map fun y => (x, y, z)).flatten = _
    rw [hmap_ofFn]
    simp_rw [hmap_ofFn]
    exact Cslib.ForMathlib.List.flatten_ofFn_ofFn fun i j => (xs[i], xs[j], z)
  change (xs.map fun z => xs.flatMap fun x => xs.map fun y => (x, y, z)).flatten = _
  rw [hmap_ofFn]
  simp_rw [hinner]
  rw [Cslib.ForMathlib.List.flatten_ofFn_ofFn]
  refine List.ext_getElem (by simp) fun t ht _ => ?_
  simp only [List.getElem_ofFn, detTriple, tripleWords, Prod.map, hof]

private theorem bucketMean_detTriple {n M : ℕ} (hM : 0 < M) (g : Fin M → BitString n)
    (F : BitString n → ℝ) (J S : Finset (Fin n)) :
    bucketMean F (detTriple g) J S = sampleSpaceBucketWeight g g F J S := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [bucketMean, sampleSpaceBucketWeight_def, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Fintype.card_fin]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin M × Fin (M * M) =>
      let (x, y, z) := detTriple g (finProdFinEquiv p)
      F (J.piecewise x z) * chi ℝ S x * (F (J.piecewise y z) * chi ℝ S y)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner (k : Fin M) :
      ∑ q : Fin (M * M),
        (let (x, y, z) := detTriple g (finProdFinEquiv (k, q))
         F (J.piecewise x z) * chi ℝ S x * (F (J.piecewise y z) * chi ℝ S y)) =
      (M : ℝ) ^ 2 * (sampleSpaceCoeff g (fun x => F (J.piecewise x (g k))) S) ^ 2 := by
    rw [← Fintype.sum_equiv finProdFinEquiv (fun r : Fin M × Fin M =>
        (F (J.piecewise (g r.1) (g k)) * chi ℝ S (g r.1)) *
        (F (J.piecewise (g r.2) (g k)) * chi ℝ S (g r.2))) _ (fun r => by
          simp only [detTriple, Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, ← sq, sampleSpaceCoeff_def,
      Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hM0)]
  simp_rw [hinner, ← Finset.mul_sum]
  push_cast
  field_simp

private theorem empiricalCoeff_detTriple {n M : ℕ} (hM : 0 < M) (g : Fin M → BitString n)
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    empiricalCoeff (examples f fun t => (detTriple g t).1) S =
      sampleSpaceCoeff g (fun x => signVal (f x)) S := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [empiricalCoeff, sampleSpaceCoeff_def, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Fintype.card_fin]
  rw [← Fintype.sum_equiv finProdFinEquiv (fun p : Fin M × Fin (M * M) =>
      signVal (f (detTriple g (finProdFinEquiv p)).1) *
        chi ℝ S (detTriple g (finProdFinEquiv p)).1) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner (k : Fin M) :
      ∑ q : Fin (M * M),
        signVal (f (detTriple g (finProdFinEquiv (k, q))).1) *
          chi ℝ S (detTriple g (finProdFinEquiv (k, q))).1 =
      (M : ℝ) * ∑ i : Fin M, signVal (f (g i)) * chi ℝ S (g i) := by
    rw [← Fintype.sum_equiv finProdFinEquiv (fun r : Fin M × Fin M =>
        signVal (f (g r.1)) * chi ℝ S (g r.1)) _ (fun r => by
          simp only [detTriple, Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

private theorem detTriple_accurate {n s d : ℕ} (f : BooleanFunction n) (hs : 1 ≤ s) (hd : 0 < d)
    (hL : ∑ U, |fourierCoeff (fun x => signVal (f x)) U| ≤ s) :
    let xs := poweringMasks n ((2 * s + s * s) * (d + 1))
    let ω := detTriple (fun i : Fin xs.length => ofList n (xs.getD i []))
    (∀ J S, |bucketMean (fun x => (rationalSigns f x : ℝ)) ω J S -
        bucketWeight (fun x => (rationalSigns f x : ℝ)) J S| < 1 / (d : ℝ)) ∧
    (∀ S, |empiricalCoeff (examples f fun t => (ω t).1) S -
        fourierCoeff (fun x => signVal (f x)) S| ≤ 1 / (d : ℝ)) := by
  let k := (2 * s + s * s) * (d + 1)
  let xs := poweringMasks n k
  let g : Fin xs.length → BitString n := fun i => ofList n (xs.getD i [])
  have hk : 1 ≤ k := Nat.mul_pos (by nlinarith) (Nat.succ_pos d)
  have hM : 0 < xs.length := NeZero.pos _
  have : Nonempty (Fin xs.length) := Fin.pos_iff_nonempty.mp hM
  have hbias := isSmallBias_poweringMasks n hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hinv_lt : (1 : ℝ) / ((d : ℝ) + 1) < 1 / (d : ℝ) :=
    one_div_lt_one_div_of_lt hd_pos (by linarith)
  have hscale : (2 * (s : ℝ) + (s : ℝ) * (s : ℝ)) * (1 / (k : ℝ)) = 1 / ((d : ℝ) + 1) := by
    have hpoly : (0 : ℝ) < 2 * (s : ℝ) + (s : ℝ) * (s : ℝ) := by positivity
    simp only [k]
    push_cast
    field_simp
  refine ⟨fun J S => ?_, fun S => ?_⟩
  · simp only [cast_rationalSigns]
    rw [bucketMean_detTriple hM]
    have hb := abs_sampleSpaceBucketWeight_sub_bucketWeight_le (by positivity) (by positivity)
      hbias hbias (f := fun x => signVal (f x)) (fun x => by cases f x <;> norm_num) J S
    have hL0 : 0 ≤ ∑ U, |fourierCoeff (fun x => signVal (f x)) U| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hle : 2 * (∑ U, |fourierCoeff (fun x => signVal (f x)) U|) * (1 / (k : ℝ)) +
        (∑ U, |fourierCoeff (fun x => signVal (f x)) U|) ^ 2 * (1 / (k : ℝ)) ≤
        1 / ((d : ℝ) + 1) := by
      calc _ ≤ 2 * (s : ℝ) * (1 / (k : ℝ)) + (s : ℝ) ^ 2 * (1 / (k : ℝ)) := by gcongr
        _ = (2 * (s : ℝ) + (s : ℝ) * (s : ℝ)) * (1 / (k : ℝ)) := by ring
        _ = 1 / ((d : ℝ) + 1) := hscale
    exact (hb.trans hle).trans_lt hinv_lt
  · rw [empiricalCoeff_detTriple hM]
    have hc := abs_sampleSpaceCoeff_sub_fourierCoeff_le (by positivity) hbias
      (fun x => signVal (f x)) S
    have hsle : (s : ℝ) ≤ 2 * (s : ℝ) + (s : ℝ) * (s : ℝ) := by nlinarith
    have hle : (∑ U, |fourierCoeff (fun x => signVal (f x)) U|) * (1 / (k : ℝ)) ≤
        1 / ((d : ℝ) + 1) :=
      ((mul_le_mul_of_nonneg_right (hL.trans hsle) (by positivity)).trans_eq hscale)
    exact (hc.trans hle).trans hinv_lt.le

private theorem detKM_run_accurate {n s r : ℕ} (f : BooleanFunction n) (hs : 1 ≤ s)
    (hL : ∑ U, |fourierCoeff (fun x => signVal (f x)) U| ≤ s) :
    ∃ (m : ℕ) (_ : 0 < m) (ws : List (List Bool)) (e : LabeledSample (BitString n) Bool m),
      (detKMCode n s r).run (membershipOracle f) =
        pure (compileVotes (ws, List.ofFn fun j => (List.ofFn (e j).1, (e j).2))) ∧
      IsHeavyList (fun x => signVal (f x)) √(8 / (kmPrecision s r : ℝ)) ws ∧
      (∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤
        1 / (kmPrecision s r : ℝ)) := by
  let d := kmPrecision s r
  let k := (2 * s + s * s) * (d + 1)
  let xs := poweringMasks n k
  let ω := detTriple (fun i : Fin xs.length => ofList n (xs.getD i []))
  have hd : 0 < d := by
    unfold d kmPrecision
    positivity
  have hM : 0 < xs.length := NeZero.pos _
  have hM3 : 0 < xs.length * (xs.length * xs.length) := by positivity
  obtain ⟨hbucket, hcoeff⟩ := detTriple_accurate f hs hd hL
  have hhe : √(8 / (d : ℝ)) ^ 2 * d = 8 := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (Nat.cast_pos.mpr hd).ne']
  have hrun : (detKMCode n s r).run (membershipOracle f) =
      pure (compileVotes
        (boundedBuckets (bucketInput (rationalSigns f) ω d (List.finRange n).reverse),
          List.ofFn fun j => (List.ofFn (ω j).1, f (ω j).1))) := by
    rw [detKMCode, detKMTriples, detKMTriples_eq_ofFn xs (poweringMasks_size n k).2.2,
      ProbOracleComp.run_map, run_querySpectrumFrom, map_pure]
  refine ⟨_, hM3, _, examples f fun t => (ω t).1, hrun, ?_, hcoeff⟩
  simpa only [cast_rationalSigns] using isHeavyList_boundedBuckets (rationalSigns f) (by simp)
    (τ := √(8 / (d : ℝ))) (by positivity) (by linarith) (fun _ => by linarith)
    ω (l := (List.finRange n).reverse) (by ext; simp) (fun J _ S => hbucket J S)

/-- **Theorem 6.42** [O'Donnell, Theorem 6.42, p. 158][ODonnell2014]: for any Boolean function
`f : BooleanFunction n` with spectral 1-norm `‖f̂‖₁ ≤ L` and any `ε > 0`, running the zero-coin
deterministic polynomial-time learner `detKMCode n ⌈L⌉₊ ⌈1 / ε⌉₊` on `membershipOracle f`
deterministically returns `pure code` whose decoded circuit achieves uniform error at most `ε`. -/
theorem detKMCode_learns_spectralNorm {n : ℕ} {f : BooleanFunction n} {L ε : ℝ}
    (hf : f ∈ spectralNormClass (Fin n) L) (hε : 0 < ε) :
    ∃ code : Dense.System,
      (detKMCode n ⌈L⌉₊ ⌈1 / ε⌉₊).run (membershipOracle f) = pure code ∧
      uniformError f (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0) ≤ ε := by
  have hs1 : 1 ≤ ⌈L⌉₊ :=
    Nat.ceil_pos.mpr (zero_lt_one.trans_le ((one_le_sum_abs_fourierCoeff_signVal f).trans hf))
  obtain ⟨m, hm, ws, e, hrun, hheavy, hcoeff⟩ :=
    detKM_run_accurate (r := ⌈1 / ε⌉₊) f hs1 (hf.trans (Nat.le_ceil L))
  exact ⟨_, hrun, uniformError_compileVotes_le_of_spectralNorm hf hε hm ws e hheavy hcoeff⟩

/-- **Decision-tree corollary of Theorem 6.42** [O'Donnell, p. 159][ODonnell2014]: any Boolean
function computed by a decision tree with at most `s` leaves is deterministically learned from
membership queries to error `ε` in `poly(n, s, 1 / ε)` time. -/
theorem detKMCode_learns_decisionTree {n s : ℕ} {f : BooleanFunction n} {ε : ℝ}
    (hf : f ∈ decisionTreeClass (Fin n) s) (hε : 0 < ε) :
    ∃ code : Dense.System,
      (detKMCode n s ⌈1 / ε⌉₊).run (membershipOracle f) = pure code ∧
      uniformError f (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0) ≤ ε := by
  obtain ⟨t, ht, hle⟩ := hf
  have hspec : f ∈ spectralNormClass (Fin n) s := by
    change ∑ S, |fourierCoeff (fun x => signVal (f x)) S| ≤ (s : ℝ)
    have h1 := DecisionTree.sum_abs_fourierCoeff_signVal_le_leafCount id t
    rw [show (fun x => signVal (f x)) = fun x => signVal (t.eval x) from
      funext fun x => congrArg signVal (ht x).symm]
    exact h1.trans (by exact_mod_cast hle)
  simpa only [Nat.ceil_natCast] using detKMCode_learns_spectralNorm hspec hε

/-- **Theorem 6.43** [O'Donnell, Theorem 6.43, p. 159][ODonnell2014]: any Boolean function
`f : BooleanFunction n` with Fourier sparsity at most `s` (in particular `s = 2 ^ O(k)`) is
deterministically learned **exactly** (`0` error) from membership queries by `detKMCode n s 0` in
uniform `poly(n, s)` time (hence `poly(n, 2 ^ k)` time for `s = 2 ^ (c * k)`). -/
theorem detKMCode_learns_sparse {n s : ℕ} {f : BooleanFunction n}
    (hf : #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0} ≤ s) :
    ∃ code : Dense.System,
      (detKMCode n s 0).run (membershipOracle f) = pure code ∧
      (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0) = f := by
  have hs1 : 1 ≤ s := (Communication.one_le_fourierSparsitySign f).trans hf
  have hL : ∑ U, |fourierCoeff (fun x => signVal (f x)) U| ≤ s := by
    have h1 := Communication.spectralNorm_le_sqrt_fourierSparsitySign f
    have h2 : √((Communication.fourierSparsitySign f : ℕ) : ℝ) ≤ √(s : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hf)
    have h3 : √(s : ℝ) ≤ (s : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), sq]
      exact_mod_cast Nat.le_mul_self s
    exact h1.trans (h2.trans h3)
  obtain ⟨m, hm, ws, e, hrun, hheavy, hcoeff⟩ := detKM_run_accurate (r := 0) f hs1 hL
  exact ⟨_, hrun, eval_compileVotes_eq_of_sparse hf hm ws e hheavy hcoeff⟩

/-- **Depth-`k` decision-tree corollary of Theorem 6.43** [O'Donnell, p. 159][ODonnell2014]: any
Boolean function computed by a decision tree of depth at most `k` is deterministically learned
exactly (`0` error) from membership queries in `poly(n, 2 ^ k)` time. -/
theorem detKMCode_learns_depth {n k : ℕ} {f : BooleanFunction n}
    (hf : DecisionTree.complexity f ≤ k) :
    ∃ code : Dense.System,
      (detKMCode n ((2 ^ k) ^ 2) 0).run (membershipOracle f) = pure code ∧
      (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0) = f :=
  detKMCode_learns_sparse (fourierSparsity_le_of_depth hf)

/-- **Junta corollary of Theorem 6.43** [O'Donnell, Theorem 6.43][ODonnell2014]: any `k`-junta is
deterministically learned exactly (`0` error) from membership queries in `poly(n, 2 ^ k)` time. -/
theorem detKMCode_learns_junta {n k : ℕ} {f : BooleanFunction n}
    (hf : ∃ J : Finset (Fin n), #J ≤ k ∧ DependsOn f (J : Set (Fin n))) :
    ∃ code : Dense.System,
      (detKMCode n ((2 ^ k) ^ 2) 0).run (membershipOracle f) = pure code ∧
      (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0) = f :=
  detKMCode_learns_depth (complexity_le_of_junta hf)

end Cslib.MachineLearning.UniformLearning
