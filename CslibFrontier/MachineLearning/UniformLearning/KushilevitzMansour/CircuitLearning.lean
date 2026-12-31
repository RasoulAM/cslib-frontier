/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KnownSpectrum
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.QueryTime
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.BooleanAnalysis.SpectralConcentration
import CslibFrontier.Foundations.BooleanAnalysis.SparseGranularity
import CslibFrontier.Computability.DecisionTree.SpectralNorm
import CslibFrontier.Computability.Communication.FourierFolding
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Learning circuits by membership queries

A single oracle program generates a bounded list of masks, estimates their
coefficients from the first points of the same triples, and writes the signed
parity instructions of a strict majority circuit.

## Main definitions

* `kmPrecision` chooses the search parameter from the class bound and inverse accuracy.
* `kmCode` produces the circuit representation.
* `runKM` decodes its output on a Boolean membership oracle.

## Main results

* `Cslib.MachineLearning.UniformLearning.querySpectrum_failure_le` controls the mask list
  and empirical estimates together.
* `isOraclePPTOn_kmCode` gives the worst-case polynomial clock.
* `kmCode_learns_concentrated` and `kmCode_learns_spectralNorm` give the two
  approximate learning guarantees.
* `kmCode_learns_sparse`, `kmCode_learns_depth` and `kmCode_learns_junta`
  prove exact recovery with high probability.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, p. 83,
  Exercise 3.37 on p. 89 and attribution on p. 92 to Kushilevitz and Mansour
  for the algorithm and part (b), and to Gopalan et al. for part (c).
* [P. Gopalan et al.,
  *Testing Fourier Dimensionality and Sparsity*][GopalanODonnellServedioShpilkaWimmer2011],
  §8.1, Theorem 8.1 (granularity) and the exact learning discussion on pp. 21–22.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM Circuits
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

/-- Compile selected masks and the labeled rows returned by `querySpectrum`
into the signed parity instructions of the spectrum circuit. -/
def compileVotes (p : List (List Bool) × List (List Bool × Bool)) : Dense.System :=
  spectrumVotes (p.1, p.2.map fun r => ⟨r.1, r.2⟩)

/-- The compilation is polynomial in the masks and the returned batch. -/
theorem computableInPolyTime_compileVotes :
    ComputableInPolyTime compileVotes
      (encProd (encList encBits) (encList (encProd encBits encBool))) Dense.encSystem := by
  unfold compileVotes
  apply computableInPolyTime_spectrumVotes.comp
  unfold encSpectrumInput
  polytime

/-- The decoded instructions use precisely the empirical coefficients of the chosen masks. -/
theorem eval_compileVotes {n m : ℕ} (T : Finset (Finset (Fin n)))
    {L : List (List Bool)} (hp : L.Perm (T.toList.map indicatorList))
    (e : LabeledSample (BitString n) Bool m) (hm : 0 < m) :
    (fun x => (spectrumCircuit n (compileVotes
      (L, List.ofFn fun j => (List.ofFn (e j).1, (e j).2)))).eval Boolean.interpretation x 0) =
        signRound fun x => ∑ S ∈ T, empiricalCoeff e S * chi ℝ S x := by
  simpa only [compileVotes, List.map_ofFn, Function.comp_def, spectrumInput, sampleSystem]
    using eval_spectrumCircuit T hp e hm

/-- A common inverse weight parameter for class bound `s` and inverse accuracy
`r = ⌈1/ε⌉`. The first term suffices for concentration, the first two for
spectral norm. At `r = 0` only the exact sparse learning term remains. -/
@[expose] def kmPrecision (s r : ℕ) := (2 + 16 * s) * r + 32 * s ^ 2 * r ^ 2 + 8 * s ^ 2

/-- The Kushilevitz–Mansour algorithm computes both the precision and the number
of independent triples. Each output row specifies a parity mask and a sign. -/
noncomputable def kmCode (n s r : ℕ) : FunctionOracleComp Unit Dense.System :=
  let d := kmPrecision s r
  compileVotes <$> querySpectrum n d (44 * d ^ 2 * (n + 2))

/-- The oracle machine runs in polynomial time in the unary dimension, class
bound and inverse accuracy, even with inaccurate estimates. -/
theorem isOraclePPTOn_kmCode :
    IsOraclePPTOn encSearchParams Dense.encSystem
      (fun p => kmCode p.1 p.2.1 p.2.2) := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => kmPrecision p.2.1 p.2.2)
      encSearchParams encUnary := by
    unfold kmPrecision encSearchParams
    simp only [sq]
    polytime
  apply IsOraclePPTOn.preprocess (prepare := fun p : ℕ × ℕ × ℕ =>
    let d := kmPrecision p.2.1 p.2.2
    (p.1, d, 44 * d ^ 2 * (p.1 + 2))) (middle := encSearchParams)
    (program := fun p => compileVotes <$> querySpectrum p.1 p.2.1 p.2.2)
  · exact isOraclePPTOn_querySpectrum.map computableInPolyTime_compileVotes
  · unfold encSearchParams at *
    simp only [sq]
    polytime

variable {n d s r : ℕ}

/-- The law of the decoded classifier on the target's membership oracle. -/
@[expose] noncomputable def runKM (f : BooleanFunction n) (s r : ℕ) : PMF (BooleanFunction n) :=
  (ProbComp.eval ((kmCode n s r).run (membershipOracle f))).map
    fun code x => (spectrumCircuit n code).eval Boolean.interpretation x 0

/-- A single high-probability event gives a heavy list at threshold `τ` and
simultaneously accurate coefficients from the returned examples. Any postprocessing
property proved under these two guarantees inherits the same failure bound. -/
theorem querySpectrum_failure_le (f : BooleanFunction n) {τ : ℝ} (hτ : 0 < τ)
    (hlo : 5 ≤ τ ^ 2 * d) (hhi : 3 < d → τ ^ 2 * d ≤ 12)
    {m : ℕ} (hm : 44 * d ^ 2 * (n + 2) ≤ m)
    (P : List (List Bool) × List (List Bool × Bool) → Prop)
    (hP : ∀ (L : List (List Bool)) (e : LabeledSample (BitString n) Bool m),
      IsHeavyList (fun x => signVal (f x)) τ L →
      (∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤ 1 / d) →
      P (L, List.ofFn fun j => (List.ofFn (e j).1, (e j).2))) :
    (ProbComp.eval ((querySpectrum n d m).run (membershipOracle f))).toOuterMeasure
      {p | ¬ P p} ≤ ENNReal.ofReal (1 / 10) := by
  have hd' : 0 < d := Nat.pos_of_ne_zero fun h => by norm_num [h] at hlo
  rw [eval_querySpectrum, PMF.toOuterMeasure_map_apply]
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono ?_).trans
    (uniform_not_accurate_prefix_le (f := fun x => signVal (f x)) (by simp) hd' hm)
  intro ω h ha
  refine h (hP _ (examples f fun j => (ω j).1) ?_ fun S => (ha.2 S).le)
  simpa only [cast_rationalSigns] using isHeavyList_boundedBuckets
    (rationalSigns f) (by simp) hτ
    hlo hhi ω
    (l := (List.finRange n).reverse) (by ext; simp)
    (by simpa only [cast_rationalSigns] using ha.1)

private theorem runKM_failure_le_of_heavyList (f : BooleanFunction n) (hd : 0 < d)
    (hd₀ : kmPrecision s r = d) (P : BooleanFunction n → Prop)
    (hP : ∀ {m : ℕ} (_ : 0 < m) (ws : List (List Bool)) (e : LabeledSample (BitString n) Bool m),
      IsHeavyList (fun x => signVal (f x)) √(8 / (d : ℝ)) ws →
      (∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤ 1 / (d : ℝ)) →
      P (fun x => (spectrumCircuit n (compileVotes
        (ws, List.ofFn fun j => (List.ofFn (e j).1, (e j).2)))).eval
          Boolean.interpretation x 0)) :
    (runKM f s r).toOuterMeasure {g | ¬ P g} ≤ ENNReal.ofReal (1 / 10) := by
  have hm' : 0 < 44 * d ^ 2 * (n + 2) := by positivity
  rw [runKM, kmCode, hd₀, ProbOracleComp.run_map, ProbComp.eval_map, PMF.map_comp,
    PMF.toOuterMeasure_map_apply]
  have he : √(8 / (d : ℝ)) ^ 2 * d = 8 := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact querySpectrum_failure_le f (by positivity) (by rw [he]; norm_num)
    (by intro; rw [he]; norm_num) le_rfl
    (fun p => P fun x => (spectrumCircuit n (compileVotes p)).eval Boolean.interpretation x 0)
    (fun L e hheavy hcoeff => hP hm' L e hheavy hcoeff)

private theorem uniformError_of_heavyList {m : ℕ} (f : BooleanFunction n) (hd : 0 < d)
    (hm : 0 < m) (ws : List (List Bool)) (e : LabeledSample (BitString n) Bool m)
    (hheavy : IsHeavyList (fun x => signVal (f x)) √(8 / (d : ℝ)) ws)
    (hcoeff : ∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤ 1 / (d : ℝ))
    {ε : ℝ}
    (h : ∀ U : Finset (Finset (Fin n)),
      (∀ S ∈ U, |fourierCoeff (fun x => signVal (f x)) S| ≤ √(8 / d)) →
      1 / (d : ℝ) + ∑ S ∈ U, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε) :
    uniformError f (fun x => (spectrumCircuit n (compileVotes
      (ws, List.ofFn fun j => (List.ofFn (e j).1, (e j).2)))).eval
        Boolean.interpretation x 0) ≤ ε := by
  obtain ⟨T, hp, hin, _, hcard⟩ := hheavy
  rw [eval_compileVotes T hp e hm]
  have hT : #T ≤ d := by
    rw [Real.sq_sqrt (by positivity)] at hcard
    field_simp at hcard
    exact_mod_cast (show (#T : ℝ) ≤ d by linarith)
  refine (uniformError_signRound_sum_mul_chi_le f T (empiricalCoeff e) (fun S _ => hcoeff S)).trans
    ((add_le_add_left ?_ _).trans (h Tᶜ fun S hs =>
      le_of_not_gt fun hh => mem_compl.mp hs (hin S hh.le)))
  calc
    _ ≤ (d : ℝ) * (1 / d) ^ 2 := by gcongr
    _ = 1 / (d : ℝ) := by field_simp

/-- **Theorem 3.37** [ODonnell2014]. Learn a function concentrated on an unknown
collection of size at most `M`. Only the bound is supplied. -/
theorem kmCode_learns_concentrated {f : BooleanFunction n} {M : ℕ} {ε : ℝ}
    (hf : f ∈ concentratedClass (Fin n) M (ε / 4)) (hε : 0 < ε) :
    (runKM f M ⌈1 / ε⌉₊).toOuterMeasure {g | ε < uniformError f g} ≤
      ENNReal.ofReal (1 / 10) := by
  let d := kmPrecision M ⌈1 / ε⌉₊
  have hd : (2 + 16 * (M : ℝ)) / ε ≤ d := by
    unfold d kmPrecision
    push_cast
    rw [div_eq_mul_one_div]
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have hd' : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd)
  have hb : 1 / (d : ℝ) + M * (8 / d) ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at hd
    field_simp
    linarith
  obtain ⟨T, hT, htail⟩ := hf
  simp_rw [← not_le]
  refine runKM_failure_le_of_heavyList f hd' rfl (fun g => uniformError f g ≤ ε)
    fun hm ws e hheavy hcoeff =>
      uniformError_of_heavyList f hd' hm ws e hheavy hcoeff fun U hu => ?_
  have he := sum_fourierCoeff_sq_le_sum_compl_add hu T
  rw [Real.sq_sqrt (by positivity)] at he
  have ht : (#T : ℝ) * (8 / d) ≤ M * (8 / (d : ℝ)) := by gcongr
  linarith

private theorem spectralNorm_precision_bound {f : BooleanFunction n} {L ε : ℝ}
    (hf : f ∈ spectralNormClass (Fin n) L) (hε : 0 < ε) :
    let d := kmPrecision ⌈L⌉₊ ⌈1 / ε⌉₊
    0 < d ∧ ∀ U : Finset (Finset (Fin n)),
      (∀ S ∈ U, |fourierCoeff (fun x => signVal (f x)) S| ≤ √(8 / d)) →
      1 / (d : ℝ) + ∑ S ∈ U, fourierCoeff (fun x => signVal (f x)) S ^ 2 ≤ ε := by
  let d := kmPrecision ⌈L⌉₊ ⌈1 / ε⌉₊
  have hL : 0 ≤ L := zero_le_one.trans ((one_le_sum_abs_fourierCoeff_signVal f).trans hf)
  have hd : 2 / ε + 32 * L ^ 2 / ε ^ 2 ≤ d := by
    unfold d kmPrecision
    push_cast
    rw [div_eq_mul_one_div, div_eq_mul_one_div (32 * L ^ 2), ← one_div_pow]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hr := Nat.le_ceil (1 / ε)
    have hs := Nat.le_ceil L
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hd' : 0 < d := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hd)
  have he : 1 / (d : ℝ) ≤ ε / 2 := by
    have hh : 2 / ε ≤ (d : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hd
    rw [div_le_iff₀ hε] at hh
    field_simp
    linarith
  have hl : √(8 / (d : ℝ)) * L ≤ ε / 2 := by
    have hh : 32 * L ^ 2 / ε ^ 2 ≤ (d : ℝ) :=
      (le_add_of_nonneg_left (by positivity)).trans hd
    rw [div_le_iff₀ (by positivity)] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  refine ⟨hd', fun U hu => ?_⟩
  exact (add_le_add he (((sum_fourierCoeff_sq_le_mul_sum_abs (by positivity) hu).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))).trans hl)).trans_eq (add_halves _)

/-- Deterministic circuit-error guarantee for spectral-norm targets given an accurate heavy list
and accurate empirical Fourier coefficients at precision `kmPrecision ⌈L⌉₊ ⌈1 / ε⌉₊`. -/
theorem uniformError_compileVotes_le_of_spectralNorm {f : BooleanFunction n} {L ε : ℝ}
    (hf : f ∈ spectralNormClass (Fin n) L) (hε : 0 < ε) {m : ℕ} (hm : 0 < m)
    (ws : List (List Bool)) (e : LabeledSample (BitString n) Bool m)
    (hheavy : IsHeavyList (fun x => signVal (f x)) √(8 / (kmPrecision ⌈L⌉₊ ⌈1 / ε⌉₊ : ℝ)) ws)
    (hcoeff : ∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤
      1 / (kmPrecision ⌈L⌉₊ ⌈1 / ε⌉₊ : ℝ)) :
    uniformError f (fun x => (spectrumCircuit n (compileVotes
      (ws, List.ofFn fun j => (List.ofFn (e j).1, (e j).2)))).eval
        Boolean.interpretation x 0) ≤ ε := by
  obtain ⟨hd', hbound⟩ := spectralNorm_precision_bound hf hε
  exact uniformError_of_heavyList f hd' hm ws e hheavy hcoeff hbound

/-- **Theorem 3.38** [ODonnell2014]. Learn a function with spectral
norm bounded by `L` from the rounded bound and inverse accuracy. -/
theorem kmCode_learns_spectralNorm {f : BooleanFunction n} {L ε : ℝ}
    (hf : f ∈ spectralNormClass (Fin n) L) (hε : 0 < ε) :
    (runKM f ⌈L⌉₊ ⌈1 / ε⌉₊).toOuterMeasure {g | ε < uniformError f g} ≤
      ENNReal.ofReal (1 / 10) := by
  obtain ⟨hd', _⟩ := spectralNorm_precision_bound hf hε
  simp_rw [← not_le]
  exact runKM_failure_le_of_heavyList f hd' rfl (fun g => uniformError f g ≤ ε)
    fun hm ws e hheavy hcoeff =>
      uniformError_compileVotes_le_of_spectralNorm hf hε hm ws e hheavy hcoeff

private theorem le_abs_of_sparse {f : BooleanFunction n} {S : Finset (Fin n)}
    (hS : fourierCoeff (fun x => signVal (f x)) S ≠ 0) {s : ℕ}
    (hf : #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0} ≤ s) :
    1 / (s : ℝ) ≤ |fourierCoeff (fun x => signVal (f x)) S| := by
  set N := #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0}
  have hn : 0 < N := card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
  have hpow : 2 ^ (Nat.log 2 N - 1) ≤ s :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)).trans
      ((Nat.pow_log_le_self 2 hn.ne').trans hf)
  obtain ⟨a, ha⟩ := exists_fourierCoeff_signVal_eq_intCast_div_of_sparsity f S
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun he => hS (by simp [ha, he])
  rw [ha, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (Nat.log 2 N - 1))]
  exact div_le_div₀ (abs_nonneg _) h1 (by positivity) (by exact_mod_cast hpow)

private theorem exact_signRound_of_support (f : BooleanFunction n)
    (T : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℝ)
    (hout : ∀ S ∈ Tᶜ, fourierCoeff (fun x => signVal (f x)) S = 0)
    (hT : #T < d)
    (hc : ∀ S ∈ T, |c S - fourierCoeff (fun x => signVal (f x)) S| ≤ 1 / d) :
    (signRound fun x => ∑ S ∈ T, c S * chi ℝ S x) = f := by
  funext x
  let F := fun y => signVal (f y)
  have he : ∑ S ∈ T, fourierCoeff F S * chi ℝ S x = signVal (f x) := by
    refine (sum_subset (subset_univ T) ?_).trans (sum_fourierCoeff_mul_chi F x)
    intro S _ hs
    rw [show fourierCoeff F S = 0 from hout S (mem_compl.mpr hs), zero_mul]
  have h : |(∑ S ∈ T, c S * chi ℝ S x) - signVal (f x)| < 1 := by
    rw [← he, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans_lt ((sum_le_sum (g := fun _ => 1 / (d : ℝ))
      (fun S hs => ?_)).trans_lt ?_)
    · rw [← sub_mul, abs_mul, abs_chi, mul_one]
      exact hc S hs
    · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_lt_one (Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt hT))).mpr
        (Nat.cast_lt.mpr hT)
  rw [signRound_apply]
  have hh := abs_lt.mp h
  cases heq : f x <;> rw [heq] at hh <;> norm_num at hh ⊢ <;> linarith

/-- Deterministic exact-recovery guarantee for `s`-sparse targets given an accurate heavy list
and accurate empirical Fourier coefficients at precision `kmPrecision s 0 = 8 * s ^ 2`. -/
theorem eval_compileVotes_eq_of_sparse {f : BooleanFunction n} {s : ℕ}
    (hf : #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0} ≤ s) {m : ℕ} (hm : 0 < m)
    (ws : List (List Bool)) (e : LabeledSample (BitString n) Bool m)
    (hheavy : IsHeavyList (fun x => signVal (f x)) √(8 / (kmPrecision s 0 : ℝ)) ws)
    (hcoeff : ∀ S, |empiricalCoeff e S - fourierCoeff (fun x => signVal (f x)) S| ≤
      1 / (kmPrecision s 0 : ℝ)) :
    (fun x => (spectrumCircuit n (compileVotes
      (ws, List.ofFn fun j => (List.ofFn (e j).1, (e j).2)))).eval
        Boolean.interpretation x 0) = f := by
  let d := 8 * s ^ 2
  have hd_eq : kmPrecision s 0 = d := by simp [kmPrecision, d]
  have hs : 0 < s := (Communication.one_le_fourierSparsitySign f).trans hf
  have hsd : s < d := by unfold d; nlinarith
  have hd' : 0 < d := hs.trans hsd
  rw [hd_eq] at hheavy hcoeff
  obtain ⟨T, hp, hin, hout, _⟩ := hheavy
  rw [eval_compileVotes T hp e hm]
  refine exact_signRound_of_support f T (empiricalCoeff e) ?_ (lt_of_le_of_lt
    ((card_le_card ?_).trans hf) hsd) (fun S _ => hcoeff S)
  · intro S hS
    by_contra hne
    have hle : √(8 / (d : ℝ)) ≤ 1 / s := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      field_simp
      exact_mod_cast (le_refl d)
    exact mem_compl.mp hS (hin S (hle.trans (le_abs_of_sparse hne hf)))
  · intro S hS
    have hpos : 0 < √(8 / (d : ℝ)) / 2 := half_pos (by positivity)
    exact mem_filter.mpr ⟨mem_univ _, abs_pos.mp (hpos.trans (hout S hS))⟩

/-- **Exercise 3.37(c)** [ODonnell2014]. Polynomial time in `n,s` for exact
learning of any target with at most `s` nonzero Fourier coefficients. -/
theorem kmCode_learns_sparse {f : BooleanFunction n} {s : ℕ}
    (hf : #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0} ≤ s) :
    (runKM f s 0).toOuterMeasure {g | g ≠ f} ≤ ENNReal.ofReal (1 / 10) := by
  have hs : 0 < s := (Communication.one_le_fourierSparsitySign f).trans hf
  have hd' : 0 < kmPrecision s 0 := by
    unfold kmPrecision
    positivity
  exact runKM_failure_le_of_heavyList f hd' rfl (fun g => g = f)
    fun hm ws e hheavy hcoeff => eval_compileVotes_eq_of_sparse hf hm ws e hheavy hcoeff

/-- A Boolean function of decision-tree depth at most `k` has Fourier sparsity at most
`(2 ^ k) ^ 2`. -/
theorem fourierSparsity_le_of_depth {f : BooleanFunction n} {k : ℕ}
    (hf : DecisionTree.complexity f ≤ k) :
    #{U | fourierCoeff (fun x => signVal (f x)) U ≠ 0} ≤ (2 ^ k) ^ 2 := by
  obtain ⟨t, ht, hk⟩ := DecisionTree.complexity_le_iff.mp hf
  rw [← DecisionTree.computes_iff.mp ht, sq]
  refine (DecisionTree.card_filter_fourierCoeff_signVal_ne_zero_le id t).trans
    (Nat.mul_le_mul (t.leafCount_le_two_pow_depth.trans ?_) ?_)
  · exact Nat.pow_le_pow_right (by decide) hk
  · exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans hk)

/-- A `k`-junta has decision-tree depth at most `k`. -/
theorem complexity_le_of_junta {f : BooleanFunction n} {k : ℕ}
    (hf : ∃ J : Finset (Fin n), #J ≤ k ∧ DependsOn f (J : Set (Fin n))) :
    DecisionTree.complexity f ≤ k := by
  obtain ⟨J, hJ, h⟩ := hf
  apply DecisionTree.complexity_le_iff.mpr
  refine ⟨DecisionTree.queryAll f J.toList 0, ?_, (DecisionTree.depth_queryAll_le _ _ _).trans
    (by rwa [length_toList])⟩
  intro x
  exact DecisionTree.eval_queryAll_of_congr (fun _ _ he => h fun i hi =>
    he i (mem_toList.mpr hi)) _ _

/-- **Exercise 3.37(b)** [ODonnell2014]. A depth-`k` decision tree has at most
`(2^k)^2` nonzero coefficients, so exact learning takes time polynomial in `n,2^k`. -/
theorem kmCode_learns_depth {f : BooleanFunction n} {k : ℕ}
    (hf : DecisionTree.complexity f ≤ k) :
    (runKM f ((2 ^ k) ^ 2) 0).toOuterMeasure {g | g ≠ f} ≤ ENNReal.ofReal (1 / 10) :=
  kmCode_learns_sparse (fourierSparsity_le_of_depth hf)

/-- **Exercise 3.37(a)** [ODonnell2014]. Exact learning of a junta. The learner
does not receive its relevant variables. -/
theorem kmCode_learns_junta {f : BooleanFunction n} {k : ℕ}
    (hf : ∃ J : Finset (Fin n), #J ≤ k ∧ DependsOn f (J : Set (Fin n))) :
    (runKM f ((2 ^ k) ^ 2) 0).toOuterMeasure {g | g ≠ f} ≤ ENNReal.ofReal (1 / 10) :=
  kmCode_learns_depth (complexity_le_of_junta hf)

end Cslib.MachineLearning.UniformLearning
