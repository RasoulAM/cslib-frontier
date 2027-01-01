/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product

import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ConditionalBool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.RealLog

/-!
# Oracle-Preserving Sampling-to-Distributional One-Way Puzzle Reduction

This module formalizes the probability-level, black-box reduction step from average-case
multiplicative approximation of output probabilities `D_θ(0^n)` to distributional inversion of the
prefix conditional puzzle `Samp_pref(D_θ) := ((θ, i, x_{<i}), x_i)`, as an intermediate step after
Khurana–Tomer [KhuranaTomer2025] using Hoeffding's inequality [Hoeffding1963]. Because the
reduction makes only non-adaptive black-box queries to the candidate inverter `A` and one call to
the hiding map `Hide`, it is oracle-preserving at the probability level; uniform complexity-class
wrappers (such as `QPT`/`BQP` runtime and efficiency certificates for `Hide` and the reduction) are
not formalized here and remain open under #12301.

## Main definitions

* `Cslib.Crypto.Quantum.Microcrypt.bitPrefix`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixDist`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixBitJoint`,
  `Cslib.Crypto.Quantum.Microcrypt.condBitDist`: length-`k` bitstring prefixes, prefix marginals,
  and exact next-bit conditional distributions via `PMF.conditionalSnd`.
* `Cslib.Crypto.Quantum.Microcrypt.SamplingFamily`,
  `Cslib.Crypto.Quantum.Microcrypt.KeyedPrefixPuzzle`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixPuzzleSampler`,
  `Cslib.Crypto.Quantum.Microcrypt.prefixInverterTVError`: keyed `n`-bit sampling distributions,
  prefix conditional puzzles `((θ, i, x_{<i}), x_i)`, and distributional inversion TV error.
* `Cslib.Crypto.Quantum.Microcrypt.IsMultApprox`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingSamplesPMF`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingEstimate`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingEstimator`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingSampleCount`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingPolySchedule`: black-box telescoping empirical
  probability estimator using `m` queries per coordinate and its explicit polynomial schedule.
* `Cslib.Crypto.Quantum.Microcrypt.zeroBits`,
  `Cslib.Crypto.Quantum.Microcrypt.AntiConcentrates`,
  `Cslib.Crypto.Quantum.Microcrypt.HasHiding`,
  `Cslib.Crypto.Quantum.Microcrypt.zeroProbApproximator`: probability-level anti-concentration,
  statistical hiding with probability preservation `D_{Hide θ x}(x) = D_θ(0^n)`, and the explicit
  oracle-preserving randomized approximator for `D_θ(0^n)`.
* `Cslib.Crypto.Quantum.Microcrypt.SamplingEnsemble`,
  `Cslib.Crypto.Quantum.Microcrypt.IsPrefixDistOWPuzzAgainst`,
  `Cslib.Crypto.Quantum.Microcrypt.ApproximatesZeroProbAt`: indexed asymptotic ensembles and
  distributional one-way puzzle / zero-probability approximation predicates.

## Main results

* `Cslib.Crypto.Quantum.Microcrypt.prod_condBitDist_eq`,
  `Cslib.Crypto.Quantum.Microcrypt.prod_condBitDist_toReal_eq`: exact telescoping chain-rule
  factorization `∏ i, Pr[x_i | x_{<i}] = D(x)` holding unconditionally (including on zero-mass
  prefixes).
* `Cslib.Crypto.Quantum.Microcrypt.small_conditional_avoidance`: exact bound
  `Pr_{x ~ D}[∃ i < n, Pr[x_i | x_{<i}] < δ / n] ≤ δ` for all `n ≥ 1` and `0 ≤ δ ≤ 1 / 2`.
* `Cslib.Crypto.Quantum.Microcrypt.sum_coord_dist_eq_mul_prefixInverterTVError`: exact expectation
  identity relating `prefixInverterTVError` to expected coordinatewise conditional TV distance.
* `Cslib.Crypto.Quantum.Microcrypt.telescopingSampleCount_le`,
  `Cslib.Crypto.Quantum.Microcrypt.telescopingSampleCount_le_polySchedule`: explicit polynomial
  upper bound `1 + 64 n^5 / (ε^2 δ^3)` and explicit natural-coefficient polynomial schedule
  `1 + C * (lam + 1)^(5 * d_n)` dominating `telescopingSampleCount`.
* `Cslib.Crypto.Quantum.Microcrypt.telescoping_mult_approx_of_distInverter`,
  `Cslib.Crypto.Quantum.Microcrypt.telescoping_mult_approx_of_distInverter_le`: probability-level
  black-box reduction step showing any prefix inverter with expected conditional TV error `ε_tv`
  yields a `(1 ± ε)` multiplicative estimator of `D_θ(x)` with explicit failure bound
  `δ + 8 n^3 ε_tv / (ε δ) + 2 n exp(-m ε^2 δ^2 / (32 n^4))` (and `≤ 3 δ` at canonical sample
  count `telescopingSampleCount n ε δ`) [KhuranaTomer2025, Hoeffding1963].
* `Cslib.Crypto.Quantum.Microcrypt.zeroProbApproximator_joint_success_ge`,
  `Cslib.Crypto.Quantum.Microcrypt.zeroProbApproximator_instance_fraction_ge`,
  `Cslib.Crypto.Quantum.Microcrypt.zeroProbApproximator_of_distInverter_le`: probability-level
  hiding + anti-concentration reduction step producing an explicit `(1 ± ε)` multiplicative
  approximator for `D_θ(0^n)` succeeding with probability `≥ 2 / 3` on a `≥ (2 / 3) c` fraction of
  instances `θ ~ F.prior` [KhuranaTomer2025].
* `Cslib.Crypto.Quantum.Microcrypt.zeroProbApproximator_infOften_of_not_distOWPuzz`,
  `Cslib.Crypto.Quantum.Microcrypt.isPrefixDistOWPuzz_of_zeroProbApproximator_fail`,
  `Cslib.Crypto.Quantum.Microcrypt.isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io`:
  probability-level asymptotic `i.o.`/`a.e.` black-box reduction steps with explicit TV-error
  exponent `3 * d_n + 1` and caller-supplied query schedule `m` dominating
  `telescopingSampleCount` (e.g. `telescopingPolySchedule C d_n`), both fixed before the inverter
  `A` [KhuranaTomer2025].

## References

* [D. Khurana, K. Tomer, *Founding Quantum Cryptography on Quantum Advantage, or, Towards
  Cryptography from #P-Hardness*][KhuranaTomer2025]
* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963]
-/

open Finset
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Quantum.Microcrypt

open Cslib Cslib.Probability

public section

/-! ### Section 1: Prefix Conditional Distributions and Exact Telescoping Chain Rule -/

/-- Length-`k` prefix of an `n`-bit string `x` for `k ≤ n`. -/
@[expose] def bitPrefix {n k : ℕ} (hk : k ≤ n) (x : BitString n) : BitString k :=
  fun j => x (Fin.castLE hk j)

/-- Marginal distribution of the length-`k` prefix of `x ~ D`. -/
@[expose] noncomputable def prefixDist {n : ℕ} (D : PMF (BitString n)) {k : ℕ} (hk : k ≤ n) :
    PMF (BitString k) :=
  D.map (bitPrefix hk)

/-- Joint distribution of `(x_{<i}, x_i)` for `x ~ D` and coordinate `i : Fin n`. -/
@[expose] noncomputable def prefixBitJoint {n : ℕ} (D : PMF (BitString n)) (i : Fin n) :
    PMF (BitString i.val × Bool) :=
  D.map fun x => (bitPrefix i.isLt.le x, x i)

/-- Exact conditional distribution of the `i`-th bit `x_i` given prefix `pref = x_{<i}`,
defined via `PMF.conditionalSnd` (defaulting to the marginal on zero-mass prefixes). -/
@[expose] noncomputable def condBitDist {n : ℕ} (D : PMF (BitString n)) (i : Fin n)
    (pref : BitString i.val) : PMF Bool :=
  PMF.conditionalSnd (prefixBitJoint D i) pref

private def splitLastEquiv (k : ℕ) : BitString (k + 1) ≃ BitString k × Bool where
  toFun y := (fun j => y j.castSucc, y (Fin.last k))
  invFun p j := Fin.lastCases p.2 p.1 j
  left_inv y := by
    funext j
    exact Fin.lastCases (by simp only [Fin.lastCases_last])
      (fun j' => by simp only [Fin.lastCases_castSucc]) j
  right_inv p := by
    rcases p with ⟨u, b⟩
    refine Prod.ext (funext fun j => ?_) ?_
    · simp only [Fin.lastCases_castSucc]
    · simp only [Fin.lastCases_last]

private theorem prefixBitJoint_map_fst {n : ℕ} (D : PMF (BitString n)) (i : Fin n) :
    (prefixBitJoint D i).map Prod.fst = prefixDist D i.isLt.le := by
  rw [prefixBitJoint, prefixDist, PMF.map_comp]
  rfl

private theorem prefixBitJoint_eq_prefixDist_succ {n : ℕ} (D : PMF (BitString n)) (i : Fin n)
    (x : BitString n) :
    prefixBitJoint D i (bitPrefix i.isLt.le x, x i) =
      prefixDist D (Nat.succ_le_of_lt i.isLt) (bitPrefix (Nat.succ_le_of_lt i.isLt) x) := by
  have hcomp :
      prefixBitJoint D i =
        (prefixDist D (Nat.succ_le_of_lt i.isLt)).map (splitLastEquiv i.val) := by
    rw [prefixBitJoint, prefixDist, PMF.map_comp]
    congr 1
  rw [hcomp]
  exact PMF.map_apply_eq_of_unique _ rfl fun _ _ h => (splitLastEquiv i.val).injective h

private theorem prefixDist_zero_apply {n : ℕ} (D : PMF (BitString n)) (u : BitString 0) :
    prefixDist D (Nat.zero_le n) u = 1 := by
  rw [prefixDist, PMF.map_apply, ← D.tsum_coe]
  refine tsum_congr fun x => ?_
  rw [Subsingleton.elim u (bitPrefix (Nat.zero_le n) x)]
  simp only [↓reduceIte]

private theorem prefixDist_self {n : ℕ} (D : PMF (BitString n)) :
    prefixDist D le_rfl = D := by
  have hid : bitPrefix (le_rfl : n ≤ n) = id := by
    funext x j
    rfl
  rw [prefixDist, hid, PMF.map_id]

private theorem prefixDist_succ_eq_mul_condBitDist {n : ℕ} (D : PMF (BitString n)) (i : Fin n)
    (x : BitString n) :
    prefixDist D (Nat.succ_le_of_lt i.isLt) (bitPrefix (Nat.succ_le_of_lt i.isLt) x) =
      prefixDist D i.isLt.le (bitPrefix i.isLt.le x) *
        condBitDist D i (bitPrefix i.isLt.le x) (x i) := by
  rw [← prefixBitJoint_eq_prefixDist_succ, ← prefixBitJoint_map_fst, condBitDist,
    PMF.marginal_mul_conditionalSnd]

private theorem prefixDist_eq_prod_condBitDist {n : ℕ} (D : PMF (BitString n)) (x : BitString n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      prefixDist D hk (bitPrefix hk x) =
        ∏ j : Fin k,
          condBitDist D (Fin.castLE hk j) (bitPrefix (Nat.lt_of_lt_of_le j.isLt hk).le x)
            (x (Fin.castLE hk j))
  | 0, _ => by
      rw [prefixDist_zero_apply, Fin.prod_univ_zero]
  | k + 1, hk => by
      rw [Fin.prod_univ_castSucc]
      have hih := prefixDist_eq_prod_condBitDist D x k (Nat.le_of_succ_le hk)
      have hstep := prefixDist_succ_eq_mul_condBitDist D ⟨k, hk⟩ x
      rw [hstep, hih]
      rfl

/-- **Exact telescoping chain-rule factorization (`ℝ≥0∞`):** for every distribution `D` and every
bitstring `x : BitString n` (including zero-probability strings), `D x` equals the product of its
prefix conditional bit probabilities. -/
theorem prod_condBitDist_eq {n : ℕ} (D : PMF (BitString n)) (x : BitString n) :
    (∏ i : Fin n, condBitDist D i (bitPrefix i.isLt.le x) (x i)) = D x := by
  have h := prefixDist_eq_prod_condBitDist D x n le_rfl
  have hbit : bitPrefix (le_rfl : n ≤ n) x = x := by
    funext j
    rfl
  rw [prefixDist_self, hbit] at h
  exact h.symm

/-- **Exact telescoping chain-rule factorization (`ℝ`):** for every distribution `D` and every
bitstring `x : BitString n`, `(D x).toReal` equals the product of its real-valued prefix
conditional bit probabilities. -/
theorem prod_condBitDist_toReal_eq {n : ℕ} (D : PMF (BitString n)) (x : BitString n) :
    (∏ i : Fin n, (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal) = (D x).toReal := by
  rw [← ENNReal.toReal_prod, prod_condBitDist_eq]

/-! ### Section 2: Small-Conditional Avoidance -/

/-- **Small-Conditional Avoidance:** for all `n ≥ 1`, `0 ≤ δ ≤ 1 / 2`, and every distribution
`D : PMF (BitString n)`, the probability that `x ~ D` hits any coordinate with conditional bit
probability `< δ / n` is at most `δ`. -/
theorem small_conditional_avoidance {n : ℕ} (hn : 0 < n) (D : PMF (BitString n))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    (D.toOuterMeasure
      {x | ∃ i : Fin n, (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal < δ / n}).toReal ≤
        δ := by
  have hset :
      {x : BitString n |
          ∃ i : Fin n, (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal < δ / n} =
        ⋃ i ∈ (Finset.univ : Finset (Fin n)),
          {x : BitString n | (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal < δ / n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ0 : 0 ≤ δ / (n : ℝ) := by positivity
  have hτ : δ / (n : ℝ) ≤ 1 / 2 := by
    calc δ / (n : ℝ) ≤ δ / 1 := div_le_div_of_nonneg_left hδ0 zero_lt_one hn1
      _ = δ := div_one δ
      _ ≤ 1 / 2 := hδ
  rw [hset]
  calc (D.toOuterMeasure _).toReal
      ≤ ∑ i : Fin n,
          (D.toOuterMeasure
            {x | (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal < δ / n}).toReal :=
        PMF.toOuterMeasure_toReal_biUnion_finset_le D Finset.univ _
    _ ≤ ∑ _i : Fin n, δ / (n : ℝ) := Finset.sum_le_sum fun i _ => by
        have h := PMF.small_conditionalSnd_bool_le (prefixBitJoint D i) hτ0 hτ
        have heq : (prefixBitJoint D i).toOuterMeasure
            {pa | (PMF.conditionalSnd (prefixBitJoint D i) pa.1 pa.2).toReal < δ / n} =
            D.toOuterMeasure
              {x | (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal < δ / n} := by
          conv_lhs => rw [prefixBitJoint, PMF.toOuterMeasure_map_apply]
          rfl
        rwa [heq] at h
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]

/-! ### Section 3: Keyed Sampling Families, Prefix Puzzles, and Distributional Inverters -/

/-- A keyed family of `n`-bit sampling distributions `D_θ` together with a prior distribution
`prior` over instance keys `θ : Θ`. -/
structure SamplingFamily (Θ : Type*) (n : ℕ) where
  /-- Prior distribution over instance keys `θ`. -/
  prior : PMF Θ
  /-- Target `n`-bit output distribution `D_θ` for instance `θ`. -/
  sample : Θ → PMF (BitString n)

/-- A keyed prefix conditional puzzle `(θ, i, x_{<i})` for a `SamplingFamily Θ n`. -/
structure KeyedPrefixPuzzle (Θ : Type*) (n : ℕ) where
  /-- Instance key `θ`. -/
  key : Θ
  /-- Coordinate index `i < n` of the target bit. -/
  idx : Fin n
  /-- Observed prefix `x_{<i}` of length `idx.val`. -/
  pref : BitString idx.val
  deriving DecidableEq

instance instFintypeKeyedPrefixPuzzle {Θ : Type*} [Fintype Θ] {n : ℕ} :
    Fintype (KeyedPrefixPuzzle Θ n) :=
  Fintype.ofEquiv (Θ × Σ i : Fin n, BitString i.val)
    { toFun := fun ⟨θ, ⟨i, pref⟩⟩ => ⟨θ, i, pref⟩
      invFun := fun p => (p.key, ⟨p.idx, p.pref⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Prefix conditional puzzle sampler `Samp_pref(F)`: sample `θ ~ F.prior`, `x ~ F.sample θ`, and
uniform `i ~ Fin n`, and output puzzle `⟨θ, i, x_{<i}⟩` paired with answer bit `x i`. -/
@[expose] noncomputable def prefixPuzzleSampler {Θ : Type*} {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) : PMF (KeyedPrefixPuzzle Θ n × Bool) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  F.prior.bind fun θ =>
    (F.sample θ).bind fun x =>
      (PMF.uniformOfFintype (Fin n)).map fun i =>
        (⟨θ, i, bitPrefix i.isLt.le x⟩, x i)

/-- Expected conditional total variation (statistical) distance between the true conditional bit
law of `prefixPuzzleSampler F hn` and a distributional inverter `A : KeyedPrefixPuzzle Θ n → PMF
Bool`, defined as the joint statistical distance between `(puzz, ans)` and `(puzz, A puzz)`. -/
@[expose] noncomputable def prefixInverterTVError {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) (A : KeyedPrefixPuzzle Θ n → PMF Bool) : ℝ :=
  dist (prefixPuzzleSampler F hn)
    (((prefixPuzzleSampler F hn).map Prod.fst).bind fun p => (A p).map (p, ·))

private theorem prefixPuzzleSampler_apply {Θ : Type*} {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) (p : KeyedPrefixPuzzle Θ n) (b : Bool) :
    prefixPuzzleSampler F hn (p, b) =
      (F.prior p.key * (n : ℝ≥0∞)⁻¹) * prefixBitJoint (F.sample p.key) p.idx (p.pref, b) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases p with ⟨θ, i, u⟩
  rw [prefixPuzzleSampler, PMF.bind_apply_eq_of_unique F.prior (a₀ := θ) fun θ' _ hθ' =>
    PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun _ _ =>
      PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ heq =>
        hθ' (KeyedPrefixPuzzle.mk.inj (Prod.mk.inj heq).1).1]
  rw [PMF.bind_apply, prefixBitJoint, PMF.map_apply, mul_assoc]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases h : u = bitPrefix i.isLt.le x ∧ b = x i
  · rcases h with ⟨rfl, rfl⟩
    rw [PMF.map_apply_eq_of_unique _ (a₀ := i) rfl fun _ _ heq =>
      (KeyedPrefixPuzzle.mk.inj (Prod.mk.inj heq).1).2.1]
    simp [PMF.uniformOfFintype_apply, mul_comm]
  · rw [PMF.map_apply_eq_zero_of_forall_ne _ fun j _ heq => by
      have h1 := Prod.mk.inj heq
      have h2 := KeyedPrefixPuzzle.mk.inj h1.1
      rcases h2 with ⟨_, rfl, hu⟩
      exact h ⟨(eq_of_heq hu).symm, h1.2.symm⟩]
    have hne2 : (u, b) ≠ (bitPrefix i.isLt.le x, x i) := fun heq => h (Prod.mk.inj heq)
    simp [hne2]

private theorem condAnswer_prefixPuzzleSampler {Θ : Type*} {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) (p : KeyedPrefixPuzzle Θ n)
    (hp : p ∈ ((prefixPuzzleSampler F hn).map Prod.fst).support) :
    PMF.conditionalSnd (prefixPuzzleSampler F hn) p =
      condBitDist (F.sample p.key) p.idx p.pref :=
  PMF.conditionalSnd_eq_of_scaled_slices (prefixPuzzleSampler F hn)
    (prefixBitJoint (F.sample p.key) p.idx) p p.pref 1 (F.prior p.key * (n : ℝ≥0∞)⁻¹) hp
    one_ne_zero ENNReal.one_ne_top fun b => by
      rw [one_mul, prefixPuzzleSampler_apply]

private theorem dist_bool_apply (p q : PMF Bool) (b : Bool) :
    dist p q = |(p b).toReal - (q b).toReal| := by
  rw [PMF.dist_bool]
  cases b
  · have hp := PMF.toReal_true_add_toReal_false p
    have hq := PMF.toReal_true_add_toReal_false q
    rw [show (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) by linarith,
      abs_neg]
  · rfl

/-- Exact expectation identity relating `prefixInverterTVError` to the expected sum of coordinate
TV distances over `θ ~ F.prior` and `x ~ F.sample θ`. -/
theorem sum_coord_dist_eq_mul_prefixInverterTVError {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) (A : KeyedPrefixPuzzle Θ n → PMF Bool) :
    (∑ θ : Θ, (F.prior θ).toReal *
      ∑ x : BitString n, (F.sample θ x).toReal *
        ∑ i : Fin n,
          dist (condBitDist (F.sample θ) i (bitPrefix i.isLt.le x))
            (A ⟨θ, i, bitPrefix i.isLt.le x⟩)) =
      (n : ℝ) * prefixInverterTVError F hn A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htv : prefixInverterTVError F hn A =
      ∑ p : KeyedPrefixPuzzle Θ n,
        (((prefixPuzzleSampler F hn).map Prod.fst) p).toReal *
          dist (condBitDist (F.sample p.key) p.idx p.pref) (A p) := by
    rw [prefixInverterTVError]
    conv_lhs =>
      arg 1
      rw [← PMF.bind_conditionalSnd (prefixPuzzleSampler F hn)]
    rw [PMF.dist_bind_pair]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ ((prefixPuzzleSampler F hn).map Prod.fst).support
    · rw [condAnswer_prefixPuzzleSampler F hn p hp]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, ENNReal.toReal_zero, zero_mul, zero_mul]
  have hmap :
      (prefixPuzzleSampler F hn).map Prod.fst =
        F.prior.bind fun θ => (F.sample θ).bind fun x =>
          (PMF.uniformOfFintype (Fin n)).map fun i => (⟨θ, i, bitPrefix i.isLt.le x⟩ :
            KeyedPrefixPuzzle Θ n) := by
    simp only [prefixPuzzleSampler, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [htv, hmap]
  simp only [PMF.sum_bind_mul, PMF.sum_map_mul, PMF.uniformOfFintype_apply, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun i _ => ?_
  field_simp [hn0]

/-! ### Section 4: Telescoping Multiplicative Approximation -/

/-- `(1 ± ε)` multiplicative approximation predicate:
`(1 - ε) * target ≤ est ∧ est ≤ (1 + ε) * target`. -/
@[expose] def IsMultApprox (ε target est : ℝ) : Prop :=
  (1 - ε) * target ≤ est ∧ est ≤ (1 + ε) * target

/-- Product distribution of `n × m` independent black-box queries to `A` (`m` per coordinate)
on the prefixes of `x` under instance `θ`. -/
@[expose] noncomputable def telescopingSamplesPMF {Θ : Type*} {n : ℕ}
    (A : KeyedPrefixPuzzle Θ n → PMF Bool) (m : ℕ) (θ : Θ) (x : BitString n) :
    PMF (Fin n → Fin m → Bool) :=
  PMF.pi fun i : Fin n => PMF.pi fun _ : Fin m => A ⟨θ, i, bitPrefix i.isLt.le x⟩

/-- Empirical probability estimate for `D_θ(x)` from `m` samples per coordinate:
`∏ i : Fin n, (#{j : Fin m | ω i j = x i} / m)`. -/
@[expose] noncomputable def telescopingEstimate {n m : ℕ}
    (x : BitString n) (ω : Fin n → Fin m → Bool) : ℝ :=
  ∏ i : Fin n, (∑ j : Fin m, if ω i j = x i then (1 : ℝ) else 0) / (m : ℝ)

/-- Randomized black-box empirical estimator for `D_θ(x)` making `n * m` queries to `A`. -/
@[expose] noncomputable def telescopingEstimator {Θ : Type*} {n : ℕ}
    (A : KeyedPrefixPuzzle Θ n → PMF Bool) (m : ℕ) (θ : Θ) (x : BitString n) : PMF ℝ :=
  (telescopingSamplesPMF A m θ x).map (telescopingEstimate x)

/-- Canonical per-coordinate query count `max 1 ⌈32 n^4 log(2 n / δ) / (ε^2 δ^2)⌉₊` achieving
Hoeffding union-bound failure probability `≤ δ` across all `n` coordinates. -/
@[expose] noncomputable def telescopingSampleCount (n : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) / (ε ^ 2 * δ ^ 2)⌉₊

private theorem one_sub_div_pow_ge {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (1 - ε / (4 * (n : ℝ))) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hneg : -2 ≤ -(ε / (4 * (n : ℝ))) := by
    have hle : ε / (4 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hbern := one_add_mul_le_pow hneg n
  have hmul : (n : ℝ) * (-(ε / (4 * (n : ℝ)))) = -(ε / 4) := by field_simp [hn0]
  simp_rw [sub_eq_add_neg]
  linarith

private theorem one_add_div_pow_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + ε / (4 * (n : ℝ))) ^ n ≤ 1 + ε := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp1 : (1 + ε / (4 * (n : ℝ))) ^ n ≤ Real.exp (ε / 4) := by
    calc (1 + ε / (4 * (n : ℝ))) ^ n
        ≤ (Real.exp (ε / (4 * (n : ℝ)))) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          linarith [Real.add_one_le_exp (ε / (4 * (n : ℝ)))]
      _ = Real.exp ((n : ℝ) * (ε / (4 * (n : ℝ)))) :=
          (Real.exp_natCast_mul n (ε / (4 * (n : ℝ)))).symm
      _ = Real.exp (ε / 4) := by
          congr 1
          field_simp [hn0]
  have hneg : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by linarith [Real.add_one_le_exp (-(ε / 4))]
  have hmul : (1 - ε / 4) * Real.exp (ε / 4) ≤ 1 := by
    have : 0 < 1 - ε / 4 := by linarith
    real_log [hneg]
  have hexp2 : Real.exp (ε / 4) ≤ 1 + ε / 2 := by nlinarith
  linarith

/-- Explicit polynomial upper bound on `telescopingSampleCount n ε δ` (via `log t ≤ t`),
bounding per-coordinate queries by `1 + 64 n^5 / (ε^2 δ^3)`. -/
theorem telescopingSampleCount_le {n : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    (telescopingSampleCount n ε δ : ℝ) ≤ 1 + 64 * (n : ℝ) ^ 5 / (ε ^ 2 * δ ^ 3) := by
  rw [telescopingSampleCount]
  have hval_pos : 0 < 2 * (n : ℝ) / δ := by positivity
  have hlog : Real.log (2 * (n : ℝ) / δ) ≤ 2 * (n : ℝ) / δ := by
    linarith [Real.log_le_sub_one_of_pos hval_pos]
  have hreal : 32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) / (ε ^ 2 * δ ^ 2) ≤
      64 * (n : ℝ) ^ 5 / (ε ^ 2 * δ ^ 3) := by
    have hmul : 32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) ≤
        32 * (n : ℝ) ^ 4 * (2 * (n : ℝ) / δ) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ ε ^ 2 * δ ^ 2)
    refine hdiv.trans_eq ?_
    have hδne : δ ≠ 0 := hδ0.ne'
    have hεne : ε ≠ 0 := hε0.ne'
    field_simp [hδne, hεne]
    ring
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith [show (0 : ℝ) ≤ 64 * (n : ℝ) ^ 5 / (ε ^ 2 * δ ^ 3) by positivity]) ?_
  by_cases h0 : 0 ≤ 32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) / (ε ^ 2 * δ ^ 2)
  · have hceil := Nat.ceil_lt_add_one h0
    linarith
  · have hcz : ⌈32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) / (ε ^ 2 * δ ^ 2)⌉₊ = 0 :=
      Nat.ceil_eq_zero.mpr (le_of_not_ge h0)
    rw [hcz, Nat.cast_zero]
    positivity

/-- Explicit natural-coefficient polynomial per-coordinate query schedule
`1 + C * (lam + 1) ^ (5 * d_n)` (strictly positive for every `lam`), providing a uniform
computable schedule once the single constant `C : ℕ` is fixed. -/
abbrev telescopingPolySchedule (C d_n lam : ℕ) : ℕ :=
  1 + C * (lam + 1) ^ (5 * d_n)

/-- For any constant `C : ℕ` with `64 / (ε ^ 2 * δ ^ 3) ≤ C` and any `0 < n ≤ (lam + 1) ^ d_n`,
the explicit polynomial schedule `telescopingPolySchedule C d_n lam` dominates
`telescopingSampleCount n ε δ` (and is strictly positive). -/
theorem telescopingSampleCount_le_polySchedule {n d_n C lam : ℕ} (hn : 0 < n)
    (hout : n ≤ (lam + 1) ^ d_n) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hC : 64 / (ε ^ 2 * δ ^ 3) ≤ (C : ℝ)) :
    telescopingSampleCount n ε δ ≤ telescopingPolySchedule C d_n lam := by
  have hle := telescopingSampleCount_le hn hε0 hδ0
  have hcast : (n : ℝ) ≤ (lam + 1 : ℝ) ^ d_n := by exact_mod_cast hout
  have hpow : (n : ℝ) ^ 5 ≤ (lam + 1 : ℝ) ^ (5 * d_n) := by
    rw [mul_comm 5 d_n, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) hcast 5
  have hmul : 64 * (n : ℝ) ^ 5 / (ε ^ 2 * δ ^ 3) ≤ (C : ℝ) * (lam + 1 : ℝ) ^ (5 * d_n) := by
    rw [mul_div_right_comm]
    exact mul_le_mul hC hpow (by positivity) (Nat.cast_nonneg C)
  exact_mod_cast (by
    push_cast [telescopingPolySchedule]
    linarith : (telescopingSampleCount n ε δ : ℝ) ≤ (telescopingPolySchedule C d_n lam : ℝ))

private theorem telescopingEstimate_isMultApprox_of_good {Θ : Type*} {n m : ℕ} (hn : 0 < n)
    (D : PMF (BitString n)) (A : KeyedPrefixPuzzle Θ n → PMF Bool) (θ : Θ) (x : BitString n)
    (ω : Fin n → Fin m → Bool) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hfloor : ∀ i : Fin n, δ / (n : ℝ) ≤ (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal)
    (hinv : ∀ i : Fin n,
      dist (condBitDist D i (bitPrefix i.isLt.le x)) (A ⟨θ, i, bitPrefix i.isLt.le x⟩) ≤
        ε * δ / (8 * (n : ℝ) ^ 2))
    (hsamp : ∀ i : Fin n,
      |(∑ j : Fin m, if ω i j = x i then (1 : ℝ) else 0) / (m : ℝ) -
        (A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal| ≤ ε * δ / (8 * (n : ℝ) ^ 2)) :
    IsMultApprox ε (D x).toReal (telescopingEstimate x ω) := by
  set p : Fin n → ℝ := fun i => (condBitDist D i (bitPrefix i.isLt.le x) (x i)).toReal
  set phat : Fin n → ℝ := fun i => (∑ j : Fin m, if ω i j = x i then (1 : ℝ) else 0) / (m : ℝ)
  have hη : 0 ≤ 1 - ε / (4 * (n : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : ε / (4 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hcoord : ∀ i : Fin n,
      (1 - ε / (4 * (n : ℝ))) * p i ≤ phat i ∧ phat i ≤ (1 + ε / (4 * (n : ℝ))) * p i := by
    intro i
    have hq := dist_bool_apply (condBitDist D i (bitPrefix i.isLt.le x))
      (A ⟨θ, i, bitPrefix i.isLt.le x⟩) (x i)
    have htri : |phat i - p i| ≤
        |phat i - (A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal| +
          |p i - (A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal| := by
      rw [abs_sub_comm (p i)]
      exact abs_sub_le (phat i) ((A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal) (p i)
    have h1 : |phat i - (A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal| ≤
        ε * δ / (8 * (n : ℝ) ^ 2) := hsamp i
    have h2 : |p i - (A ⟨θ, i, bitPrefix i.isLt.le x⟩ (x i)).toReal| ≤
        ε * δ / (8 * (n : ℝ) ^ 2) := by
      rw [← hq]
      exact hinv i
    have hadd : ε * δ / (8 * (n : ℝ) ^ 2) + ε * δ / (8 * (n : ℝ) ^ 2) =
        ε * δ / (4 * (n : ℝ) ^ 2) := by ring
    have hmul : ε * δ / (4 * (n : ℝ) ^ 2) = (ε / (4 * (n : ℝ))) * (δ / (n : ℝ)) := by ring
    have hfl : (ε / (4 * (n : ℝ))) * (δ / (n : ℝ)) ≤ (ε / (4 * (n : ℝ))) * p i :=
      mul_le_mul_of_nonneg_left (hfloor i) (by positivity : 0 ≤ ε / (4 * (n : ℝ)))
    have hdiff : |phat i - p i| ≤ (ε / (4 * (n : ℝ))) * p i := by linarith
    rcases abs_sub_le_iff.mp hdiff with ⟨hu, hl⟩
    exact ⟨by linarith, by linarith⟩
  have hlo : (1 - ε / (4 * (n : ℝ))) ^ n * (∏ i : Fin n, p i) ≤ ∏ i : Fin n, phat i := by
    have hc : (1 - ε / (4 * (n : ℝ))) ^ n = ∏ _i : Fin n, (1 - ε / (4 * (n : ℝ))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg hη ENNReal.toReal_nonneg)
      fun i _ => (hcoord i).1
  have hhi : (∏ i : Fin n, phat i) ≤ (1 + ε / (4 * (n : ℝ))) ^ n * (∏ i : Fin n, p i) := by
    have hc : (1 + ε / (4 * (n : ℝ))) ^ n = ∏ _i : Fin n, (1 + ε / (4 * (n : ℝ))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun i _ => le_trans (mul_nonneg hη ENNReal.toReal_nonneg) (hcoord i).1)
      fun i _ => (hcoord i).2
  have hprod : ∏ i : Fin n, p i = (D x).toReal := prod_condBitDist_toReal_eq D x
  rw [hprod] at hlo hhi
  exact ⟨(mul_le_mul_of_nonneg_right (one_sub_div_pow_ge hn hε0.le hε1) ENNReal.toReal_nonneg).trans
      hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (one_add_div_pow_le hn hε0.le hε1)
      ENNReal.toReal_nonneg)⟩

private theorem markov_coord_dist_sum {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (hn : 0 < n) (A : KeyedPrefixPuzzle Θ n → PMF Bool)
    {τ : ℝ} (hτ : 0 < τ) :
    ((F.prior.bind fun θ => (F.sample θ).map fun x => (θ, x)).toOuterMeasure
      {p | τ ≤ ∑ i : Fin n,
        dist (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2))
          (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩)}).toReal ≤
      (n : ℝ) * prefixInverterTVError F hn A / τ := by
  let joint := F.prior.bind fun θ => (F.sample θ).map fun x => (θ, x)
  let err : Θ × BitString n → ℝ := fun p =>
    ∑ i : Fin n, dist (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2))
      (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩)
  have herr_nn : ∀ p, 0 ≤ err p := fun p =>
    Finset.sum_nonneg fun i _ => dist_nonneg
  have hmul : τ * (joint.toOuterMeasure {p | τ ≤ err p}).toReal ≤
      ∑ p : Θ × BitString n, (joint p).toReal * err p := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : τ ≤ err p
    · simp only [Set.mem_ofPred_eq, hp, ↓reduceIte]
      rw [mul_comm τ]
      exact mul_le_mul_of_nonneg_left hp ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hp, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (herr_nn p)
  have hexp : (∑ p : Θ × BitString n, (joint p).toReal * err p) =
      (n : ℝ) * prefixInverterTVError F hn A := by
    simp only [joint, PMF.sum_bind_mul, PMF.sum_map_mul]
    exact sum_coord_dist_eq_mul_prefixInverterTVError F hn A
  rw [hexp] at hmul
  exact (le_div_iff₀ hτ).mpr (by linarith)

private theorem telescoping_good_point_failure {Θ : Type*} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (F : SamplingFamily Θ n) (A : KeyedPrefixPuzzle Θ n → PMF Bool)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (p : Θ × BitString n)
    (hnotSmall : ¬ ∃ i : Fin n,
      (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2) (p.2 i)).toReal < δ / (n : ℝ))
    (hnotInv : ¬ ε * δ / (8 * (n : ℝ) ^ 2) ≤
      ∑ i : Fin n, dist (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2))
        (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩)) :
    (((telescopingEstimator A m p.1 p.2).map fun est => (p.1, p.2, est)).toOuterMeasure
      {t | let (θ, x, est) := t; ¬ IsMultApprox ε (F.sample θ x).toReal est}).toReal ≤
      2 * (n : ℝ) * Real.exp (-2 * (m : ℝ) * (ε * δ / (8 * (n : ℝ) ^ 2)) ^ 2) := by
  let γ : ℝ := ε * δ / (8 * (n : ℝ) ^ 2)
  rw [telescopingEstimator, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hhoeff :
      ((telescopingSamplesPMF A m p.1 p.2).toOuterMeasure
        {ω | ∃ i : Fin n, γ ≤
          |(∑ j : Fin m, if ω i j = p.2 i then (1 : ℝ) else 0) / (m : ℝ) -
            (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩ (p.2 i)).toReal|}).toReal ≤
        2 * (n : ℝ) * Real.exp (-2 * (m : ℝ) * γ ^ 2) := by
    simpa only [telescopingSamplesPMF, Fintype.card_fin] using
      PMF.pi_iid_freq_hoeffding_union hm (fun i : Fin n => A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩)
        (fun i => p.2 i) (by positivity : 0 ≤ γ)
  refine (PMF.toOuterMeasure_toReal_mono _ fun ω hω => ?_).trans hhoeff
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hgood
  have hfloor : ∀ i : Fin n,
      δ / (n : ℝ) ≤ (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2) (p.2 i)).toReal := by
    intro i
    by_contra hlt
    exact hnotSmall ⟨i, lt_of_not_ge hlt⟩
  have hinv : ∀ i : Fin n,
      dist (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2))
        (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩) ≤ γ := fun i =>
    le_trans (Finset.single_le_sum (f := fun j =>
      dist (condBitDist (F.sample p.1) j (bitPrefix j.isLt.le p.2))
        (A ⟨p.1, j, bitPrefix j.isLt.le p.2⟩)) (fun _ _ => dist_nonneg) (Finset.mem_univ i))
      (lt_of_not_ge hnotInv).le
  exact hω (telescopingEstimate_isMultApprox_of_good hn (F.sample p.1) A p.1 p.2 ω
    hε0 hε1 hfloor hinv fun i => (hgood i).le)

/-- Probability-level black-box reduction step (after [KhuranaTomer2025] via [Hoeffding1963];
not a complexity-class runtime theorem): for any keyed sampling family `F`, any black-box prefix
inverter `A`, `n ≥ 1`, `m > 0` queries per coordinate, `0 < ε ≤ 1`, and `0 < δ ≤ 1 / 2`, the
empirical telescoping estimator `telescopingEstimator A m θ x` fails to produce a `(1 ± ε)`
multiplicative approximation to `D_θ(x)` on `(θ ~ F.prior, x ~ F.sample θ)` with probability at
most `δ + 8 n^3 · prefixInverterTVError F hn A / (ε δ) + 2 n exp(-m ε^2 δ^2 / (32 n^4))`. -/
theorem telescoping_mult_approx_of_distInverter {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (F : SamplingFamily Θ n) (A : KeyedPrefixPuzzle Θ n → PMF Bool)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ((F.prior.bind fun θ => (F.sample θ).bind fun x =>
        (telescopingEstimator A m θ x).map fun est => (θ, x, est)).toOuterMeasure
      {t | let (θ, x, est) := t; ¬ IsMultApprox ε (F.sample θ x).toReal est}).toReal ≤
        δ + 8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ) +
          2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ ^ 2) / (32 * (n : ℝ) ^ 4)) := by
  let γ : ℝ := ε * δ / (8 * (n : ℝ) ^ 2)
  have hγ_pos : 0 < γ := by positivity
  let joint : PMF (Θ × BitString n) := F.prior.bind fun θ => (F.sample θ).map fun x => (θ, x)
  let badSmall : Set (Θ × BitString n) :=
    {p | ∃ i : Fin n, (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2) (p.2 i)).toReal <
      δ / (n : ℝ)}
  let badInv : Set (Θ × BitString n) :=
    {p | γ ≤ ∑ i : Fin n, dist (condBitDist (F.sample p.1) i (bitPrefix i.isLt.le p.2))
      (A ⟨p.1, i, bitPrefix i.isLt.le p.2⟩)}
  have hlaw :
      (F.prior.bind fun θ => (F.sample θ).bind fun x =>
        (telescopingEstimator A m θ x).map fun est => (θ, x, est)) =
      joint.bind fun p => (telescopingEstimator A m p.1 p.2).map fun est => (p.1, p.2, est) := by
    simp only [joint, pmf_norm]
  rw [hlaw]
  have hfail := PMF.toOuterMeasure_bind_failure_toReal_le joint
    (fun p => (telescopingEstimator A m p.1 p.2).map fun est => (p.1, p.2, est))
    (badSmall ∪ badInv)ᶜ {t | let (θ, x, est) := t; ¬ IsMultApprox ε (F.sample θ x).toReal est}
    (by positivity)
    fun p _ hpre => telescoping_good_point_failure hn hm F A hε0 hε1 hδ0 p
      (fun h => hpre (Or.inl h)) (fun h => hpre (Or.inr h))
  have hsmall : (joint.toOuterMeasure badSmall).toReal ≤ δ := by
    simp only [joint, PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply]
    calc ∑ θ : Θ, (F.prior θ).toReal * ((F.sample θ).toOuterMeasure _).toReal
        ≤ ∑ θ : Θ, (F.prior θ).toReal * δ :=
          Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (small_conditional_avoidance hn (F.sample θ) hδ0.le hδ1)
              ENNReal.toReal_nonneg
      _ = δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hinv_bd : (joint.toOuterMeasure badInv).toReal ≤
      8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ) := by
    refine (markov_coord_dist_sum F hn A hγ_pos).trans_eq ?_
    have hεne : ε ≠ 0 := hε0.ne'
    have hδne : δ ≠ 0 := hδ0.ne'
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [γ]
    field_simp [hεne, hδne, hnne]
  have hpre_c : (joint.toOuterMeasure (badSmall ∪ badInv)ᶜᶜ).toReal ≤
      (joint.toOuterMeasure badSmall).toReal + (joint.toOuterMeasure badInv).toReal := by
    rw [compl_compl]
    exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le badSmall badInv)
      (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  have hexp_eq : -2 * (m : ℝ) * γ ^ 2 = -((m : ℝ) * ε ^ 2 * δ ^ 2) / (32 * (n : ℝ) ^ 4) := by
    have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [γ]
    field_simp [hnne]
    ring
  rw [hexp_eq] at hfail
  linarith

private theorem telescoping_hoeffding_term_le {n m : ℕ} (hn : 0 < n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hm : telescopingSampleCount n ε δ ≤ m) :
    2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ ^ 2) / (32 * (n : ℝ) ^ 4)) ≤ δ := by
  have hle : 32 * (n : ℝ) ^ 4 * Real.log (2 * (n : ℝ) / δ) / (ε ^ 2 * δ ^ 2) ≤ (m : ℝ) := by
    have hcast : (telescopingSampleCount n ε δ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    rw [telescopingSampleCount, Nat.cast_max] at hcast
    exact ((Nat.le_ceil _).trans (le_max_right _ _)).trans hcast
  have hpos1 : 0 < ε ^ 2 * δ ^ 2 := by positivity
  have hpos2 : 0 < 32 * (n : ℝ) ^ 4 := by positivity
  have hexp_arg : Real.log (2 * (n : ℝ) / δ) ≤
      (m : ℝ) * ε ^ 2 * δ ^ 2 / (32 * (n : ℝ) ^ 4) := by
    have h1 := (div_le_iff₀ hpos1).mp hle
    rw [le_div_iff₀ hpos2]
    linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  real_log [hexp_arg]

private theorem tv_term_le_of_le {n : ℕ} (hn : 0 < n) {ε δ tv : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (htv : tv ≤ ε * δ ^ 2 / (8 * (n : ℝ) ^ 3)) :
    8 * (n : ℝ) ^ 3 * tv / (ε * δ) ≤ δ := by
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_left htv (by positivity : 0 ≤ 8 * (n : ℝ) ^ 3)
  refine hmul.trans_eq ?_
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hnne]

/-- Probability-level black-box reduction step (canonical sample-count specialization of
`telescoping_mult_approx_of_distInverter`, after [KhuranaTomer2025]): using
`telescopingSampleCount n ε δ` queries per coordinate, any prefix inverter `A` with
`prefixInverterTVError F hn A ≤ ε δ^2 / (8 n^3)` yields a `(1 ± ε)` multiplicative estimator of
`D_θ(x)` with total failure probability `≤ 3 δ`. -/
theorem telescoping_mult_approx_of_distInverter_le {Θ : Type*} [Fintype Θ] {n : ℕ}
    (hn : 0 < n) (F : SamplingFamily Θ n) (A : KeyedPrefixPuzzle Θ n → PMF Bool)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (htv : prefixInverterTVError F hn A ≤ ε * δ ^ 2 / (8 * (n : ℝ) ^ 3)) :
    ((F.prior.bind fun θ => (F.sample θ).bind fun x =>
        (telescopingEstimator A (telescopingSampleCount n ε δ) θ x).map fun est =>
          (θ, x, est)).toOuterMeasure
      {t | let (θ, x, est) := t; ¬ IsMultApprox ε (F.sample θ x).toReal est}).toReal ≤
        3 * δ := by
  have hmain := telescoping_mult_approx_of_distInverter (m := telescopingSampleCount n ε δ) hn
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) F A hε0 hε1 hδ0 hδ1
  have htv_bd := tv_term_le_of_le hn hε0 hδ0 htv
  have hhoeff := telescoping_hoeffding_term_le hn hε0 hδ0 le_rfl
  linarith

/-! ### Section 5: Hiding + Anti-Concentration → `D_θ(0^n)` Multiplicative Approximator -/

/-- The all-zero `n`-bit string `0^n`. -/
@[expose] def zeroBits (n : ℕ) : BitString n :=
  fun _ => false

/-- `(α, c)`-anti-concentration of a sampling family `F` at `0^n`: under `θ ~ F.prior`,
`Pr[D_θ(0^n) ≥ α / 2^n] ≥ c`. -/
@[expose] def AntiConcentrates {Θ : Type*} {n : ℕ} (F : SamplingFamily Θ n) (α c : ℝ) : Prop :=
  c ≤ (F.prior.toOuterMeasure {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal}).toReal

/-- Statistical hiding for a sampling family `F` under an explicit hiding map
`Hide : Θ → BitString n → Θ` with statistical error `δ_hide`:
1. `prob_eq`: `D_{Hide θ x}(x) = D_θ(0^n)` for every `(θ, x)`;
2. `dist_le`: `(Hide θ x, x)` has statistical distance at most `δ_hide` from an independent pair
   `(θ', x)` with `θ' ~ F.prior` and `x ~ Uniform(BitString n)`. -/
structure HasHiding {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (Hide : Θ → BitString n → Θ) (δ_hide : ℝ) : Prop where
  /-- Probability preservation: `D_{Hide θ x}(x) = D_θ(0^n)`. -/
  prob_eq : ∀ (θ : Θ) (x : BitString n), F.sample (Hide θ x) x = F.sample θ (zeroBits n)
  /-- Statistical hiding: `(Hide θ x, x)` is `δ_hide`-close to `(θ', x)` in TV distance. -/
  dist_le :
    dist (F.prior.bind fun θ => (PMF.uniformOfFintype (BitString n)).map fun x => (Hide θ x, x))
      (F.prior.bind fun θ' => (PMF.uniformOfFintype (BitString n)).map fun x => (θ', x)) ≤
        δ_hide

/-- Oracle-preserving randomized approximator for `D_{θ'}(0^n)`: draw a uniform mask
`x ~ BitString n`, hide `θ'` via `Hide θ' x`, and run `telescopingEstimator A m (Hide θ' x) x`
(making `n * m` non-adaptive queries to `A`). -/
@[expose] noncomputable def zeroProbApproximator {Θ : Type*} {n : ℕ}
    (Hide : Θ → BitString n → Θ) (A : KeyedPrefixPuzzle Θ n → PMF Bool) (m : ℕ)
    (θ' : Θ) : PMF ℝ :=
  (PMF.uniformOfFintype (BitString n)).bind fun x =>
    telescopingEstimator A m (Hide θ' x) x

/-- Per-instance approximation guarantee: on at least a `frac` fraction of `θ ~ F.prior`,
`Approx θ` outputs a `(1 ± ε)` multiplicative approximation to `D_θ(0^n)` with probability at
least `1 - β`. -/
@[expose] def ApproximatesZeroProbAt {Θ : Type*} {n : ℕ} (F : SamplingFamily Θ n)
    (Approx : Θ → PMF ℝ) (ε β frac : ℝ) : Prop :=
  frac ≤ (F.prior.toOuterMeasure
    {θ | 1 - β ≤ ((Approx θ).toOuterMeasure
      {est | IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}).toReal}).toReal

private theorem uniform_ac_change_of_measure {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (badEst : Θ × BitString n → ℝ) {α η : ℝ}
    (hα : 0 < α) (hnn : ∀ p, 0 ≤ badEst p)
    (hest :
      (∑ θ : Θ, (F.prior θ).toReal * ∑ x : BitString n, (F.sample θ x).toReal * badEst (θ, x)) ≤
        η) :
    (∑ p : Θ × BitString n,
      ((F.prior.bind fun θ => (PMF.uniformOfFintype (BitString n)).map fun x => (θ, x)) p).toReal *
        (if α / (2 ^ n : ℝ) ≤ (F.sample p.1 p.2).toReal then badEst p else 0)) ≤ η / α := by
  simp only [PMF.sum_bind_mul, PMF.sum_map_mul, PMF.uniformOfFintype_apply,
    Cslib.BitString.card, ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat]
  have hstep : ∀ θ : Θ,
      (∑ x : BitString n,
        ((2 : ℝ) ^ n)⁻¹ *
          (if α / (2 ^ n : ℝ) ≤ (F.sample θ x).toReal then badEst (θ, x) else 0)) ≤
        α⁻¹ * ∑ x : BitString n, (F.sample θ x).toReal * badEst (θ, x) := by
    intro θ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hge
    · have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ α⁻¹ * (F.sample θ x).toReal := by
        rw [← div_eq_inv_mul, le_div_iff₀ hα]
        have hmul : ((2 : ℝ) ^ n)⁻¹ * α = α / (2 ^ n : ℝ) := by ring
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hinv (hnn (θ, x))
    · rw [mul_zero]
      exact mul_nonneg (inv_nonneg.mpr hα.le) (mul_nonneg ENNReal.toReal_nonneg (hnn (θ, x)))
  calc ∑ θ : Θ, (F.prior θ).toReal *
          ∑ x : BitString n, ((2 : ℝ) ^ n)⁻¹ *
            (if α / (2 ^ n : ℝ) ≤ (F.sample θ x).toReal then badEst (θ, x) else 0)
      ≤ ∑ θ : Θ, (F.prior θ).toReal *
          (α⁻¹ * ∑ x : BitString n, (F.sample θ x).toReal * badEst (θ, x)) :=
        Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hstep θ) ENNReal.toReal_nonneg
    _ = α⁻¹ * ∑ θ : Θ, (F.prior θ).toReal *
          ∑ x : BitString n, (F.sample θ x).toReal * badEst (θ, x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => by ring
    _ ≤ α⁻¹ * η := mul_le_mul_of_nonneg_left hest (inv_nonneg.mpr hα.le)
    _ = η / α := by rw [div_eq_inv_mul]

private theorem ac_fail_expect_le_of_hiding {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (Hide : Θ → BitString n → Θ)
    (Est : Θ → BitString n → PMF ℝ) {α δ_hide ε η : ℝ}
    (hα : 0 < α) (hhide : HasHiding F Hide δ_hide)
    (hest :
      ((F.prior.bind fun θ => (F.sample θ).bind fun x =>
          (Est θ x).map fun est => (θ, x, est)).toOuterMeasure
        {t | let (θ, x, est) := t; ¬ IsMultApprox ε (F.sample θ x).toReal est}).toReal ≤ η) :
    (∑ θ' : Θ, (F.prior θ').toReal *
      (if α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal then
        (((PMF.uniformOfFintype (BitString n)).bind fun x => Est (Hide θ' x) x).toOuterMeasure
          {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal
      else 0)) ≤ η / α + δ_hide := by
  let badEst : Θ × BitString n → ℝ := fun p =>
    ((Est p.1 p.2).toOuterMeasure {est | ¬ IsMultApprox ε (F.sample p.1 p.2).toReal est}).toReal
  let score : Θ × BitString n → ℝ := fun p =>
    if α / (2 ^ n : ℝ) ≤ (F.sample p.1 p.2).toReal then badEst p else 0
  let pHide : PMF (Θ × BitString n) :=
    F.prior.bind fun θ' => (PMF.uniformOfFintype (BitString n)).map fun x => (Hide θ' x, x)
  let pIndep : PMF (Θ × BitString n) :=
    F.prior.bind fun θ => (PMF.uniformOfFintype (BitString n)).map fun x => (θ, x)
  have hlhs :
      (∑ θ' : Θ, (F.prior θ').toReal *
        (if α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal then
          (((PMF.uniformOfFintype (BitString n)).bind fun x => Est (Hide θ' x) x).toOuterMeasure
            {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal
        else 0)) = ∑ p : Θ × BitString n, (pHide p).toReal * score p := by
    simp only [pHide, PMF.sum_bind_mul, PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    congr 1
    by_cases hac : α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal
    · simp only [hac, ↓reduceIte, PMF.toOuterMeasure_bind_toReal]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [score, badEst, hhide.prob_eq θ' x, hac, ↓reduceIte]
    · simp only [hac, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      simp only [score, hhide.prob_eq θ' x, hac, ↓reduceIte, mul_zero]
  have htv : (∑ p, (pHide p).toReal * score p) ≤ (∑ p, (pIndep p).toReal * score p) + δ_hide := by
    have hscore0 : ∀ p, 0 ≤ score p := fun p => by
      dsimp only [score]
      split_ifs <;> positivity
    have hscore1 : ∀ p, score p ≤ 1 := fun p => by
      dsimp only [score]
      split_ifs
      · exact PMF.toOuterMeasure_toReal_le_one _ _
      · exact zero_le_one
    have habs := PMF.abs_sum_mul_sub_le_of_nonneg pHide pIndep score hscore0 hscore1
    rw [one_mul] at habs
    linarith [(abs_le.mp habs).2, hhide.dist_le]
  have hest_eq :
      (∑ θ : Θ, (F.prior θ).toReal * ∑ x : BitString n, (F.sample θ x).toReal * badEst (θ, x)) ≤
        η := by
    simp only [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_map_apply] at hest
    exact hest
  have hrn := uniform_ac_change_of_measure F badEst hα (fun _ => ENNReal.toReal_nonneg) hest_eq
  rw [hlhs]
  linarith

/-- Probability-level black-box reduction step (joint `D_θ(0^n)` multiplicative approximation bound,
after [KhuranaTomer2025]): combining `AntiConcentrates F α c`, `HasHiding F Hide δ_hide`, and
`telescoping_mult_approx_of_distInverter` with `m > 0` queries per coordinate,
`zeroProbApproximator Hide A m θ'` outputs a `(1 ± ε)` multiplicative approximation to `D_{θ'}(0^n)`
with joint probability (over `θ' ~ F.prior` and internal coins) at least `c - η / α - δ_hide`. -/
theorem zeroProbApproximator_joint_success_ge {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (F : SamplingFamily Θ n) (Hide : Θ → BitString n → Θ)
    (A : KeyedPrefixPuzzle Θ n → PMF Bool) {α c δ_hide ε δ : ℝ}
    (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hac : AntiConcentrates F α c) (hhide : HasHiding F Hide δ_hide) :
    c - (δ + 8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ) +
          2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ ^ 2) / (32 * (n : ℝ) ^ 4))) / α -
        δ_hide ≤
      ((F.prior.bind fun θ' =>
          (zeroProbApproximator Hide A m θ').map fun est => (θ', est)).toOuterMeasure
        {p | IsMultApprox ε (F.sample p.1 (zeroBits n)).toReal p.2}).toReal := by
  have hfail := ac_fail_expect_le_of_hiding F Hide (telescopingEstimator A m) hα hhide
    (telescoping_mult_approx_of_distInverter (m := m) hn hm F A hε0 hε1 hδ0 hδ1)
  have hsucc :
      (F.prior.toOuterMeasure {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal}).toReal -
        (∑ θ' : Θ, (F.prior θ').toReal *
          (if α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal then
            ((zeroProbApproximator Hide A m θ').toOuterMeasure
              {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal
          else 0)) ≤
      ((F.prior.bind fun θ' =>
          (zeroProbApproximator Hide A m θ').map fun est => (θ', est)).toOuterMeasure
        {p | IsMultApprox ε (F.sample p.1 (zeroBits n)).toReal p.2}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_bind_toReal]
    rw [sub_le_iff_le_add, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ' _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    have hcomp : ((zeroProbApproximator Hide A m θ').toOuterMeasure
        {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal =
        1 - ((zeroProbApproximator Hide A m θ').toOuterMeasure
          {est | IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal := by
      simpa [Set.compl_ofPred] using PMF.toOuterMeasure_toReal_compl
        (zeroProbApproximator Hide A m θ')
        {est | IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}
    by_cases h : α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]
      change (F.prior θ').toReal ≤
        (F.prior θ').toReal * ((zeroProbApproximator Hide A m θ').toOuterMeasure
          {est | IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal +
        (F.prior θ').toReal * ((zeroProbApproximator Hide A m θ').toOuterMeasure
          {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal
      nlinarith [ENNReal.toReal_nonneg (a := F.prior θ')]
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_zero, add_zero]
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [AntiConcentrates] at hac
  change (∑ θ' : Θ, (F.prior θ').toReal *
    (if α / (2 ^ n : ℝ) ≤ (F.sample θ' (zeroBits n)).toReal then
      ((zeroProbApproximator Hide A m θ').toOuterMeasure
        {est | ¬ IsMultApprox ε (F.sample θ' (zeroBits n)).toReal est}).toReal
    else 0)) ≤ _ at hfail
  linarith

private theorem prior_badAC_le {Θ : Type*} [Fintype Θ] {n : ℕ}
    (F : SamplingFamily Θ n) (failP : Θ → ℝ) {α β B : ℝ} (hβ : 0 < β)
    (hfail : (∑ θ : Θ, (F.prior θ).toReal *
      (if α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal then failP θ else 0)) ≤ B)
    (hnn : ∀ θ, 0 ≤ failP θ) :
    (F.prior.toOuterMeasure
      {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal ∧ β < failP θ}).toReal ≤
      B / β := by
  have hmarkov : β * (F.prior.toOuterMeasure
      {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal ∧ β < failP θ}).toReal ≤ B := by
    refine le_trans ?_ hfail
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases h : α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal ∧ β < failP θ
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h.2.le ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, h, ↓reduceIte, mul_zero]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (hnn θ)
      · rw [mul_zero]
  exact (le_div_iff₀ hβ).mpr (by linarith)

/-- Probability-level black-box reduction step (per-instance `D_θ(0^n)` approximation fraction
bound, after [KhuranaTomer2025]): for any `β > 0` and `m > 0` queries per coordinate, on at least a
`c - (η / α + δ_hide) / β` fraction of instances `θ' ~ F.prior`, `zeroProbApproximator Hide A m θ'`
outputs a `(1 ± ε)` multiplicative approximation to `D_{θ'}(0^n)` with probability `≥ 1 - β`. -/
theorem zeroProbApproximator_instance_fraction_ge {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (F : SamplingFamily Θ n) (Hide : Θ → BitString n → Θ)
    (A : KeyedPrefixPuzzle Θ n → PMF Bool) {α c δ_hide ε δ β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hac : AntiConcentrates F α c) (hhide : HasHiding F Hide δ_hide) :
    ApproximatesZeroProbAt F (zeroProbApproximator Hide A m) ε β
      (c - ((δ + 8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ) +
            2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ ^ 2) / (32 * (n : ℝ) ^ 4))) / α +
          δ_hide) / β) := by
  let acSet : Set Θ := {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal}
  let failP : Θ → ℝ := fun θ =>
    ((zeroProbApproximator Hide A m θ).toOuterMeasure
      {est | ¬ IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}).toReal
  let badAC : Set Θ := {θ | α / (2 ^ n : ℝ) ≤ (F.sample θ (zeroBits n)).toReal ∧ β < failP θ}
  have hfail := ac_fail_expect_le_of_hiding F Hide (telescopingEstimator A m) hα hhide
    (telescoping_mult_approx_of_distInverter (m := m) hn hm F A hε0 hε1 hδ0 hδ1)
  have hbad_le := prior_badAC_le F failP hβ hfail fun _ => ENNReal.toReal_nonneg
  have hsub : acSet ⊆
      {θ | 1 - β ≤ ((zeroProbApproximator Hide A m θ).toOuterMeasure
        {est | IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}).toReal} ∪ badAC := by
    intro θ hθ
    by_cases h : β < failP θ
    · exact Or.inr ⟨hθ, h⟩
    · left
      change 1 - β ≤ _
      have hcomp : failP θ = 1 - ((zeroProbApproximator Hide A m θ).toOuterMeasure
          {est | IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}).toReal := by
        simpa [failP, Set.compl_ofPred] using PMF.toOuterMeasure_toReal_compl
          (zeroProbApproximator Hide A m θ)
          {est | IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}
      linarith
  have hunion :
      (F.prior.toOuterMeasure acSet).toReal ≤
        (F.prior.toOuterMeasure {θ | 1 - β ≤ ((zeroProbApproximator Hide A m θ).toOuterMeasure
          {est | IsMultApprox ε (F.sample θ (zeroBits n)).toReal est}).toReal}).toReal +
        (F.prior.toOuterMeasure badAC).toReal := by
    refine (PMF.toOuterMeasure_toReal_mono F.prior hsub).trans ?_
    exact ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
      (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)
  rw [ApproximatesZeroProbAt]
  rw [AntiConcentrates] at hac
  linarith

/-- Probability-level black-box reduction step (instantiated `D_θ(0^n)` approximator corollary,
after [KhuranaTomer2025]): with `δ₀ = min (1 / 2) (α c / 54)` and any per-coordinate query count
`m ≥ telescopingSampleCount n ε δ₀`, whenever `δ_hide ≤ c / 18` and
`prefixInverterTVError F hn A ≤ ε δ₀^2 / (8 n^3)`, `zeroProbApproximator Hide A m` achieves
`(1 ± ε)` multiplicative approximation with per-instance success probability `≥ 2 / 3` on at least
a `(2 / 3) c` fraction of instances `θ ~ F.prior`. -/
theorem zeroProbApproximator_of_distInverter_le {Θ : Type*} [Fintype Θ] {n m : ℕ}
    (hn : 0 < n) (F : SamplingFamily Θ n) (Hide : Θ → BitString n → Θ)
    (A : KeyedPrefixPuzzle Θ n → PMF Bool) {α c δ_hide ε : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : AntiConcentrates F α c) (hhide : HasHiding F Hide δ_hide)
    (hδ_hide : δ_hide ≤ c / 18)
    (hm : telescopingSampleCount n ε (min (1 / 2) (α * c / 54)) ≤ m)
    (htv : prefixInverterTVError F hn A ≤
      ε * (min (1 / 2) (α * c / 54)) ^ 2 / (8 * (n : ℝ) ^ 3)) :
    ApproximatesZeroProbAt F (zeroProbApproximator Hide A m) ε (1 / 3) (2 * c / 3) := by
  let δ₀ : ℝ := min (1 / 2) (α * c / 54)
  have hδ0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hm)
  have hinst := zeroProbApproximator_instance_fraction_ge (m := m) hn hm_pos F Hide A hα
    (by norm_num : (0 : ℝ) < 1 / 3) hε0 hε1 hδ0 hδ1 hac hhide
  have htv_bd := tv_term_le_of_le hn hε0 hδ0 htv
  have hhoeff := telescoping_hoeffding_term_le hn hε0 hδ0 hm
  have h3δ : 3 * δ₀ / α ≤ c / 18 := by
    rw [div_le_iff₀ hα]
    have hle : δ₀ ≤ α * c / 54 := min_le_right _ _
    linarith
  have hη :
      (δ₀ + 8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ₀) +
        2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ₀ ^ 2) / (32 * (n : ℝ) ^ 4))) / α ≤
        c / 18 := by
    have hnum :
        δ₀ + 8 * (n : ℝ) ^ 3 * prefixInverterTVError F hn A / (ε * δ₀) +
          2 * (n : ℝ) * Real.exp (-((m : ℝ) * ε ^ 2 * δ₀ ^ 2) / (32 * (n : ℝ) ^ 4)) ≤
          3 * δ₀ := by linarith
    exact (div_le_div_of_nonneg_right hnum hα.le).trans h3δ
  rw [ApproximatesZeroProbAt] at hinst ⊢
  linarith

/-! ### Section 6: Asymptotic Ensembles and `i.o.` / `a.e.` Black-Box Reduction Steps -/

/-- An indexed family of sampling distributions `D_θ` on `outLen lam`-bit strings parameterized by
security parameter `lam : ℕ`. -/
structure SamplingEnsemble where
  /-- Instance key type at security parameter `lam`. -/
  Key : ℕ → Type
  /-- Finiteness of the instance key space at each `lam`. -/
  fintypeKey : ∀ lam, Fintype (Key lam)
  /-- Output bit-length `n(lam)` at security parameter `lam`. -/
  outLen : ℕ → ℕ
  /-- Output length is strictly positive at every `lam`. -/
  outLen_pos : ∀ lam, 0 < outLen lam
  /-- Sampling family at security parameter `lam`. -/
  family : ∀ lam, SamplingFamily (Key lam) (outLen lam)

attribute [instance] SamplingEnsemble.fintypeKey

/-- Probability-level distributional one-way puzzle error lower bound for `Samp_pref(E)` at
inverse-polynomial exponent `d` against an inverter family `A`: `A`'s expected conditional TV error
exceeds `1 / (lam + 1)^d` for all sufficiently large `lam`. Class-level distributional OWPuzz
security over an adversary class `C` quantifies `d` before `A`:
`∃ d, ∀ A ∈ C, IsPrefixDistOWPuzzAgainst E d A`. -/
@[expose] def IsPrefixDistOWPuzzAgainst (E : SamplingEnsemble) (d : ℕ)
    (A : ∀ lam, KeyedPrefixPuzzle (E.Key lam) (E.outLen lam) → PMF Bool) : Prop :=
  ∃ N : ℕ, ∀ lam, N ≤ lam →
    1 / ((lam + 1 : ℝ) ^ d) < prefixInverterTVError (E.family lam) (E.outLen_pos lam) (A lam)

private theorem inv_pow_le_tv_threshold {d_n : ℕ} {ε δ₀ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ₀)
    {lam n : ℕ} (hn : 0 < n) (hout : n ≤ (lam + 1) ^ d_n)
    (hlam : ⌈8 / (ε * δ₀ ^ 2)⌉₊ ≤ lam) :
    1 / ((lam + 1 : ℝ) ^ (3 * d_n + 1)) ≤ ε * δ₀ ^ 2 / (8 * (n : ℝ) ^ 3) := by
  have h1 : 8 / (ε * δ₀ ^ 2) ≤ (lam + 1 : ℝ) := by
    have hc : 8 / (ε * δ₀ ^ 2) ≤ (⌈8 / (ε * δ₀ ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have hl : (⌈8 / (ε * δ₀ ^ 2)⌉₊ : ℝ) ≤ (lam : ℝ) := Nat.cast_le.mpr hlam
    linarith
  have h2 : (n : ℝ) ^ 3 ≤ ((lam + 1 : ℝ) ^ d_n) ^ 3 := by
    have hcast : (n : ℝ) ≤ (lam + 1 : ℝ) ^ d_n := by exact_mod_cast hout
    exact pow_le_pow_left₀ (Nat.cast_nonneg n) hcast 3
  have hpow : ((lam + 1 : ℝ) ^ d_n) ^ 3 * (lam + 1 : ℝ) = (lam + 1 : ℝ) ^ (3 * d_n + 1) := by
    rw [← pow_mul, mul_comm d_n 3, pow_succ]
  have hmul : 8 * (n : ℝ) ^ 3 ≤ (ε * δ₀ ^ 2) * (lam + 1 : ℝ) ^ (3 * d_n + 1) := by
    have h8 : 8 ≤ (lam + 1 : ℝ) * (ε * δ₀ ^ 2) := (div_le_iff₀ (by positivity)).mp h1
    calc 8 * (n : ℝ) ^ 3
        ≤ ((lam + 1 : ℝ) * (ε * δ₀ ^ 2)) * ((lam + 1 : ℝ) ^ d_n) ^ 3 :=
          mul_le_mul h8 h2 (by positivity) (by positivity)
      _ = (ε * δ₀ ^ 2) * (((lam + 1 : ℝ) ^ d_n) ^ 3 * (lam + 1 : ℝ)) := by ring
      _ = (ε * δ₀ ^ 2) * (lam + 1 : ℝ) ^ (3 * d_n + 1) := by rw [hpow]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact hmul

private theorem approx_of_tv_le_inv_pow
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide lam m : ℕ} {α c ε : ℝ}
    (hout : E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : AntiConcentrates (E.family lam) α c)
    (hhide : HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : N_hide ≤ lam → δ_hide lam ≤ c / 18)
    (hm : telescopingSampleCount (E.outLen lam) ε (min (1 / 2) (α * c / 54)) ≤ m)
    (A : KeyedPrefixPuzzle (E.Key lam) (E.outLen lam) → PMF Bool)
    (hlam : max N_hide ⌈8 / (ε * (min (1 / 2) (α * c / 54)) ^ 2)⌉₊ ≤ lam)
    (htv : prefixInverterTVError (E.family lam) (E.outLen_pos lam) A ≤
      1 / ((lam + 1 : ℝ) ^ (3 * d_n + 1))) :
    ApproximatesZeroProbAt (E.family lam) (zeroProbApproximator (Hide lam) A m)
      ε (1 / 3) (2 * c / 3) := by
  have hδ0 : 0 < min (1 / 2) (α * c / 54) := lt_min (by norm_num) (by positivity)
  have htv_le := htv.trans
    (inv_pow_le_tv_threshold hε0 hδ0 (E.outLen_pos lam) hout ((le_max_right _ _).trans hlam))
  exact zeroProbApproximator_of_distInverter_le (E.outLen_pos lam) (E.family lam)
    (Hide lam) A hα hc hε0 hε1 hac hhide (hδ_hide ((le_max_left _ _).trans hlam)) hm htv_le

/-- Probability-level black-box reduction step (direct asymptotic direction, after
[KhuranaTomer2025]; not the full QPT/PPT complexity-class theorem, which additionally requires
complexity-class efficiency certificates for `Hide` and the reduction): for any per-coordinate
query schedule `m` dominating `telescopingSampleCount` (for instance the explicit polynomial
schedule `telescopingPolySchedule C d_n` via `telescopingSampleCount_le_polySchedule`), any
inverter `A` violating `IsPrefixDistOWPuzzAgainst E (3 * d_n + 1) A` yields an oracle-preserving
`(1 ± ε)` multiplicative approximator to `D_θ(0^n)` succeeding with probability `≥ 2 / 3` on a
`≥ (2 / 3) c` fraction of `θ` infinitely often (`∀ N, ∃ lam ≥ N`). -/
theorem zeroProbApproximator_infOften_of_not_distOWPuzz
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide : ℕ} {α c ε : ℝ}
    (hout : ∀ lam, E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : ∀ lam, AntiConcentrates (E.family lam) α c)
    (hhide : ∀ lam, HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : ∀ lam, N_hide ≤ lam → δ_hide lam ≤ c / 18)
    (m : ℕ → ℕ)
    (hm : ∀ lam,
      telescopingSampleCount (E.outLen lam) ε (min (1 / 2) (α * c / 54)) ≤ m lam) :
    ∀ (A : ∀ lam, KeyedPrefixPuzzle (E.Key lam) (E.outLen lam) → PMF Bool),
      ¬ IsPrefixDistOWPuzzAgainst E (3 * d_n + 1) A →
      ∀ N : ℕ, ∃ lam, N ≤ lam ∧
        ApproximatesZeroProbAt (E.family lam)
          (zeroProbApproximator (Hide lam) (A lam) (m lam)) ε (1 / 3) (2 * c / 3) := by
  let δ₀ : ℝ := min (1 / 2) (α * c / 54)
  intro A hnot N
  let N₀ : ℕ := max N (max N_hide ⌈8 / (ε * δ₀ ^ 2)⌉₊)
  have hnot_at : ¬ ∀ lam, N₀ ≤ lam →
      1 / ((lam + 1 : ℝ) ^ (3 * d_n + 1)) <
        prefixInverterTVError (E.family lam) (E.outLen_pos lam) (A lam) :=
    fun h => hnot ⟨N₀, h⟩
  push Not at hnot_at
  obtain ⟨lam, hlam, htv⟩ := hnot_at
  exact ⟨lam, (le_max_left _ _).trans hlam,
    approx_of_tv_le_inv_pow E Hide δ_hide (hout lam) hα hc hε0 hε1 (hac lam) (hhide lam)
      (hδ_hide lam) (hm lam) (A lam) ((le_max_right _ _).trans hlam) htv⟩

/-- Probability-level black-box reduction step (contrapositive form, after [KhuranaTomer2025]; not
the full QPT/PPT security theorem, since the premise directly assumes failure of the constructed
`zeroProbApproximator` rather than a complexity-class hardness assumption with runtime
certificates): for any per-coordinate query schedule `m` dominating `telescopingSampleCount` (for
instance `telescopingPolySchedule C d_n` via `telescopingSampleCount_le_polySchedule`), whenever
`zeroProbApproximator (Hide lam) (A lam) (m lam)` fails eventually (`a.e.`), `A` satisfies
`IsPrefixDistOWPuzzAgainst E (3 * d_n + 1) A` (with both exponent `3 * d_n + 1` and schedule `m`
fixed before `A`). -/
theorem isPrefixDistOWPuzz_of_zeroProbApproximator_fail
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide : ℕ} {α c ε : ℝ}
    (hout : ∀ lam, E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : ∀ lam, AntiConcentrates (E.family lam) α c)
    (hhide : ∀ lam, HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : ∀ lam, N_hide ≤ lam → δ_hide lam ≤ c / 18)
    (m : ℕ → ℕ)
    (hm : ∀ lam,
      telescopingSampleCount (E.outLen lam) ε (min (1 / 2) (α * c / 54)) ≤ m lam) :
    ∀ (A : ∀ lam, KeyedPrefixPuzzle (E.Key lam) (E.outLen lam) → PMF Bool),
      (∃ N : ℕ, ∀ lam, N ≤ lam →
        ¬ ApproximatesZeroProbAt (E.family lam)
            (zeroProbApproximator (Hide lam) (A lam) (m lam)) ε (1 / 3) (2 * c / 3)) →
      IsPrefixDistOWPuzzAgainst E (3 * d_n + 1) A := by
  let δ₀ : ℝ := min (1 / 2) (α * c / 54)
  intro A ⟨N, hhard⟩
  let N' : ℕ := max N (max N_hide ⌈8 / (ε * δ₀ ^ 2)⌉₊)
  exact ⟨N', fun lam hlam => lt_of_not_ge fun hle =>
    hhard lam ((le_max_left _ _).trans hlam)
      (approx_of_tv_le_inv_pow E Hide δ_hide (hout lam) hα hc hε0 hε1 (hac lam) (hhide lam)
        (hδ_hide lam) (hm lam) (A lam) ((le_max_right _ _).trans hlam) hle)⟩

/-- Probability-level black-box reduction step (dual `i.o.` contrapositive, after
[KhuranaTomer2025]; not the full QPT/PPT security theorem, since the premise directly assumes
failure of the constructed `zeroProbApproximator`): for any per-coordinate query schedule `m`
dominating `telescopingSampleCount` (for instance `telescopingPolySchedule C d_n` via
`telescopingSampleCount_le_polySchedule`), whenever `zeroProbApproximator (Hide lam) (A lam)
(m lam)` fails infinitely often, `A`'s TV error exceeds `1 / (lam + 1)^(3 * d_n + 1)` infinitely
often (with both exponent `3 * d_n + 1` and schedule `m` fixed before `A`). -/
theorem isPrefixDistOWPuzz_io_of_zeroProbApproximator_fail_io
    (E : SamplingEnsemble)
    (Hide : ∀ lam, E.Key lam → BitString (E.outLen lam) → E.Key lam)
    (δ_hide : ℕ → ℝ) {d_n N_hide : ℕ} {α c ε : ℝ}
    (hout : ∀ lam, E.outLen lam ≤ (lam + 1) ^ d_n)
    (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hac : ∀ lam, AntiConcentrates (E.family lam) α c)
    (hhide : ∀ lam, HasHiding (E.family lam) (Hide lam) (δ_hide lam))
    (hδ_hide : ∀ lam, N_hide ≤ lam → δ_hide lam ≤ c / 18)
    (m : ℕ → ℕ)
    (hm : ∀ lam,
      telescopingSampleCount (E.outLen lam) ε (min (1 / 2) (α * c / 54)) ≤ m lam) :
    ∀ (A : ∀ lam, KeyedPrefixPuzzle (E.Key lam) (E.outLen lam) → PMF Bool),
      (∀ N : ℕ, ∃ lam, N ≤ lam ∧
        ¬ ApproximatesZeroProbAt (E.family lam)
            (zeroProbApproximator (Hide lam) (A lam) (m lam)) ε (1 / 3) (2 * c / 3)) →
      ∀ N : ℕ, ∃ lam, N ≤ lam ∧
        1 / ((lam + 1 : ℝ) ^ (3 * d_n + 1)) <
          prefixInverterTVError (E.family lam) (E.outLen_pos lam) (A lam) := by
  let δ₀ : ℝ := min (1 / 2) (α * c / 54)
  intro A hhard N
  obtain ⟨lam, hlam, hfail⟩ := hhard (max N (max N_hide ⌈8 / (ε * δ₀ ^ 2)⌉₊))
  exact ⟨lam, (le_max_left _ _).trans hlam, lt_of_not_ge fun hle =>
    hfail (approx_of_tv_le_inv_pow E Hide δ_hide (hout lam) hα hc hε0 hε1 (hac lam) (hhide lam)
      (hδ_hide lam) (hm lam) (A lam) ((le_max_right _ _).trans hlam) hle)⟩

end

end Cslib.Crypto.Quantum.Microcrypt
