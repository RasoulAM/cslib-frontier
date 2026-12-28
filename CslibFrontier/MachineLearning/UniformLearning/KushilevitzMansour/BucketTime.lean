/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketCounter
public import CslibFrontier.MachineLearning.UniformLearning.EmpiricalTime
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Balanced
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.Nat.SizePow
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Confidence-sensitive estimation of a Fourier bucket weight

## Main results

* `BucketCounter.estimate_failure_le` bounds the failure probability at the requested precision.
* `BucketCounter.estimate_time_le` gives the corresponding clock, including preparation.
* `BucketCounter.width_le` bounds the width argument of the machine clock.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.5, p. 84.
-/

public section

namespace Cslib.MachineLearning.UniformLearning.BucketCounter

open BitString Finset Cslib.Probability Turing.MultiTapeTM

variable {n m : ℕ}

/-- Supply the two masks and the desired number of samples, floored at one round.
At the population size switch to exhaustive enumeration and cap the counter. -/
@[expose] def start (J S : Finset (Fin n)) (m : ℕ) : BucketCounter :=
  let k := max 1 m
  ⟨indicatorList J, indicatorList S, decide (population n ≤ k),
    min k (population n), min k (population n), 0⟩

/-- The full state including all three binary counts has width linear in dimension,
independent of the size of the confidence parameter. -/
theorem width_le (J S : Finset (Fin n)) (m : ℕ) : (start J S m).width ≤ 50 * (n + 1) := by
  have hp : population n = 2 ^ (n + (n + n)) := by simp only [population, pow_add]
  have h := length_encNat_mono (min_le_right (max 1 m) (population n))
  rw [hp] at h
  have hb := length_encNat_pow_le 2 (n + (n + n))
  have ht : (encNat 2).length = 2 := by decide
  rw [ht] at hb
  have hz : (encNat 0).length = 0 := by decide
  enc_len [width, start, encBucketCounter_apply, encBucketCounterFields, length_indicatorList, hp]

private def vote (f : BooleanFunction n) (J S : Finset (Fin n)) (t : KMTriplet) : Bool :=
  let (x,y,z) := t
  (f (ofList n (splice (indicatorList J) x z)) ^^ listDot x (indicatorList S)) ^^
    (f (ofList n (splice (indicatorList J) y z)) ^^ listDot y (indicatorList S))

private theorem splice_eq (J : Finset (Fin n)) (x z : BitString n) :
    splice (indicatorList J) (List.ofFn x) (List.ofFn z) = List.ofFn (J.piecewise x z) := by
  refine List.ext_getElem (by simp [splice]) fun i hi hj => ?_
  simp only [splice, List.getElem_zipWith, List.getElem_ofFn, indicatorList, Finset.piecewise]
  split <;> simp_all

private theorem vote_eq (f : BooleanFunction n) (J S : Finset (Fin n))
    (t : KMTriple (Fin n)) :
    signVal (vote f J S (tripleWords t)) =
      signVal (f (J.piecewise t.1 t.2.2)) * chi ℝ S t.1 *
        (signVal (f (J.piecewise t.2.1 t.2.2)) * chi ℝ S t.2.1) := by
  simp only [vote, tripleWords, Prod.map, splice_eq, ofList_ofFn, signVal_xor]
  simp [indicatorList, listDot_ofFn, dotProduct_eq_parityOn, chi_eq_signVal_parityOn]

private def initial (J S : Finset (Fin n)) (mode : Bool) (total m r : ℕ) : BucketCounter :=
  ⟨indicatorList J, indicatorList S, mode, total, m, r⟩

private def answers (f : BooleanFunction n) (J S : Finset (Fin n)) (mode : Bool) :
    ℕ → List KMTriplet → List Bool
  | m + 1, t :: ts =>
    vote f J S (if mode then indexed n m else t) :: answers f J S mode m ts
  | _, _ => []

private theorem run_initial (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (total m r : ℕ) :
    ((initial J S mode total m r).run).run (membershipOracle f) =
      (fun ts => initial J S mode total 0 (r + (answers f J S mode m ts).count true)) <$>
        OracleComp.replicate m (sampleWords n) := by
  induction m generalizing r with
  | zero => simp [run, initial, answers]
  | succ m ih =>
    have hs :
        (step (initial J S mode total (m + 1) r)).run (membershipOracle f) =
          (fun t => initial J S mode total m
            (if vote f J S (if mode then indexed n m else t) then r + 1 else r)) <$>
              sampleWords n := by
      simp only [step, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind,
        ProbOracleComp.run_pure, initial, chooseWords, length_indicatorList, Nat.add_sub_cancel]
      rw [← bind_pure_comp]
      congr 1
    change ProbOracleComp.run (OracleComp.iterate (m + 1) step _) _ = _
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.run_bind, hs, bind_map_left,
      OracleComp.replicate_succ, map_bind]
    congr 1
    funext t
    unfold run at ih
    simp only [initial] at ih ⊢
    rw [ih, Functor.map_map]
    congr 1
    funext ts
    simp only [answers, List.count_cons]
    cases vote f J S (if mode then indexed n m else t) <;> simp [add_assoc, add_comm]

private def enumerate (n : ℕ) : Fin (population n) ≃ KMTriple (Fin n) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (equivFin n).symm
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (equivFin n).symm (equivFin n).symm)))

private theorem indexed_eq (j : Fin (population n)) :
    indexed n j.val = tripleWords (enumerate n j) := by
  let p : Fin (2 ^ n) × Fin (2 ^ n * 2 ^ n) := finProdFinEquiv.symm j
  let q : Fin (2 ^ n) × Fin (2 ^ n) := finProdFinEquiv.symm p.2
  exact congrArg₂ Prod.mk (lowBits_eq_ofFn_equivFin_symm n p.1)
    (congrArg₂ Prod.mk (lowBits_eq_ofFn_equivFin_symm n q.1)
      (lowBits_eq_ofFn_equivFin_symm n q.2))

private theorem answers_ofFn (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (ts : Fin m → KMTriplet) :
    answers f J S mode m (List.ofFn ts) =
      List.ofFn fun j : Fin m => vote f J S (if mode then indexed n j.rev.val else ts j) := by
  induction m with
  | zero => simp [answers]
  | succ m ih =>
    rw [List.ofFn_succ, answers, ih, List.ofFn_succ (n := m)]
    simp [Fin.val_rev]

private theorem tally_answers (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (ω : Fin m → KMTriple (Fin n)) :
    tallyMean m ((answers f J S mode m (List.ofFn fun j => tripleWords (ω j))).count true) =
      (∑ j : Fin m, signVal (vote f J S
        (if mode then indexed n j.rev.val else tripleWords (ω j)))) / m := by
  rw [answers_ofFn, count_true_ofFn, sum_signVal_eq_card_sub_two_mul_weight,
    Fintype.card_fin, tallyMean]

private theorem exhaustive_mean (f : BooleanFunction n) (J S : Finset (Fin n))
    (ω : Fin (population n) → KMTriple (Fin n)) :
    tallyMean (population n)
      ((answers f J S true (population n) (List.ofFn fun j => tripleWords (ω j))).count true) =
        bucketWeight (fun x => signVal (f x)) J S := by
  rw [tally_answers, bucketWeight_eq_expect_sample]
  conv_lhs => rhs; rw [← Fintype.card_fin (population n)]
  rw [← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (Fin.revPerm.trans (enumerate n)) _ _ fun j => ?_
  rw [ite_eq_left rfl, indexed_eq]
  exact vote_eq f J S _

private theorem sample_mean (f : BooleanFunction n) (J S : Finset (Fin n))
    (ω : Fin m → KMTriple (Fin n)) :
    tallyMean m ((answers f J S false m (List.ofFn fun j => tripleWords (ω j))).count true) =
      bucketEstimate f ω J S := by
  rw [tally_answers, bucketEstimate, bucketMean]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact vote_eq f J S _

private theorem eval_initial (f : BooleanFunction n) (J S : Finset (Fin n))
    (mode : Bool) (m : ℕ) :
    ProbComp.eval (((initial J S mode m m 0).run).run (membershipOracle f)) =
      (PMF.uniformOfFintype (Fin m → KMTriple (Fin n))).map fun ω =>
        initial J S mode m 0
          ((answers f J S mode m (List.ofFn fun j => tripleWords (ω j))).count true) := by
  rw [run_initial, ProbComp.eval_map, ProbComp.eval_replicate_of_uniform _ _ _ (eval_sampleWords n),
    PMF.map_comp]
  simp [Function.comp_def]

/-- **Proposition 3.40** [O'Donnell, p. 84][ODonnell2014]. Read the tally in the
final state relative to the initial number of rounds. This covers any budget
meeting the Hoeffding bound, including the one computed by `prepare`. -/
theorem failure_le (f : BooleanFunction n) (J S : Finset (Fin n))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hm : 2 / ε ^ 2 * Real.log (2 / δ) ≤ m) :
    (ProbComp.eval ((start J S m).run.run (membershipOracle f))).toOuterMeasure
      {s | ε ≤ |tallyMean s.rounds s.negatives -
        bucketWeight (fun x => signVal (f x)) J S|} ≤ ENNReal.ofReal δ := by
  by_cases he : population n ≤ max 1 m
  · have hs : start J S m = initial J S true (population n) (population n) 0 := by
      simp [start, initial, he]
    rw [hs, eval_initial, PMF.toOuterMeasure_map_apply]
    simp [initial, Set.preimage, exhaustive_mean, not_le.mpr hε]
  · have hs : start J S m = initial J S false (max 1 m) (max 1 m) 0 := by
      simp [start, initial, min_eq_left (le_of_not_ge he), he]
    have hm' : 2 / ε ^ 2 * Real.log (2 / δ) ≤ (max 1 m : ℕ) :=
      hm.trans (Nat.cast_le.mpr (le_max_right 1 m))
    rw [hs, eval_initial, PMF.toOuterMeasure_map_apply]
    simpa only [Set.preimage, Set.mem_ofPred_eq, initial, sample_mean] using
      uniform_abs_bucketEstimate_sub_ge_le_of_log f J S hε hδ hm'

/-- The request for two given masks uses the same rounded precisions as
coefficient estimation, flooring the binary confidence count at `1` for positive `δ`
and encoding non-positive `δ` as `0` so `prepare` rejects it. -/
@[expose] noncomputable def request (J S : Finset (Fin n)) (ε δ : ℝ) : Request :=
  let p := estimationPrecision ε δ
  (indicatorList J, indicatorList S, p.1, if 0 < δ then max 1 p.2.length else 0)

private theorem prepare_request (J S : Finset (Fin n)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    prepare (request J S ε δ) =
      some (start J S (max 1 (estimationPrecision ε δ).2.length *
        (2 * (estimationPrecision ε δ).1 * (estimationPrecision ε δ).1))) := by
  have ha : 0 < (estimationPrecision ε δ).1 := by
    simp only [estimationPrecision]
    exact Nat.ceil_pos.mpr (by positivity)
  have hb : 0 < max 1 (estimationPrecision ε δ).2.length :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm : 1 ≤ max 1 (estimationPrecision ε δ).2.length *
      (2 * (estimationPrecision ε δ).1 * (estimationPrecision ε δ).1) :=
    Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two ha) ha)
  simp only [prepare, request, length_indicatorList, ite_eq_left hδ, ha, hb, and_self, ite_true,
    start, max_eq_right hm]

variable {ε δ : ℝ}

/-- **Proposition 3.40** [O'Donnell, p. 84][ODonnell2014]. With probability at least
`1 - δ` the returned state is `some s` and its negative tally, decoded against the
returned number of rounds, estimates the weight within `ε`. No sample budget is supplied
to the oracle program, and rejected (`none`) outputs count as failures. -/
theorem estimate_failure_le (f : BooleanFunction n) (J S : Finset (Fin n))
    (hε : 0 < ε) (hδ : 0 < δ) :
    let p := request J S ε δ
    (ProbComp.eval ((estimate p).run (membershipOracle f))).toOuterMeasure
      {o | o.elim True fun s =>
        ε ≤ |tallyMean s.rounds s.negatives -
          bucketWeight (fun x => signVal (f x)) J S|} ≤ ENNReal.ofReal δ := by
  simp only [estimate, prepare_request J S hε hδ, ProbOracleComp.run_map, ProbComp.eval_map,
    PMF.toOuterMeasure_map_apply]
  refine failure_le f J S hε hδ ((le_coefficientRequest hε δ).trans ?_)
  dsimp only [coefficientRequest]
  gcongr
  exact le_max_right 1 _

private theorem preparation_le {P : ℕ → ℕ} (hP : PolynomiallyBounded P) :
    ∃ c d : ℕ, ∀ (n : ℕ) (J S : Finset (Fin n)) (ε δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      let p := estimationPrecision ε δ
      P (encRequest (request J S ε δ)).length ≤
        (p.2.length + 1) * (c * (4 * n + 2 * p.1 + 4) ^ d) := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp hP
  obtain ⟨k, hk⟩ := ForMathlib.Nat.size_pow_le_const_mul d
  refine ⟨c * k, d, fun n J S ε δ hδ hd => (h _).trans ?_⟩
  let p := estimationPrecision ε δ
  have hp2 : 1 ≤ p.2.length := by
    simp only [p, estimationPrecision, List.length_replicate]
    exact Nat.ceil_pos.mpr (Real.log_pos ((one_lt_div hδ).mpr (by linarith)))
  have hl : (encRequest (request J S ε δ)).length + 1 ≤
      (4 * n + 2 * p.1 + 4) * (p.2.length.size + 1) := by
    simp only [encRequest, request, ite_eq_left hδ, max_eq_right hp2, length_encProd,
      encBits_apply, length_indicatorList, encUnary_apply, List.length_replicate,
      length_encNat_eq_size, p]
    nlinarith
  refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl d)).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ (hk p.2.length))).trans (by
    dsimp only [p]
    exact le_of_eq (by ring))

/-- **Proposition 3.40** [O'Donnell, p. 84][ODonnell2014]. A single machine runs
in time polynomial in `n` and `1/ε` times `log(1/δ)`. The first term pays for
reading the two masks and the precisions and computing the capped budget.
The second pays for the loop, including both queries per round. -/
theorem estimate_time_le :
    ∃ (t : Request → ℕ) (c d k l : ℕ),
      ComputesOracleInTimeOn encRequest (Cslib.Encoding.encOption encBucketCounter) t estimate ∧
      ∀ (n : ℕ) (J S : Finset (Fin n)) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 / 2 →
        let a := 1 / ε + 1
        (t (request J S ε δ) : ℝ) ≤ 6 * Real.log (1 / δ) *
          (c * (4 * n + 2 * a + 4) ^ d + (2 * a * a + 1) * (k * (50 * (n + 1 : ℝ) + 1) ^ l)) := by
  obtain ⟨P, Q, hP, hQ, ht⟩ := time_estimate
  obtain ⟨c, d, hc⟩ := preparation_le hP
  obtain ⟨k, l, hk⟩ := polynomiallyBounded_iff_le.mp hQ
  refine ⟨_, c, d, k, l, ht, fun n J S ε δ hε hδ hd => ?_⟩
  obtain ⟨ha, hb⟩ := estimationPrecision_le hε hδ hd
  have hlog : 0 ≤ 6 * Real.log (1 / δ) := le_trans (by positivity) hb
  let p := estimationPrecision ε δ
  have hp2 : 1 ≤ p.2.length := by
    simp only [p, estimationPrecision, List.length_replicate]
    exact Nat.ceil_pos.mpr (Real.log_pos ((one_lt_div hδ).mpr (by linarith)))
  have hq := (hk (start J S (coefficientRequest p)).width).trans
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.add_le_add_right (width_le J S _) 1) l))
  have hr : (start J S (coefficientRequest p)).remaining + 1 ≤
      (p.2.length + 1) * (2 * p.1 * p.1 + 1) := by
    simp only [start, coefficientRequest]
    nlinarith [min_le_left (max 1 (p.2.length * (2 * p.1 * p.1))) (population n),
      max_le (Nat.le_add_left 1 (p.2.length * (2 * p.1 * p.1))) (Nat.le_succ _)]
  dsimp only
  rw [prepare_request J S hε hδ, max_eq_right hp2]
  simp only [Option.elim_some]
  refine (Nat.cast_le (α := ℝ) |>.mpr (Nat.add_le_add (hc n J S ε δ hδ hd)
    (Nat.mul_le_mul hr hq))).trans ?_
  rw [mul_assoc (p.2.length + 1), ← mul_add]
  push_cast
  dsimp only [p]
  gcongr

end Cslib.MachineLearning.UniformLearning.BucketCounter
