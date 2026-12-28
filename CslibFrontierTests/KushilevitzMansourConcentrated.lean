/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour
import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.BucketTime

/-! # Kushilevitz-Mansour boundary and exactness witnesses

* A parity is not `η`-concentrated on `∅` for any `η < 1`.
* With `m = 0` samples, `kmCandidates` makes no queries and agrees on a parity and constant `false`.
* On accurate samples at threshold `1`, `kmCandidates` recovers `{U}` for `parityOn U`.
* `BucketCounter.prepare` and `BucketCounter.estimate` fail closed (`none`) on zero precision
  parameters, non-positive `(ε, δ)` requests, and unequal-length masks.
* `BucketCounter.request` and `BucketCounter.start` always allocate at least one round, even at
  `δ ≥ 2` or `m = 0`, and equal-length disjoint masks (`S ⊈ J`) evaluate exact weight `0`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.KushilevitzMansourConcentrated

open Cslib Cslib.MachineLearning Cslib.MachineLearning.PACLearning
open Cslib.MachineLearning.UniformLearning Cslib.BitString Cslib.Probability Finset

/-- A parity is not `η`-concentrated on the empty collection for `η < 1`. -/
example {n : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη : η < 1) : parityOn S ∉ concentratedClass (Fin n) 0 η := by
  rintro ⟨F, hF, hsum⟩
  rw [card_eq_zero.1 (Nat.le_zero.1 hF), compl_empty] at hsum
  simp only [fourierCoeff_signVal_parityOn, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_ite_eq', mem_univ, ite_true] at hsum
  linarith

/-- With zero samples nothing is queried, so `kmCandidates` cannot distinguish `parityOn U` from
`false`. -/
example {n : ℕ} (U : Finset (Fin n)) (θ : ℝ)
    (ω : Fin 0 → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :
    kmCandidates (parityOn U) θ ω = kmCandidates (fun _ => false) θ ω := by
  refine kmCandidates_congr θ ω fun x hx => ?_
  have h := length_kmQueries ω
  rw [zero_mul, List.length_eq_zero_iff] at h
  simp [h] at hx

/-- On samples accurate at precision `1 / 4`, `kmCandidates` with threshold `1` recovers `{U}`
for `parityOn U`. -/
example {n m : ℕ} (U : Finset (Fin n))
    (ω : Fin m → (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))
    (hω : KMAccurate (parityOn U) (1 ^ 2 / 4) ω) : kmCandidates (parityOn U) 1 ω = {U} := by
  refine eq_singleton_iff_unique_mem.2
    ⟨mem_kmCandidates_of_sq_le_sq _ hω (by simp [fourierCoeff_signVal_parityOn]), fun V hV => ?_⟩
  by_contra hVU
  have h' := lt_sq_of_mem_kmCandidates _ hω hV
  simp [fourierCoeff_signVal_parityOn, hVU] at h'
  linarith

/-- Zero precision (`a = 0` or `b = 0`) fails closed at `BucketCounter.prepare` and
`BucketCounter.estimate`, returning `none` rather than a zero-round counter. -/
example {n : ℕ} (f : BooleanFunction n) (j s : List Bool) {a b : ℕ} (hab : a = 0 ∨ b = 0) :
    BucketCounter.prepare (j, s, a, b) = none ∧
      ProbComp.eval ((BucketCounter.estimate (j, s, a, b)).run (membershipOracle f)) =
        PMF.pure none := by
  have hprep : BucketCounter.prepare (j, s, a, b) = none := by
    rcases hab with rfl | rfl <;> simp [BucketCounter.prepare]
  exact ⟨hprep, by simp [BucketCounter.estimate, hprep]⟩

/-- Mismatched mask lengths fail closed at `BucketCounter.prepare` and `BucketCounter.estimate`,
preventing silent `zipWith` truncation or padding of `parityMask`. -/
example {n : ℕ} (f : BooleanFunction n) (j s : List Bool) (a b : ℕ) (hlen : j.length ≠ s.length) :
    BucketCounter.prepare (j, s, a, b) = none ∧
      ProbComp.eval ((BucketCounter.estimate (j, s, a, b)).run (membershipOracle f)) =
        PMF.pure none := by
  have hprep : BucketCounter.prepare (j, s, a, b) = none := by
    simp [BucketCounter.prepare, hlen]
  exact ⟨hprep, by simp [BucketCounter.estimate, hprep]⟩

/-- Concrete mismatched-mask boundary witnesses in both directions (`j.length < s.length` and
`s.length < j.length`) fail closed at positive precisions `a, b ≥ 1`. -/
example (f : BooleanFunction 1) (tail : List Bool) (a b : ℕ) :
    BucketCounter.prepare ([], true :: tail, a, b) = none ∧
      BucketCounter.prepare (true :: tail, [], a, b) = none ∧
      ProbComp.eval ((BucketCounter.estimate ([], true :: tail, a, b)).run (membershipOracle f)) =
        PMF.pure none := by
  simp [BucketCounter.estimate, BucketCounter.prepare]

/-- Non-positive `ε ≤ 0` or `δ ≤ 0` fail closed through `BucketCounter.request`. -/
example {n : ℕ} (f : BooleanFunction n) (J S : Finset (Fin n)) {ε δ : ℝ}
    (hbad : ε ≤ 0 ∨ δ ≤ 0) :
    BucketCounter.prepare (BucketCounter.request J S ε δ) = none ∧
      ProbComp.eval ((BucketCounter.estimate (BucketCounter.request J S ε δ)).run
        (membershipOracle f)) = PMF.pure none := by
  have hprep : BucketCounter.prepare (BucketCounter.request J S ε δ) = none := by
    rcases hbad with hε | hδ
    · simp [BucketCounter.prepare, BucketCounter.request, estimationPrecision, not_lt.mpr hε]
    · simp [BucketCounter.prepare, BucketCounter.request, not_lt.mpr hδ]
  exact ⟨hprep, by simp [BucketCounter.estimate, hprep]⟩

/-- Every valid positive `(ε, δ)` request (including `δ ≥ 2`) prepares a positive-round counter
with equal-length masks. -/
example {n : ℕ} (J S : Finset (Fin n)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s, BucketCounter.prepare (BucketCounter.request J S ε δ) = some s ∧
      0 < s.rounds ∧ s.fixedMask.length = s.parityMask.length := by
  have ha : 0 < (estimationPrecision ε δ).1 := by
    simp only [estimationPrecision]
    exact Nat.ceil_pos.mpr (by positivity)
  have hb : 0 < max 1 (estimationPrecision ε δ).2.length :=
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hpop : 0 < BucketCounter.population n := by
    dsimp only [BucketCounter.population]
    positivity
  let m := max 1 (estimationPrecision ε δ).2.length *
    (2 * (estimationPrecision ε δ).1 * (estimationPrecision ε δ).1)
  have hm : 1 ≤ m := Nat.mul_pos hb (Nat.mul_pos (Nat.mul_pos Nat.zero_lt_two ha) ha)
  refine ⟨BucketCounter.start J S m, ?_, ?_, ?_⟩
  · simp only [BucketCounter.prepare, BucketCounter.request, BucketCounter.start,
      length_indicatorList, ite_eq_left hδ, ha, hb, and_self, ite_true, max_eq_right hm, m]
  · simp only [BucketCounter.start, max_eq_right hm, lt_min_iff]
    exact ⟨hm, hpop⟩
  · simp [BucketCounter.start, length_indicatorList]

/-- At `δ = 2` and `ε = 1 / 2` on constant `f = false` (`n = 1`), `BucketCounter.estimate` runs
8 exhaustive rounds and returns the exact bucket weight `1` (error `0`, not zero-round collapse). -/
example :
    let f : BooleanFunction 1 := fun _ => false
    let p := BucketCounter.request (univ : Finset (Fin 1)) (∅ : Finset (Fin 1)) (1 / 2) 2
    BucketCounter.prepare p = some ⟨[true], [false], true, 8, 8, 0⟩ ∧
      ProbComp.eval ((BucketCounter.estimate p).run (membershipOracle f)) =
        PMF.pure (some ⟨[true], [false], true, 8, 0, 0⟩) ∧
      tallyMean 8 0 = bucketWeight (fun x => signVal (f x)) (univ : Finset (Fin 1)) ∅ := by
  intro f p
  have hceil1 : ⌈(1 : ℝ) / (1 / 2)⌉₊ = 2 := by norm_num
  have hceil2 : ⌈Real.log ((2 : ℝ) / 2)⌉₊ = 0 := by norm_num
  have hprep : BucketCounter.prepare p = some ⟨[true], [false], true, 8, 8, 0⟩ := by
    have hu : indicatorList (univ : Finset (Fin 1)) = [true] := by decide
    have he : indicatorList (∅ : Finset (Fin 1)) = [false] := by decide
    simp only [p, BucketCounter.request, estimationPrecision, hceil1, hceil2, hu, he,
      ite_eq_left (by norm_num : (0 : ℝ) < 2), List.length_replicate, BucketCounter.prepare,
      BucketCounter.population]
    rfl
  have hstep (r : ℕ) :
      ProbComp.eval ((BucketCounter.step ⟨[true], [false], true, 8, r + 1, 0⟩).run
        (membershipOracle f)) = PMF.pure ⟨[true], [false], true, 8, r, 0⟩ := by
    simp only [BucketCounter.step, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind,
      ProbOracleComp.run_pure, BucketCounter.chooseWords, BucketCounter.indexed,
      BucketCounter.tick, lowBits, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const, f, listDot, List.length_singleton, Nat.add_sub_cancel, List.range_one,
      List.map_singleton, List.zipWith_cons_cons, Bool.and_false, List.zipWith_nil_left,
      List.foldl_cons, List.foldl_nil, List.take_succ_cons, List.headD, Bool.false_xor]
    rfl
  have hiter (k : ℕ) :
      ProbComp.eval (ProbOracleComp.run
        (OracleComp.iterate k BucketCounter.step ⟨[true], [false], true, 8, k, 0⟩)
        (membershipOracle f)) = PMF.pure ⟨[true], [false], true, 8, 0, 0⟩ := by
    induction k with
    | zero => simp [OracleComp.iterate_zero]
    | succ k ih =>
      rw [OracleComp.iterate_succ_bind, ProbOracleComp.run_bind, ProbComp.eval_bind, hstep k,
        PMF.pure_bind]
      exact ih
  have heval : ProbComp.eval ((BucketCounter.estimate p).run (membershipOracle f)) =
      PMF.pure (some ⟨[true], [false], true, 8, 0, 0⟩) := by
    rw [BucketCounter.estimate, hprep]
    simp only [ProbOracleComp.run_map, ProbComp.eval_map, BucketCounter.run, hiter 8, PMF.map,
      PMF.pure_bind]
    rfl
  have hbw : bucketWeight (fun x => signVal (f x)) (univ : Finset (Fin 1)) ∅ = 1 := by
    rw [bucketWeight_univ]
    have hfc : fourierCoeff (fun x : BitString 1 => signVal (f x)) ∅ = 1 := by
      simp [fourierCoeff, f, chi]
    rw [hfc]
    norm_num
  exact ⟨hprep, heval, by rw [hbw]; norm_num [tallyMean]⟩

/-- Even at `m = 0`, `BucketCounter.start` allocates 1 round and recovers exact weight `1` on
constant `f = false`. -/
example :
    let f : BooleanFunction 1 := fun _ => false
    (BucketCounter.start (univ : Finset (Fin 1)) ∅ 0).rounds = 1 ∧
      ProbComp.eval ((BucketCounter.start (univ : Finset (Fin 1)) ∅ 0).run.run
        (membershipOracle f)) = PMF.pure ⟨[true], [false], false, 1, 0, 0⟩ ∧
      tallyMean 1 0 = 1 := by
  intro f
  have hst : BucketCounter.start (univ : Finset (Fin 1)) ∅ 0 =
      ⟨[true], [false], false, 1, 1, 0⟩ := by
    have hu : indicatorList (univ : Finset (Fin 1)) = [true] := by decide
    have he : indicatorList (∅ : Finset (Fin 1)) = [false] := by decide
    simp only [BucketCounter.start, BucketCounter.population, hu, he]
    rfl
  refine ⟨by rw [hst], ?_, by norm_num [tallyMean]⟩
  rw [hst]
  have hdot : ∀ x : List Bool, listDot x [false] = false := by
    rintro (_ | ⟨b, xs⟩) <;> simp [listDot]
  simp only [BucketCounter.run, OracleComp.iterate_succ_bind, OracleComp.iterate_zero,
    BucketCounter.step, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
    ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind, ProbOracleComp.run_pure,
    BucketCounter.chooseWords, BucketCounter.tick, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, f, hdot, List.headD, Bool.xor_self, PMF.bind_const,
    PMF.pure_bind, Nat.sub_self]

/-- With equal-length masks representing `J = ∅` and `S = {0}` (`S ⊈ J`) at `a = 2, b = 1`,
`BucketCounter.estimate` runs 8 exhaustive rounds and recovers exact weight `0` for every `f`. -/
example (f : BooleanFunction 1) :
    ProbComp.eval ((BucketCounter.estimate ([false], [true], 2, 1)).run (membershipOracle f)) =
      PMF.pure (some ⟨[false], [true], true, 8, 0, 4⟩) ∧
      tallyMean 8 4 = bucketWeight (fun x => signVal (f x)) (∅ : Finset (Fin 1)) {0} := by
  have hprep : BucketCounter.prepare ([false], [true], 2, 1) =
      some ⟨[false], [true], true, 8, 8, 0⟩ := by
    simp only [BucketCounter.prepare, BucketCounter.population]
    rfl
  have hstep (r neg : ℕ) :
      ProbComp.eval ((BucketCounter.step ⟨[false], [true], true, 8, r + 1, neg⟩).run
        (membershipOracle f)) = PMF.pure ⟨[false], [true], true, 8, r,
          if ((r / 4).testBit 0 ^^ ((r % 4) / 2).testBit 0) then neg + 1 else neg⟩ := by
    simp only [BucketCounter.step, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_map, ProbOracleComp.run_query, membershipOracle, map_pure, pure_bind,
      ProbOracleComp.run_pure, BucketCounter.chooseWords, BucketCounter.indexed,
      BucketCounter.splice, BucketCounter.tick, lowBits, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.bind_const, listDot, List.length_singleton, Nat.add_sub_cancel,
      List.range_one, List.map_singleton, List.zipWith_cons_cons, Bool.false_and, Bool.not_false,
      Bool.true_and, Bool.false_or, Bool.and_true, List.zipWith_nil_left, List.foldl_cons,
      List.foldl_nil, List.headD, Bool.false_xor]
    congr 1
    cases Bool.eq_false_or_eq_true (f (ofList 1 [decide (r % 2 = 1)])) with
    | inl hfx =>
      cases h1 : decide (r / 4 % 2 = 1) <;> cases h2 : decide (r % 4 / 2 % 2 = 1) <;>
        simp [hfx, h1, h2]
    | inr hfx =>
      cases h1 : decide (r / 4 % 2 = 1) <;> cases h2 : decide (r % 4 / 2 % 2 = 1) <;>
        simp [hfx, h1, h2]
  have heval : ProbComp.eval ((BucketCounter.estimate ([false], [true], 2, 1)).run
      (membershipOracle f)) = PMF.pure (some ⟨[false], [true], true, 8, 0, 4⟩) := by
    rw [BucketCounter.estimate, hprep]
    simp only [ProbOracleComp.run_map, ProbComp.eval_map, BucketCounter.run]
    repeat (rw [OracleComp.iterate_succ_bind, ProbOracleComp.run_bind, ProbComp.eval_bind, hstep,
      PMF.pure_bind])
    simp only [OracleComp.iterate_zero, ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.map,
      PMF.pure_bind]
    rfl
  have hbw : bucketWeight (fun x => signVal (f x)) (∅ : Finset (Fin 1)) {0} = 0 := by
    dsimp only [bucketWeight]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [Finset.mem_filter, Finset.inter_empty] at hU
    exact absurd hU.2 (Finset.singleton_nonempty (0 : Fin 1)).ne_empty.symm
  exact ⟨heval, by rw [hbw]; norm_num [tallyMean]⟩

end CslibFrontierTests.KushilevitzMansourConcentrated
