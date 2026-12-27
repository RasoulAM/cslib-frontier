/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.MachineLearning.UniformLearning.KushilevitzMansour.CircuitLearning
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.BooleanAnalysis.Affinity
import CslibFrontier.Logics.Propositional.DNF.HeavyCoefficient
import CslibFrontier.Tactic.PolyTime

/-!
# Weak learning from one heavy Fourier coefficient

Use Goldreich–Levin at threshold `1/q`. Take the first returned mask and use
the same sample to estimate its sign. The estimates hold simultaneously,
so the data-dependent choice of mask needs no new randomness.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.weakParityCode`
  outputs signed parity votes on at most one mask.

## Main results

* `Cslib.MachineLearning.UniformLearning.isOraclePPTOn_weakParityCode`
  gives polynomial time in `n` and `q`.
* `Cslib.MachineLearning.UniformLearning.weakParityCode_failure_le`
  gives advantage at least `1/(4q)` whenever
  some coefficient has magnitude at least `1/q`.
* `Cslib.MachineLearning.UniformLearning.weakParityCode_learns_dnf`
  applies this to a size-`s` DNF with `q = 4s`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Exercise 4.4, pp. 107–108.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Cslib.Probability Turing.MultiTapeTM Circuits
open Complexity.XORSAT Logic.PL
open scoped Complexity.XORSAT.Dense

private def firstVotes (p : List (List Bool) × List (List Bool × Bool)) : Dense.System :=
  compileVotes (p.1.take 1, p.2)

/-- Select a single mask from a search at threshold `1/q` and output
the signed votes estimating its coefficient. -/
noncomputable def weakParityCode (n q : ℕ) : FunctionOracleComp Unit Dense.System :=
  let d := 8 * q ^ 2
  firstVotes <$> querySpectrum n d (44 * d ^ 2 * (n + 2))

/-- The learner computes the two budgets from unary `n` and `q`. -/
theorem isOraclePPTOn_weakParityCode :
    IsOraclePPTOn (encProd encUnary encUnary) Dense.encSystem
      (fun p => weakParityCode p.1 p.2) := by
  apply IsOraclePPTOn.preprocess (prepare := fun p : ℕ × ℕ =>
    let d := 8 * p.2 ^ 2
    (p.1, d, 44 * d ^ 2 * (p.1 + 2))) (middle := encSearchParams)
    (program := fun p => firstVotes <$> querySpectrum p.1 p.2.1 p.2.2)
  · apply isOraclePPTOn_querySpectrum.map
    unfold firstVotes
    apply computableInPolyTime_compileVotes.comp
    polytime
  · unfold encSearchParams
    simp only [sq]
    polytime

variable {n q s : ℕ}

private theorem error_le_of_heavy {f : BooleanFunction n} {S : Finset (Fin n)} {c t : ℝ}
    (hh : t < |fourierCoeff (fun x => signVal (f x)) S|)
    (he : |c - fourierCoeff (fun x => signVal (f x)) S| ≤ t) :
    uniformError f (signRound fun x => c * chi ℝ S x) ≤ 1 / 2 - t / 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp only [zero_sub, abs_neg] at he; exact hh.not_ge he
  let b := decide (c < 0)
  have hsign : (signRound fun x => c * chi ℝ S x) = fun x => b ^^ parityOn S x := by
    funext x
    rw [signRound_apply, chi_eq_signVal_parityOn]
    rcases lt_or_gt_of_ne hc with h | h <;> cases parityOn S x <;> simp [b, h, h.not_gt]
  rw [hsign, uniformError_comm, uniformError]
  have h := fourierCoeff_signVal_eq_signVal_mul f b S
  rw [mul_div_assoc] at h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · rw [show signVal b = -1 by simp [b, hneg]] at h
    rcases lt_abs.mp hh with h' | h' <;> linarith [(abs_le.mp he).1]
  · rw [show signVal b = 1 by simp [b, hpos.not_gt]] at h
    rcases lt_abs.mp hh with h' | h' <;> linarith [(abs_le.mp he).2]

/-- One Fourier coefficient of magnitude at least `1/q` suffices for
advantage `1/(4q)` using membership queries. -/
theorem weakParityCode_failure_le (f : BooleanFunction n) (hq : 1 ≤ q)
    (hf : ∃ S, 1 / (q : ℝ) ≤ |fourierCoeff (fun x => signVal (f x)) S|) :
    (ProbComp.eval ((weakParityCode n q).run (membershipOracle f))).toOuterMeasure
      {code | 1 / 2 - 1 / (4 * (q : ℝ)) <
        uniformError f (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0)} ≤
      ENNReal.ofReal (1 / 10) := by
  let d := 8 * q ^ 2
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : (1 / (q : ℝ)) ^ 2 * d = 8 := by
    unfold d
    push_cast
    field_simp
  have hd' : 0 < d := by unfold d; positivity
  rw [weakParityCode, ProbOracleComp.run_map, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  simp_rw [← not_le]
  refine querySpectrum_failure_le (d := d) f (by positivity : (0 : ℝ) < 1 / q)
    (by rw [hd]; norm_num) (by intro; rw [hd]; norm_num) le_rfl (fun p =>
    uniformError f (fun x => (spectrumCircuit n (firstVotes p)).eval Boolean.interpretation x 0)
      ≤ 1 / 2 - 1 / (4 * (q : ℝ))) ?_
  rintro L e ⟨T, hp, hin, hout, _⟩ ha
  obtain ⟨A, hA⟩ := hf
  have hm : indicatorList A ∈ L := hp.mem_iff.mpr
    (List.mem_map.mpr ⟨A, mem_toList.mpr (hin A hA), rfl⟩)
  cases L with
  | nil => simp at hm
  | cons w ws =>
    obtain ⟨S, hs, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp List.mem_cons_self)
    have hperm : ([indicatorList S] : List (List Bool)).Perm
        (({S} : Finset _).toList.map indicatorList) := by simp
    unfold firstVotes
    simp only [List.take_succ_cons, List.take_zero]
    rw [eval_compileVotes {S} hperm e (by positivity)]
    simp only [sum_singleton]
    rw [show (1 : ℝ) / (4 * q) = 1 / q / 2 / 2 by ring]
    refine error_le_of_heavy (hout S (mem_toList.mp hs)) ((ha S).trans ?_)
    unfold d
    push_cast
    field_simp
    nlinarith

/-- **Exercise 4.4(b)** [O'Donnell][ODonnell2014]. For every DNF of size at
most `s` the query learner achieves error at most `1/2 − 1/(16s)` with
probability at least `9/10`. The learner receives no formula or mask. -/
theorem weakParityCode_learns_dnf (f : BooleanFunction n) (hs : 1 ≤ s)
    (hf : ∃ φ : DNF (Fin n), φ.length ≤ s ∧ ∀ x, φ.eval x = f x) :
    (ProbComp.eval ((weakParityCode n (4 * s)).run (membershipOracle f))).toOuterMeasure
      {code | 1 / 2 - 1 / (16 * (s : ℝ)) <
        uniformError f (fun x => (spectrumCircuit n code).eval Boolean.interpretation x 0)} ≤
      ENNReal.ofReal (1 / 10) := by
  obtain ⟨φ, hlen, he⟩ := hf
  obtain ⟨S, _, h⟩ := φ.exists_heavy_fourierCoeff hs hlen
  simp_rw [he] at h
  simpa only [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num]
    using weakParityCode_failure_le f (by omega : 1 ≤ 4 * s)
      ⟨S, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using h⟩

end Cslib.MachineLearning.UniformLearning
