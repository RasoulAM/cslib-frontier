/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.MachineLearning.UniformLearning.LowDegreeTime
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.MultiSwitchingHastadTal
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.PolyTime

/-!
# Learning constant-depth circuits from uniform examples

Use one fixed exponent `b` to bound both circuit size and inverse accuracy.
Tal's tail estimate gives a cutoff proportional to `⌈log₂ n⌉^d`. The same
multi-tape machine computes this cutoff from the example width and trains
the Low-Degree Algorithm, with no degree parameter in the input.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.ac0Degree` is the cutoff for depth `d` and exponent `b`.
* `Cslib.MachineLearning.UniformLearning.ac0Votes` outputs signed parity votes for a batch.

## Main results

* `Cslib.MachineLearning.UniformLearning.computableInPolyTime_ac0Votes` certifies polynomial time in
  the encoded batch length.
* `Cslib.MachineLearning.UniformLearning.ac0Votes_time` bounds time by `n^(K ⌈log₂ n⌉^d)` for
  the prescribed number of examples.
* `Cslib.MachineLearning.UniformLearning.learns_ac0Votes` proves
  [O'Donnell, Theorem 4.31][ODonnell2014] at a batch size of `n^O((log n)^d)` for fixed `d` and `b`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §4.5, p. 106.
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993].
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning Circuits Circuits.Boolean Turing.MultiTapeTM
open Complexity.XORSAT
open scoped Complexity.XORSAT.Dense

variable {n d b t : ℕ}

/-- Fourier degree for depth `d` when `n^b` bounds the AND/OR cost and `4d/ε`. -/
@[expose] def ac0Degree (d b n : ℕ) : ℕ :=
  272 * (340 * b) ^ (d - 1) * b * (Nat.clog 2 n) ^ d

/-- Compute the degree from the input width, clip it to that width and train. -/
@[expose] def ac0Votes (d b : ℕ) (e : Dense.Input) : Dense.System :=
  lowDegreeVotes (min (ac0Degree d b e.width) e.width, e)

/-- For fixed depth and polynomial exponent a multi-tape machine writes
the hypothesis in polynomial time in the batch length. -/
theorem computableInPolyTime_ac0Votes (d b : ℕ) :
    ComputableInPolyTime (ac0Votes d b) Dense.encInput Dense.encSystem := by
  have hw : ComputableInPolyTime Dense.Input.width Dense.encInput encUnary := by polytime
  have ht : ComputableInPolyTime (ac0Degree d b) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const _)
      ((ComputableInPolyTime.unary_pow d).comp (.unary_clog_const 2))
  exact computableInPolyTime_lowDegreeVotes.comp
    ((ComputableInPolyTime.unary_min.comp ((ht.comp hw).prod hw)).prod .id')

private theorem batch_le (hn : 2 ≤ n) {ε : ℝ} (hb : 1 ≤ ε * n ^ b) :
    80 * (2 + ((n : ℝ) ^ t) ^ 2) ^ 2 / ε ≤ ((n ^ (4 * t + b + 10) : ℕ) : ℝ) := by
  have hε : 0 < ε := pos_of_mul_pos_left (zero_lt_one.trans_le hb) (by positivity)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1 : ℝ) ≤ ((n : ℝ) ^ t) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
  have hc : (720 : ℝ) ≤ (n : ℝ) ^ 10 :=
    le_trans (by norm_num : (720 : ℝ) ≤ 2 ^ 10) (by gcongr)
  rw [div_le_iff₀ hε, Nat.cast_pow, pow_add, pow_add]
  calc
    _ ≤ 80 * (3 * ((n : ℝ) ^ t) ^ 2) ^ 2 := by
      gcongr
      linarith
    _ = (n : ℝ) ^ (4 * t) * 720 * 1 := by
      rw [mul_comm 4 t, pow_mul]
      ring
    _ ≤ (n : ℝ) ^ (4 * t) * (n : ℝ) ^ 10 * (ε * n ^ b) := by gcongr
    _ = _ := by ring

private theorem degree_le (hn : 2 ≤ n) (hd : 1 ≤ d) {u : ℕ} (hu : u ≤ n ^ b)
    (hb : 1 ≤ b) :
    272 * (340 * max 1 (Nat.clog 2 (n ^ b))) ^ (d - 1) * max 1 (Nat.clog 2 u) ≤
      ac0Degree d b n := by
  have hl : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two hn
  have hc : max 1 (Nat.clog 2 (n ^ b)) ≤ b * Nat.clog 2 n :=
    max_le (Nat.mul_pos hb hl) (Nat.clog_pow_le_mul 2 n b)
  have hu' : max 1 (Nat.clog 2 u) ≤ b * Nat.clog 2 n :=
    (max_le_max le_rfl (Nat.clog_mono_right 2 hu)).trans hc
  calc
    _ ≤ 272 * (340 * (b * Nat.clog 2 n)) ^ (d - 1) * (b * Nat.clog 2 n) := by gcongr
    _ = ac0Degree d b n := by
      unfold ac0Degree
      rw [← mul_assoc 340, mul_pow, ← Nat.sub_add_cancel hd, Nat.add_sub_cancel, pow_succ]
      ring

/-- **Theorem 4.31** [O'Donnell][ODonnell2014]. For fixed positive depth and
polynomial bounds on size and inverse error, the batch-trained circuit has
error at most `ε` with probability at least `9/10`. Negations are free and the
AND/OR budget includes the output. The machine uses only the labeled batch. -/
theorem learns_ac0Votes (hd : 1 ≤ d) {ε : Accuracy}
    (hb : 4 * (d : ℝ) ≤ (ε : ℝ) * n ^ b) :
    let m := n ^ (4 * ac0Degree d b n + b + 10)
    SampleCircuitLearner.Learns (n := n) (Ω := fun _ => Unit) (m := fun _ => m)
      (fun _ _ e => spectrumCircuit n (ac0Votes d b (sampleSystem e)))
      {f | ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single f) ∧ C.depthWith Unbounded.andOrCost ≤ d ∧
          C.program.cost Unbounded.andOrCost ≤ n ^ b} ε := by
  intro m
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε : 0 < (ε : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (ε : ℝ) * n ^ b) (by positivity)
  have hn : 2 ≤ n := by
    by_contra! h
    have hle : (n : ℝ) ^ b ≤ 1 := pow_le_one₀ (by positivity)
      (by exact_mod_cast (by omega : n ≤ 1))
    linarith [mul_le_of_le_one_right hε.le hle, ε.property.2]
  have hb' : 1 ≤ b := by
    by_contra! h
    rw [show b = 0 by omega, pow_zero, mul_one] at hb
    linarith [ε.property.2]
  refine learns_lowDegreeVotes (t := ac0Degree d b n) hε (batch_le (b := b) hn (by linarith)) ?_
  rintro f ⟨C, hC, hdepth, hsize⟩
  have hu : ⌈2 * (d : ℝ) / ((ε : ℝ) / 2)⌉₊ ≤ n ^ b := by
    rw [Nat.ceil_le, Nat.cast_pow, div_le_iff₀ (by positivity)]
    linarith
  have he (x) : C.eval Unbounded.interpretation x 0 = f x := congrFun (hC x) 0
  have ht := Unbounded.sum_fourierCoeff_sq_le_of_andOrCost C hd hdepth hsize (half_pos hε)
  simp only [he] at ht
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) ht
  intro S hS
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (degree_le hn hd hu hb')
    (mem_filter.mp hS).2⟩

private theorem length_batch_le (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m)
    (e : LabeledSample (BitString n) Bool m) :
    (Dense.encInput (sampleSystem e)).length + 1 ≤ m * n ^ 5 := by
  rw [length_sampleSystem]
  calc
    _ ≤ m * (16 * n) := by nlinarith
    _ ≤ m * (n ^ 4 * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n
      (Nat.pow_le_pow_left hn 4))
    _ = _ := by rw [← pow_succ]

/-- The same machine on all batch widths runs in time `n^(K ⌈log₂ n⌉^d)`
for the sample schedule of Theorem 4.31. The constant depends only on
the depth and polynomial exponent. -/
theorem ac0Votes_time (d b : ℕ) :
    ∃ (T S : ℕ → ℕ) (K : ℕ),
      ComputableInTimeAndSpaceOfLength (ac0Votes d b) Dense.encInput Dense.encSystem T S ∧
      ∀ n : ℕ, 2 ≤ n → ∀ e : LabeledSample (BitString n) Bool (n ^ (4 * ac0Degree d b n + b + 10)),
        T (Dense.encInput (sampleSystem e)).length ≤ n ^ (K * (Nat.clog 2 n) ^ d) := by
  obtain ⟨T, S, hT, _, hM⟩ := (computableInPolyTime_ac0Votes d b).exists_bounds
  obtain ⟨c, r, h⟩ := polynomiallyBounded_iff_le.mp hT
  let A := 272 * (340 * b) ^ (d - 1) * b
  refine ⟨T, S, c + (4 * A + b + 15) * r, hM, ?_⟩
  intro n hn e
  have hc : c ≤ n ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hn c)
  have hl : 1 ≤ (Nat.clog 2 n) ^ d := Nat.one_le_pow _ _ (Nat.clog_pos one_lt_two hn)
  refine (h _).trans ((Nat.mul_le_mul hc (Nat.pow_le_pow_left
    (length_batch_le hn (Nat.one_le_pow _ _ (by omega)) e) r)).trans ?_)
  rw [← pow_add, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  change c + (4 * (A * (Nat.clog 2 n) ^ d) + b + 10 + 5) * r ≤ _
  nlinarith [Nat.mul_le_mul_right (c + (b + 15) * r) hl]

end Cslib.MachineLearning.UniformLearning
