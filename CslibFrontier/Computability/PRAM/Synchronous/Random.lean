/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Degree
public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Computability.QueryComplexity.Threshold

/-!
# Bounded error on synchronous CREW PRAMs

Draw a tape before seeing the input. On every input, even a wrong answer
must come from a legal execution almost surely. There are only finitely
many inputs, so we can discard a single null set and group the remaining
tapes by the Boolean function they compute. This argument allows arbitrary
tape spaces and correlated choices.

## Main results

* `RandomExecution.accept_eq_sum` expresses the acceptance probability as
  an average of deterministic truth tables. `RandomExecution.accept_lowDegree`
  bounds its degree by the same Fibonacci number as for a deterministic execution.
* `RandomExecution.advantage_le` bounds block sensitivity in terms of the
  advantage over guessing. `RandomExecution.blockSensitivity_le` uses the
  range of the acceptance probability to improve the constant.
* `RandomExecution.or_lower` and `RandomExecution.or_clog_le` give the finite
  and logarithmic bounds for OR with failure probability at most one third.

## References

[Dietzfelbinger, Kutyłowski and Reischuk][DietzfelbingerKutylowskiReischuk1994],
Section 6, Lemmas 6.2 and 6.4 and the proof of Theorem 6.6(a).
[Kutyłowski][Kutylowski1992], Sections 4 and 4.2, states the key lemma
using success probability at least $1/2 + δ$.
-/

public section

namespace Cslib.PRAM.Synchronous

open MeasureTheory BitString QueryComplexity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I Q W : Type} {n T : ℕ}

/-- A fixed tape determines a program on the whole input cube. -/
structure RandomExecution (μ : Measure Ω) [IsProbabilityMeasure μ] (I Q W : Type) (n T : ℕ) where
  /-- Program sampled independently of the input. -/
  machine : Ω → Machine I Q W
  /-- Candidate history on each tape. -/
  trace : Ω → Trace I Q W n
  /-- Includes exclusive writes even when the output is wrong. -/
  legal : ∀ x, ∀ᵐ ω ∂μ, (trace ω).Legal (machine ω) T x
  /-- Only the output bit needs to be measurable for each input. -/
  measurable : ∀ x, Measurable fun ω => (machine ω).out ((trace ω).cell T 0 x)

namespace RandomExecution

variable (r : RandomExecution μ I Q W n T)

/-- The deterministic truth table selected by one tape. -/
@[expose] def table (ω : Ω) : BooleanFunction n :=
  fun x => (r.machine ω).out ((r.trace ω).cell T 0 x)

/-- Acceptance probability on an individual input. -/
noncomputable def accept (x : BitString n) : ℝ := μ.real {ω | r.table ω x = true}

/-- Failure probability is at most `ε` separately on every input. -/
@[expose] def ErrorAtMost (f : BooleanFunction n) (ε : ℝ) : Prop :=
  ∀ x, μ.real {ω | r.table ω x ≠ f x} ≤ ε

/-- Mass of a truth table under the tape law. -/
@[expose] noncomputable def mass (g : BooleanFunction n) : ℝ := μ.real {ω | r.table ω = g}

/-- Every table of positive mass has a deterministic implementation (DKR Lemma 6.2). -/
theorem computes_of_mass_ne_zero {g : BooleanFunction n} (hg : r.mass g ≠ 0) :
    Computes T g := by
  have legal : ∀ᵐ ω ∂μ, ∀ x, (r.trace ω).Legal (r.machine ω) T x := ae_all_iff.mpr r.legal
  rw [mass, Ne, measureReal_eq_zero_iff] at hg
  obtain ⟨ω, hω, hlegal⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hg (ae_restrict_of_ae legal)
  exact ⟨I, Q, W, r.machine ω, ⟨r.trace ω, hlegal⟩, hω⟩

private theorem sum_mass (s : Finset (BooleanFunction n)) :
    ∑ g ∈ s, r.mass g = μ.real {ω | r.table ω ∈ s} := by
  have hm : Measurable r.table := measurable_pi_iff.mpr r.measurable
  exact sum_measureReal_preimage_singleton (μ := μ) (f := r.table) s
    (fun g _ => (measurableSet_singleton g).preimage hm)

/-- Grouping by truth tables accounts for all tapes (DKR Lemma 6.2). -/
theorem total_mass : ∑ g, r.mass g = 1 := by
  rw [r.sum_mass]
  simp

/-- The same mixture of truth tables works on all inputs (proof of DKR Lemma 6.4). -/
theorem accept_eq_sum :
    r.accept = ∑ g, r.mass g • (fun x => bitVal ℝ (g x)) := by
  classical
  funext x
  rw [Finset.sum_apply, accept,
    show {ω | r.table ω x = true} =
      {ω | r.table ω ∈ Finset.univ.filter fun g => g x = true} by ext; simp,
    ← r.sum_mass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  cases h : g x <;> simp [h]

/-- The acceptance probability inherits the deterministic degree bound. -/
theorem accept_lowDegree : r.accept ∈ lowDegree ℝ (Fin n) (Nat.fib (2 * T + 1)) := by
  rw [r.accept_eq_sum]
  apply sum_mem_lowDegree
  intro g _
  by_cases h : r.mass g = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (degree_le_iff_mem_lowDegree.mp
    (r.computes_of_mass_ne_zero h).degree_le)

/-- Acceptance probabilities belong to the unit interval. -/
theorem accept_mem_Icc (x : BitString n) : r.accept x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The pointwise error equals the distance from the correct bit. -/
theorem distance (f : BooleanFunction n) (x : BitString n) :
    |r.accept x - bitVal ℝ (f x)| = μ.real {ω | r.table ω x ≠ f x} := by
  obtain ⟨lo, hi⟩ := r.accept_mem_Icc x
  cases f x
  · rw [bitVal_false, sub_zero, abs_of_nonneg lo]
    simp [accept]
  · have hm : MeasurableSet {ω | r.table ω x = true} :=
      measurableSet_eq_fun (r.measurable x) measurable_const
    rw [bitVal_true, abs_of_nonpos (sub_nonpos.mpr hi), neg_sub,
      show {ω | r.table ω x ≠ true} = {ω | r.table ω x = true}ᶜ from rfl,
      measureReal_compl hm, probReal_univ]
    rfl

/-- The key lemma of Kutyłowski, Section 4.2, with advantage `δ` over guessing. -/
theorem advantage_le {f : BooleanFunction n} {δ : ℝ}
    (h : r.ErrorAtMost f (1 / 2 - δ)) :
    δ * blockSensitivity f ≤ (Nat.fib (2 * T + 1) : ℝ) ^ 2 := by
  have bound := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree
    r.accept_lowDegree (fun x => (r.distance f x).trans_le (h x))
  linarith

/-- The DKR argument using the range of the acceptance probability.
Here `ε` denotes failure probability. -/
theorem blockSensitivity_le {f : BooleanFunction n} {ε : ℝ}
    (h : r.ErrorAtMost f ε) (hε : 2 * ε < 1) :
    (1 - 2 * ε) * blockSensitivity f ≤ (2 - 2 * ε) * (Nat.fib (2 * T + 1) : ℝ) ^ 2 := by
  have approx (x) : |r.accept x - bitVal ℝ (f x)| ≤ ε := (r.distance f x).trans_le (h x)
  have range (x) : r.accept x ∈ Set.Icc (-(0 : ℝ)) (1 + 0) := by
    simpa using r.accept_mem_Icc x
  simpa using one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc
    r.accept_lowDegree approx range hε

/-- The range-sensitive Nisan–Szegedy inequality gives a factor of four at error 1/3. -/
theorem or_lower (h : r.ErrorAtMost (threshold n 1) (1 / 3)) :
    n ≤ 4 * Nat.fib (2 * T + 1) ^ 2 := by
  have bound := r.blockSensitivity_le h (by norm_num)
  rw [blockSensitivity_threshold_one_right] at bound
  exact_mod_cast (by linarith : (n : ℝ) ≤ 4 * (Nat.fib (2 * T + 1) : ℝ) ^ 2)

private theorem fib_le_pow (k : ℕ) : Nat.fib (k + 1) ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two, Nat.pow_succ]
    exact (Nat.add_le_add (Nat.fib_le_fib_succ.trans ih) ih).trans_eq (Nat.mul_two _).symm

/-- A base-two logarithmic lower bound, rounded up to whole steps. -/
theorem or_clog_le (h : r.ErrorAtMost (threshold n 1) (1 / 3)) :
    Nat.clog 2 n ≤ 4 * T + 2 := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, Nat.pow_add, Nat.mul_comm _ (2 ^ 2)]
  refine (r.or_lower h).trans (Nat.mul_le_mul_left 4 ?_)
  refine (Nat.pow_le_pow_left (fib_le_pow (2 * T)) 2).trans_eq ?_
  rw [← Nat.pow_mul, Nat.mul_comm _ 2, ← Nat.mul_assoc]

-- A necessary condition only. The bound rules out 101 bits in two steps.
private example (u : RandomExecution μ I Q W 101 2) :
    ¬u.ErrorAtMost (threshold 101 1) (1 / 3) := fun h =>
  (by decide : ¬101 ≤ 4 * Nat.fib (2 * 2 + 1) ^ 2) (u.or_lower h)

end RandomExecution

end Cslib.PRAM.Synchronous
