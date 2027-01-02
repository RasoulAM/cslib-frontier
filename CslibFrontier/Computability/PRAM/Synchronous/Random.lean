/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Synchronous.Degree
public import CslibFrontier.Computability.PRAM.Synchronous.Sensitivity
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
  advantage over guessing.
* `RandomExecution.blockSensitivity_le` gives a sharper finite bound by counting
  changes under disjoint flips of input bits in a deterministic execution.
* `RandomExecution.or_lower` and `RandomExecution.or_clog_le` give the finite
  and logarithmic bounds for OR with failure probability at most one third.

## References

[Dietzfelbinger, Kutyłowski and Reischuk][DietzfelbingerKutylowskiReischuk1994],
Section 6, Lemmas 6.2 and 6.4.
[Kutyłowski][Kutylowski1992], Sections 4 and 4.2, states the key lemma
using success probability at least $1/2 + δ$.
[MacKenzie][MacKenzie1995], Theorem 8.1, gives the logarithmic lower bound
for fixed advantage. Our finite inequality uses a direct average over truth tables.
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

open Finset

/-- Among the positive-mass tables correct at `x`, take one with the fewest errors
on the indicated inputs. Restricting to these tables keeps mass at least `1 - ε`. -/
private theorem few_errors {f : BooleanFunction n} {ε : ℝ}
    (h : r.ErrorAtMost f ε) (hε : ε < 1) (x : BitString n)
    {ι : Type} (s : Finset ι) (test : ι → BitString n) :
    ∃ g, Computes T g ∧ g x = f x ∧
      (1 - ε) * ((s.filter fun i => g (test i) ≠ f (test i)).card : ℝ) ≤ s.card * ε := by
  classical
  let good := univ.filter fun g : BooleanFunction n => g x = f x ∧ r.mass g ≠ 0
  let misses (g : BooleanFunction n) := (s.filter fun i => g (test i) ≠ f (test i)).card
  have error (y : BitString n) :
      (∑ g : BooleanFunction n, if g y ≠ f y then r.mass g else 0) ≤ ε := by
    rw [← sum_filter, r.sum_mass]
    simpa using h y
  have total : 1 - ε ≤ ∑ g ∈ good, r.mass g := by
    rw [sub_le_iff_le_add, ← r.total_mass]
    refine le_trans ?_ (add_le_add_right (error x) _)
    unfold good
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro g _
    by_cases eq : g x = f x <;> by_cases nz : r.mass g = 0 <;> simp [eq, nz]
  have ne : good.Nonempty := by
    by_contra! empty
    rw [empty, sum_empty] at total
    exact (sub_pos.mpr hε).not_ge total
  obtain ⟨g, hg, best⟩ := exists_min_image good misses ne
  obtain ⟨ok, pos⟩ := (mem_filter.mp hg).2
  refine ⟨g, r.computes_of_mass_ne_zero pos, ok, ?_⟩
  calc
    _ ≤ (∑ a ∈ good, r.mass a) * (misses g : ℝ) :=
      mul_le_mul_of_nonneg_right total (Nat.cast_nonneg _)
    _ ≤ ∑ a ∈ good, r.mass a * (misses a : ℝ) := by
      rw [sum_mul]
      exact sum_le_sum fun a ha =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best a ha)) measureReal_nonneg
    _ ≤ ∑ a, r.mass a * (misses a : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun a _ _ => mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [misses, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      exact (sum_le_sum fun i _ => error (test i)).trans_eq (by simp)

/-- At most one block of a disjoint family can contain the initial output bit. -/
private theorem away_from_first (f : BooleanFunction n) :
    ∃ x F, IsSensitiveFamily f x F ∧ (∀ b ∈ F, ∀ i ∈ b, i.val ≠ 0) ∧
      blockSensitivity f ≤ F.card + 1 := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, size⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, by simp [IsSensitiveFamily]⟩ card
  rw [mem_sensitiveFamilies] at hF
  rw [blockSensitivity, hx, blockSensitivityAt, size]
  by_cases hit : ∃ b ∈ F, ∃ i ∈ b, i.val = 0
  · obtain ⟨b, hb, i, hi, zero⟩ := hit
    refine ⟨x, F.erase b, ⟨fun a ha => hF.1 a (mem_of_mem_erase ha),
      hF.2.subset (coe_subset.mpr (erase_subset _ _))⟩, ?_, ?_⟩
    · intro a ha j hj eq
      obtain ⟨ne, mem⟩ := mem_erase.mp ha
      have same : j = i := Fin.ext (eq.trans zero.symm)
      exact disjoint_left.mp (hF.2 mem hb ne) hj (same.symm ▸ hi)
    · exact (card_erase_add_one hb).symm.le
  · push Not at hit
    exact ⟨x, F, hF, hit, Nat.le_succ _⟩

/-- A finite bound for per-input failure probability `ε`. Drop the block meeting the
initial output bit before charging errors. On the remaining blocks each correct
answer forces a change in a table that was correct at the base input. -/
theorem blockSensitivity_le {f : BooleanFunction n} {ε : ℝ}
    (h : r.ErrorAtMost f ε) (hε : 2 * ε ≤ 1) :
    (1 - 2 * ε) * blockSensitivity f + ε ≤ (1 - ε) * sensitivityBound T := by
  obtain ⟨x, F, family, away, size⟩ := away_from_first f
  have small : ε < 1 := by linarith
  obtain ⟨g, impl, ok, cost⟩ := r.few_errors h small x F (fun b => flipBlock b x)
  let right (b : Block n) := g (flipBlock b x) = f (flipBlock b x)
  have hits : IsSensitiveFamily g x (F.filter right) := by
    refine ⟨?_, family.2.subset (coe_subset.mpr (filter_subset _ _))⟩
    intro b hb
    obtain ⟨mem, correct⟩ := mem_filter.mp hb
    unfold right at correct
    rw [IsSensitiveBlock, correct, ok]
    exact family.1 b mem
  -- Each of the remaining blocks either forces a change or costs one error.
  have cap := impl.card_sensitiveFamily_lt_of_avoids_first hits
    fun b hb => away b (mem_filter.mp hb).1
  have budget : (F.card : ℝ) + 1 ≤ sensitivityBound T +
      ((F.filter fun b => ¬right b).card : ℝ) := by
    have partition := card_filter_add_card_filter_not (s := F) right
    exact_mod_cast (by omega : F.card + 1 ≤ sensitivityBound T +
      (F.filter fun b => ¬right b).card)
  have upper : (blockSensitivity f : ℝ) ≤ F.card + 1 := by exact_mod_cast size
  linarith only [cost, mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr hε),
    mul_le_mul_of_nonneg_left budget (sub_nonneg.mpr small.le)]

/-- A necessary condition for OR at failure probability at most one third.
With two steps this permits at most thirteen bits. -/
theorem or_lower (h : r.ErrorAtMost (threshold n 1) (1 / 3)) :
    n + 1 ≤ 2 * sensitivityBound T := by
  have bound := r.blockSensitivity_le h (by norm_num)
  rw [blockSensitivity_threshold_one_right] at bound
  exact_mod_cast (by linarith : (n : ℝ) + 1 ≤ 2 * sensitivityBound T)

/-- A base-two logarithmic lower bound, rounded up to whole steps. -/
theorem or_clog_le (h : r.ErrorAtMost (threshold n 1) (1 / 3)) :
    Nat.clog 2 n ≤ 2 * T := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
  have bound := r.or_lower h
  match T with
  | 0 | 1 =>
    norm_num [sensitivityBound] at bound ⊢
    omega
  | t + 2 =>
    rw [sensitivityBound] at bound
    rw [pow_succ, pow_succ]
    omega

private example (u : RandomExecution μ I Q W 14 2) :
    ¬u.ErrorAtMost (threshold 14 1) (1 / 3) := fun h =>
  (by decide : ¬14 + 1 ≤ 2 * sensitivityBound 2) (u.or_lower h)

end RandomExecution

end Cslib.PRAM.Synchronous
