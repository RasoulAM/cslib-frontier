/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSearchPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.SetCover.Gap
import CslibFrontier.Computability.Complexity.FineGrained.GapHittingSet
import CslibFrontier.Computability.Complexity.FineGrained.GapVertexCover
import CslibFrontier.Computability.Complexity.Problems.SetCover.IncidenceDual
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Candidate-count lower bounds for gap Set Cover

The incidence dual of a graph's edge system has one candidate per declared vertex entry and
one ground element per proper edge entry. Meeting every edge is equivalent to covering that
ground set. The output is always coverable, so both sides of the budgeted gap transfer with
linear growth in the number of candidates.
Deduplicating the ground labels of a two-uniform Hitting Set instance before dualizing makes
each dual ground element belong to exactly two candidate entries. This preserves all feasible
budgets and does not increase the candidate count.

An approximate cover separates the two sides of the gap by a polynomial-time validity and
size test. The search algorithm receives only the set system.

## Main definitions

* `Cslib.Complexity.ApproximatesSetCoverInPowerExpTime`: a time bound for approximate Set Cover
  search on coverable systems.

## Main results

* `Cslib.Complexity.gapSetCover_power_lower_bounds`: deterministic and bounded-error lower
  bounds under SH and randomized SH in the number of candidate sets.
* `Cslib.Complexity.setCover_approximation_power_lower_bounds`: the corresponding search
  approximation lower bounds.
* `Cslib.Complexity.gapSetCover_frequencyTwo_power_lower_bounds` and
  `Cslib.Complexity.setCover_frequencyTwo_approximation_power_lower_bounds`: the bounds when
  each ground element belongs to exactly two candidate entries.
* `Cslib.Complexity.exists_gapSetCover_frequencyTwo_power_lower_bounds` and
  `Cslib.Complexity.exists_setCover_frequencyTwo_approximation_power_lower_bounds`: the
  frequency-two bounds approaching ratio `17/16` with a gap-dependent range of powers.

## References

* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972], p. 98, for the Node Cover
  to Set Covering incidence reduction.
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Theorem 6.5, for the
  perfect-completeness Max-E3SAT gap behind the sharper Hitting Set bounds.
* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, Corollary 5.1
  and Theorem 7.1(b), for the Max-3SAT gap and its randomized transfer framework.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- At ratio `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic gap Set Cover solvers and
randomized SH excludes bounded-error solvers at every positive exponent power below one in
the number of candidate sets. The clock allows polynomial overhead in the full encoding. -/
theorem gapSetCover_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapSetCover (1 + 1 / (3 * 2 ^ 78)))
      encSetCover ErrorModel.deterministic (fun x => x.system.sets.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapSetCover (1 + 1 / (3 * 2 ^ 78)))
      encSetCover ErrorModel.bounded (fun x => x.system.sets.length) p) := by
  let r : ℝ := 1 + 1 / (3 * 2 ^ 78)
  obtain ⟨hy, hn⟩ := VertexCover.mapsTo_toSetCover_gap r
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime (GapSetCover r)
      encSetCover E (fun x => x.system.sets.length) p) :
      SolvesWithErrorInPowerExpTime (GapVertexCover r)
        encVertexCoverInstance E (fun x => x.graph.vertices.length) p :=
    h.of_polyTime_linear_promiseReduction (HittingSet.computableInPolyTime_toSetCover.comp
      VertexCover.computableInPolyTime_toGapHittingSet) hy hn (K := 1) (fun x => by
        simp [HittingSet.toSetCover, VertexCover.toGapHittingSet, SetSystem.incidenceDual,
          VertexCover.edgeSetSystem]) hp.le
  obtain ⟨hdet, hrand⟩ := gapVertexCover_power_lower_bounds hp hp'
  exact ⟨fun h hsolver => hdet h (pullback hsolver), fun h hsolver => hrand h (pullback hsolver)⟩

private def dedupGround (x : HittingSetInstance) : HittingSetInstance :=
  {x with system := {x.system with ground := x.system.ground.dedup}}

private theorem computableInPolyTime_dedupGround :
    ComputableInPolyTime dedupGround encHittingSet encHittingSet := by
  fun_prop [dedupGround]

private theorem mem_HittingSet_dedupGround_iff (x : HittingSetInstance) :
    dedupGround x ∈ HittingSet ↔ x ∈ HittingSet := by
  simp only [mem_HittingSet_iff, dedupGround, List.mem_dedup]

private theorem isTwoUniform_dedupGround {x : HittingSetInstance} (h : x.system.IsTwoUniform) :
    (dedupGround x).system.IsTwoUniform := by
  intro A hA
  obtain ⟨hlen, hn, hsub⟩ := h A hA
  exact ⟨hlen, hn, fun _ hu => List.mem_dedup.mpr (hsub hu)⟩

private theorem exists_mem_HittingSet_of_twoUniform {S : SetSystem} (h : S.IsTwoUniform) :
    ∃ k, (⟨S, k⟩ : HittingSetInstance) ∈ HittingSet := by
  refine ⟨S.ground.toFinset.card, (mem_HittingSet_iff _).2
    ⟨S.ground.toFinset, fun _ hu => List.mem_toFinset.mp hu, le_rfl, ?_⟩⟩
  intro A hA
  obtain ⟨hlen, _, hsub⟩ := h A hA
  have hpos : 0 < A.length := by simp [hlen]
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil A (List.ne_nil_of_length_pos hpos)
  exact ⟨u, List.mem_toFinset.mpr (hsub hu), hu⟩

private theorem gapSetCover_frequencyTwo_bounds_of_gap {r p : ℝ} (hp : 0 ≤ p)
    (hsource :
      let R := (GapHittingSet r).restrict {x | x.system.IsTwoUniform}
      (SH → ¬SolvesWithErrorInPowerExpTime R encHittingSet ErrorModel.deterministic
        (fun x => x.system.ground.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime R encHittingSet ErrorModel.bounded
        (fun x => x.system.ground.length) p)) :
    let Q := (GapSetCover r).restrict {x | x.system.IsFrequencyTwo}
    (SH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.deterministic
      (fun x => x.system.sets.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.bounded
      (fun x => x.system.sets.length) p) := by
  let Q := (GapSetCover r).restrict {x | x.system.IsFrequencyTwo}
  let R := (GapHittingSet r).restrict {x | x.system.IsTwoUniform}
  have hfreq {x : HittingSetInstance} (hx : x.system.IsTwoUniform) :
      (HittingSet.toSetCover (dedupGround x)).system.IsFrequencyTwo :=
    (isTwoUniform_dedupGround hx).isFrequencyTwo_incidenceDual (List.nodup_dedup _)
  have hy : Set.MapsTo (HittingSet.toSetCover ∘ dedupGround) R.yes Q.yes := by
    intro x hx
    refine ⟨mem_yes_GapSetCoverFn.2 (mem_SetCover_iff_optCoverSize.1 ?_), hfreq hx.2⟩
    exact (HittingSet.toSetCover_mem_iff _).2 ((mem_HittingSet_dedupGround_iff x).2 hx.1)
  have hn : Set.MapsTo (HittingSet.toSetCover ∘ dedupGround) R.no Q.no := by
    intro x hx
    refine ⟨HittingSet.toSetCover_mem_no_gap ?_
      (exists_mem_HittingSet_of_twoUniform (isTwoUniform_dedupGround hx.2)), hfreq hx.2⟩
    exact ⟨hx.1.1, fun b hb => hx.1.2 b ((mem_HittingSet_dedupGround_iff ⟨x.system, b⟩).1 hb)⟩
  have pullback {E : ErrorModel} (h : SolvesWithErrorInPowerExpTime Q encSetCover E
      (fun x => x.system.sets.length) p) :
      SolvesWithErrorInPowerExpTime R encHittingSet E (fun x => x.system.ground.length) p :=
    h.of_polyTime_linear_promiseReduction (HittingSet.computableInPolyTime_toSetCover.comp
      computableInPolyTime_dedupGround) hy hn (K := 1) (fun x => by
        simpa [HittingSet.toSetCover, SetSystem.incidenceDual, dedupGround] using
          (List.dedup_sublist x.system.ground).length_le.trans (Nat.le_succ _)) hp
  exact ⟨fun hSH h => hsource.1 hSH (pullback h), fun hrSH h => hsource.2 hrSH (pullback h)⟩

/-- Gap Set Cover has the same candidate-count lower bounds when every ground element belongs
to exactly two candidate entries. -/
theorem gapSetCover_frequencyTwo_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let Q := (GapSetCover (1 + 1 / (3 * 2 ^ 78))).restrict {x | x.system.IsFrequencyTwo}
    (SH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.deterministic
      (fun x => x.system.sets.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.bounded
      (fun x => x.system.sets.length) p) :=
  gapSetCover_frequencyTwo_bounds_of_gap hp.le (gapHittingSet_twoUniform_power_lower_bounds hp hp')

/-- For each `ε ∈ (0, 1/8)`, frequency-two Set Cover at gap ratio `17/16 - ε/2` has
deterministic and bounded-error lower bounds under SH and randomized SH, respectively. One
positive integer `d` works for all powers `0 < p < 1/d` of the candidate-list length. -/
theorem exists_gapSetCover_frequencyTwo_power_lower_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let Q := (GapSetCover (17 / 16 - ε / 2)).restrict {x | x.system.IsFrequencyTwo}
      (SH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.deterministic
        (fun x => x.system.sets.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.bounded
        (fun x => x.system.sets.length) p) := by
  obtain ⟨d, hd, hlower⟩ := exists_gapHittingSet_twoUniform_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => gapSetCover_frequencyTwo_bounds_of_gap hp.le (hlower p hp hdp)⟩

/-- On each system in `D`, return a list of binary candidate indices that covers the system
and has length at most `ρ` times optimum. The default domain is the coverable systems. The time
bound measures the number of candidate entries, allows polynomial encoding overhead, and holds
on every seed. -/
@[expose] def ApproximatesSetCoverInPowerExpTime (ρ ε p : ℝ)
    (D : Set SetSystem := {S | S.Coverable}) : Prop :=
  SearchesWithErrorInPowerExpTime D
    (fun S I => S.isCoverList I = true ∧ (I.length : ℝ) ≤ ρ * S.optCoverSize)
    encSetSystem (encList encNat) ε (fun S => S.sets.length) p

private theorem ApproximatesSetCoverInPowerExpTime.solves_gap_of_subset {ρ r p : ℝ} {E : ErrorModel}
    {Q : PromiseProblem SetCoverInstance} {D : Set SetSystem}
    (hy : Q.yes ⊆ (GapSetCover r).yes) (hn : Q.no ⊆ (GapSetCover r).no)
    (hD : ∀ x ∈ Q.yes, x.system ∈ D) (hρ : ρ < r)
    (h : ApproximatesSetCoverInPowerExpTime ρ E.yesErr p D) :
    SolvesWithErrorInPowerExpTime Q encSetCover E
      (fun x => x.system.sets.length) p := by
  by_cases hnr : r ≤ 0
  · refine ⟨0, 1, fun _ => 0, fun _ => true, _, _, _, _, 4,
      ComputableInOWithOutput.constZero 0, ComputableInOWithOutput.constZero true, ?_, ?_, ?_⟩
    · intro x w hw
      change w.length = 0 at hw
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul, pow_one, length_encProd,
        encBits_apply, hw, add_zero]
      push_cast
      linarith
    · intro x _
      simp [acceptCount_false, E.yesErr_nonneg]
    · intro x hx
      obtain ⟨_, _, hstrict⟩ := mem_no_GapSetCoverFn.1 (hn hx)
      exact ((mul_nonpos_of_nonpos_of_nonneg hnr (Nat.cast_nonneg _)).not_gt
        ((Nat.cast_nonneg _).trans_lt hstrict)).elim
  have hr := lt_of_not_ge hnr
  obtain ⟨a, b, hb, hlow, hhigh⟩ := exists_nat_div_nat_btwn hr (max_lt hr hρ)
  let test (x : SetCoverInstance × List ℕ) :=
    x.1.system.isCoverList x.2 && decide (b * x.2.length ≤ a * x.1.budget)
  have htest : ComputableInPolyTime test (encProd encSetCover (encList encNat)) encBool := by
    have hlength := ComputableInPolyTime.length_list_binary' (ComputableInPolyTime.snd
      encSetCover (encList encNat))
    unfold test
    fun_prop
  have hscore (x : SetCoverInstance) (I : List ℕ) :
      b * I.length ≤ a * x.budget ↔ (I.length : ℝ) ≤ (a : ℝ) / b * x.budget := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hb), ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [mul_comm (b : ℝ)]
  have hsearch := SearchesWithErrorInPowerExpTime.of_polyTime_linear_preprocessing
    (μ := fun x : SetCoverInstance => x.system.sets.length)
    (encSetCover_system_polyTime ComputableInPolyTime.id') (K := 1) (fun _ => by simp) h
  refine hsearch.solvesWithError hD htest ?_ ?_
  · intro x hx I hI
    have hopt : (x.system.optCoverSize : ℝ) ≤ x.budget :=
      Nat.cast_le.mpr (mem_yes_GapSetCoverFn.1 (hy hx)).2
    refine Bool.and_eq_true_iff.mpr ⟨hI.1, decide_eq_true ((hscore x I).2 ?_)⟩
    calc
      (I.length : ℝ) ≤ ρ * x.system.optCoverSize := hI.2
      _ ≤ max 0 ρ * x.system.optCoverSize :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ max 0 ρ * x.budget := mul_le_mul_of_nonneg_left hopt (le_max_left _ _)
      _ ≤ (a : ℝ) / b * x.budget :=
        mul_le_mul_of_nonneg_right hlow.le (Nat.cast_nonneg _)
  · intro x hx I
    rw [← Bool.not_eq_true]
    intro ht
    obtain ⟨_, hopt, hstrict⟩ := mem_no_GapSetCoverFn.1 (hn hx)
    obtain ⟨hcover, hbudget⟩ := Bool.and_eq_true_iff.mp ht
    have hpos : (0 : ℝ) < x.budget := (Nat.cast_nonneg _).lt_of_ne fun hzero => by
      simp [← hzero] at hstrict
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hhigh hpos))
      (hopt.trans ((Nat.cast_le.mpr (SetSystem.optCoverSize_le_length_of_isCoverList hcover)).trans
        ((hscore x I).1 (of_decide_eq_true hbudget))))

/-- Check a returned cover and compare its length with a rational threshold times the
decision instance's budget. Strict separation gives no false positives on the no side. -/
theorem ApproximatesSetCoverInPowerExpTime.solves_gap {ρ r p : ℝ} {E : ErrorModel}
    (hρ : ρ < r)
    (h : ApproximatesSetCoverInPowerExpTime ρ E.yesErr p) :
    SolvesWithErrorInPowerExpTime (GapSetCover r) encSetCover E
      (fun x => x.system.sets.length) p :=
  h.solves_gap_of_subset (Set.Subset.rfl) (Set.Subset.rfl)
    (fun _ hx => (mem_yes_GapSetCoverFn.1 hx).1) hρ

/-- For a ratio strictly below `1 + 1 / (3 * 2 ^ 78)`, SH excludes deterministic Set Cover
approximation and randomized SH excludes bounded-error approximation at every positive
power below one in the number of candidate entries. -/
theorem setCover_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬ApproximatesSetCoverInPowerExpTime ρ 0 p) ∧
    (rSH → ¬ApproximatesSetCoverInPowerExpTime ρ (1 / 3) p) := by
  obtain ⟨hdet, hrand⟩ := gapSetCover_power_lower_bounds hp hp'
  exact ⟨fun hSH h => hdet hSH (h.solves_gap hρ),
    fun hSH h => hrand hSH (h.solves_gap hρ)⟩

private theorem setCover_frequencyTwo_approximation_bounds_of_gap {ρ r p : ℝ} (hρ : ρ < r)
    (hsource :
      let Q := (GapSetCover r).restrict {x | x.system.IsFrequencyTwo}
      (SH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.deterministic
        (fun x => x.system.sets.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime Q encSetCover ErrorModel.bounded
        (fun x => x.system.sets.length) p)) :
    let D : Set SetSystem := {S | S.IsFrequencyTwo}
    (SH → ¬ApproximatesSetCoverInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesSetCoverInPowerExpTime ρ (1 / 3) p D) := by
  have solve {E : ErrorModel}
      (h : ApproximatesSetCoverInPowerExpTime ρ E.yesErr p {S | S.IsFrequencyTwo}) :
      SolvesWithErrorInPowerExpTime
        ((GapSetCover r).restrict {x | x.system.IsFrequencyTwo})
        encSetCover E (fun x => x.system.sets.length) p :=
    h.solves_gap_of_subset (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx => hx.2) hρ
  exact ⟨fun hSH h => hsource.1 hSH (solve h), fun hrSH h => hsource.2 hrSH (solve h)⟩

/-- The Set Cover search lower bounds hold when the guarantee is needed only on systems where
each ground element belongs to exactly two candidate entries. -/
theorem setCover_frequencyTwo_approximation_power_lower_bounds {ρ p : ℝ}
    (hρ : ρ < 1 + 1 / (3 * 2 ^ 78)) (hp : 0 < p) (hp' : p < 1) :
    let D : Set SetSystem := {S | S.IsFrequencyTwo}
    (SH → ¬ApproximatesSetCoverInPowerExpTime ρ 0 p D) ∧
    (rSH → ¬ApproximatesSetCoverInPowerExpTime ρ (1 / 3) p D) :=
  setCover_frequencyTwo_approximation_bounds_of_gap hρ (gapSetCover_frequencyTwo_power_lower_bounds
    hp hp')

/-- For each factor `ρ < 17/16`, some positive integer `d` gives deterministic and bounded-error
lower bounds under SH and randomized SH for returning a `ρ`-approximate cover on frequency-two
systems. The bounds hold at every power `0 < p < 1/d` of the candidate-list length. -/
theorem exists_setCover_frequencyTwo_approximation_power_lower_bounds {ρ : ℝ} (hρ : ρ < 17 / 16) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℝ, 0 < p → (d : ℝ) * p < 1 →
      let D : Set SetSystem := {S | S.IsFrequencyTwo}
      (SH → ¬ApproximatesSetCoverInPowerExpTime ρ 0 p D) ∧
      (rSH → ¬ApproximatesSetCoverInPowerExpTime ρ (1 / 3) p D) := by
  let ε := min (1 / 16 : ℝ) (17 / 16 - ρ)
  have hε : 0 < ε := lt_min (by norm_num) (sub_pos.mpr hρ)
  have hε1 : ε < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap : ρ < 17 / 16 - ε / 2 := by
    have hεle : ε ≤ 17 / 16 - ρ := min_le_right _ _
    linarith
  obtain ⟨d, hd, hlower⟩ := exists_gapSetCover_frequencyTwo_power_lower_bounds hε hε1
  exact ⟨d, hd, fun p hp hdp => setCover_frequencyTwo_approximation_bounds_of_gap hgap
    (hlower p hp hdp)⟩

end Cslib.Complexity
