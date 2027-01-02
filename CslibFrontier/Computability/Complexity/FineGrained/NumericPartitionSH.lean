/-
Copyright (c) 2026 Erik Demaine, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.IntegerProgramming
public import CslibFrontier.Computability.Complexity.Problems.JobSequencing
public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Problems.SubsetSum
import CslibFrontier.Computability.Complexity.FineGrained.LinearSatisfiabilityTransfer
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

/-!
# Fine-grained SH and rSH lower bounds for numeric, partitioning, and cut problems

Under the deterministic Satisfiability Hypothesis (`Cslib.Complexity.SH`) and its bounded-error
randomized counterpart (`Cslib.Complexity.rSH`), linear-size polynomial-time reductions from
width-three SAT rule out fixed power savings below one in the exponent of the running time, up to
polynomial overhead in the native binary encoded input length
[MITHardnessGroup2026SH, v2, §3, Theorem 3.1] [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(b)].

## Scope

This module uses `Cslib.Complexity.power_lower_bounds_of_linear_reduction` to transfer `SH` and
`rSH` through the same linear-size polynomial-time reduction for each of seven classic numeric,
partitioning, scheduling, and cut problems
(every lower bound holds on the sharp range `0 < p < 1` for the joint measure, implying any
single-coordinate specialization via `DecidableInPowerExpTime.mono_measure` and
`SolvesWithErrorInPowerExpTime.mono_measure`):

* `SubsetSum` (`Cslib.Complexity.ThreeSAT.toSubsetSum`): item count plus target bit-length.
* `Partition` (`Cslib.Complexity.SubsetSum.toPartition`): list length plus total-sum bit-length.
* `Knapsack` (`Cslib.Complexity.SubsetSum.toKnapsack`): item count plus capacity and goal
  bit-lengths.
* `ZeroOneIP` (`Cslib.Complexity.SubsetSum.toZeroOneIP`): equation count plus total coefficient
  entries.
* `JobSequencing` (`Cslib.Complexity.SubsetSum.toJobSequencing`): job count plus penalty-bound
  bit-length.
* Unweighted `SimpleMaxCut` (`Cslib.Complexity.toSimpleMaxCut` composed with
  `Cslib.Complexity.toNAEEUThreeSAT` and `Cslib.Complexity.toPositiveOneInExactThreeSATThree`):
  declared vertices plus edges.
* Weighted `MaxCut` (assigning unit weight `1` to each edge of `Cslib.Complexity.toSimpleMaxCut`):
  distinct endpoint vertices plus weighted edges.

## Main results

* `Cslib.Complexity.SH.not_decidableInPowerExpTime_SubsetSum` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SubsetSum`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_Partition` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Partition`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_Knapsack` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_Knapsack`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_ZeroOneIP` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_JobSequencing` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_JobSequencing`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_SimpleMaxCut` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_SimpleMaxCut`.
* `Cslib.Complexity.SH.not_decidableInPowerExpTime_MaxCut` and
  `Cslib.Complexity.rSH.not_solvesWithErrorInPowerExpTime_MaxCut`.

## References

* [MIT Hardness Group, *ETH is Dead, Long Live SH*][MITHardnessGroup2026SH], v2, §3, Theorem 3.1
  and §7, Theorem 7.1(b).
* [R. M. Karp, *Reducibility among combinatorial problems*][Karp1972].
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013].
* [M. R. Garey and D. S. Johnson, *Computers and Intractability*][GareyJohnson1979].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak07].
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

/-! ### Quantitative bounds on Sipser's digit construction -/

private theorem length_digitNumbers (φ : CNF ℕ) :
    (ThreeSAT.digitNumbers φ).length = 2 * (φ.numVars + φ.length) := by
  unfold ThreeSAT.digitNumbers
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, CNF.length_distinctVars]
  omega

private theorem eight_pow_eq (k : ℕ) : 8 ^ k = 2 ^ (3 * k) := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]

private theorem size_digitTarget_le (φ : CNF ℕ) :
    (ThreeSAT.digitTarget φ).size ≤ 3 * (φ.numVars + φ.length) := by
  rw [Nat.size_le, ← eight_pow_eq, ← CNF.length_distinctVars]
  exact ThreeSAT.digitTarget_lt

private theorem sum_digitNumbers_lt (φ : CNF ℕ) :
    (ThreeSAT.digitNumbers φ).sum < 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
  let s := φ.numVars + φ.length
  have hle : (ThreeSAT.digitNumbers φ).sum ≤ (ThreeSAT.digitNumbers φ).length * 2 ^ (3 * s) :=
    (List.sum_le_length_nsmul _ _ fun a ha => by
      have hlt : a < 8 ^ (φ.distinctVars.length + φ.length) := ThreeSAT.lt_of_mem_digitNumbers ha
      rw [CNF.length_distinctVars, eight_pow_eq] at hlt
      exact hlt.le).trans_eq (smul_eq_mul ..)
  have hlen : 2 * s < 2 ^ (s + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
  calc
    (ThreeSAT.digitNumbers φ).sum ≤ 2 * s * 2 ^ (3 * s) := by
      simpa [length_digitNumbers, s] using hle
    _ < 2 ^ (s + 1) * 2 ^ (3 * s) := Nat.mul_lt_mul_of_pos_right hlen (Nat.two_pow_pos _)
    _ = 2 ^ (4 * s + 1) := by
      rw [← pow_add]
      congr 1
      omega

private theorem toSubsetSum_bounds (φ : CNF ℕ) :
    (ThreeSAT.toSubsetSum φ).numbers.length ≤ 2 * (φ.numVars + φ.length) ∧
      (ThreeSAT.toSubsetSum φ).target.size ≤ 3 * (φ.numVars + φ.length) + 1 ∧
      (ThreeSAT.toSubsetSum φ).numbers.sum < 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
  unfold ThreeSAT.toSubsetSum
  split_ifs with h
  · refine ⟨(length_digitNumbers φ).le, ?_, sum_digitNumbers_lt φ⟩
    exact (size_digitTarget_le φ).trans (Nat.le_succ _)
  · refine ⟨by simp, ?_, ?_⟩
    · simp only [Nat.size_one]
      omega
    · simp only [List.sum_nil]
      exact Nat.two_pow_pos _

private theorem toSubsetSum_target_lt (φ : CNF ℕ) :
    (ThreeSAT.toSubsetSum φ).target < 2 ^ (3 * (φ.numVars + φ.length) + 1) :=
  Nat.size_le.mp (toSubsetSum_bounds φ).2.1

private theorem toSubsetSum_mem_iff_sat {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    φ ∈ SAT ↔ ThreeSAT.toSubsetSum φ ∈ SubsetSum :=
  ⟨fun h => (ThreeSAT.toSubsetSum_mem_iff φ).mpr ⟨hφ, h⟩,
    fun h => ((ThreeSAT.toSubsetSum_mem_iff φ).mp h).2⟩

private theorem toSubsetSum_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    (ThreeSAT.toSubsetSum φ).numbers.length + (ThreeSAT.toSubsetSum φ).target.size ≤
      20 * φ.length + 20 := by
  have ⟨h1, h2, _⟩ := toSubsetSum_bounds φ
  have hn := CNF.numVars_le_mul_length hφ
  omega

/-! ### SubsetSum -/

private theorem subsetSum_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime SubsetSum encSubsetSum
      (fun x => x.numbers.length + x.target.size) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet SubsetSum) encSubsetSum ErrorModel.bounded
      (fun x => x.numbers.length + x.target.size) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    ThreeSAT.computableInPolyTime_toSubsetSum
    (fun _ hφ => toSubsetSum_mem_iff_sat hφ) (K := 20) fun _ hφ => toSubsetSum_size_le hφ

/-- Under SH, `SubsetSum` has no fixed power saving below one in the exponent measured in the
number of candidate numbers plus the binary bit-length of the target. -/
theorem SH.not_decidableInPowerExpTime_SubsetSum (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SubsetSum encSubsetSum
      (fun x => x.numbers.length + x.target.size) p :=
  (subsetSum_power_lower_bounds hp hp1).1 h

/-- Under rSH, `SubsetSum` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of candidate numbers plus the target bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SubsetSum (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SubsetSum) encSubsetSum ErrorModel.bounded
      (fun x => x.numbers.length + x.target.size) p :=
  (subsetSum_power_lower_bounds hp hp1).2 h

/-! ### Partition -/

private theorem toPartition_sum_lt (φ : CNF ℕ) :
    (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum <
      2 ^ (4 * (φ.numVars + φ.length) + 3) := by
  have ⟨_, _, hsum⟩ := toSubsetSum_bounds φ
  have ht := toSubsetSum_target_lt φ
  have hpow : 2 ^ (3 * (φ.numVars + φ.length) + 1) ≤ 2 ^ (4 * (φ.numVars + φ.length) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have heq : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum =
      2 * (ThreeSAT.toSubsetSum φ).numbers.sum + 2 * (ThreeSAT.toSubsetSum φ).target + 2 := by
    simp only [SubsetSum.toPartition, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hexp : 2 ^ (4 * (φ.numVars + φ.length) + 3) = 4 * 2 ^ (4 * (φ.numVars + φ.length) + 1) := by
    rw [show 4 * (φ.numVars + φ.length) + 3 = (4 * (φ.numVars + φ.length) + 1) + 2 by omega,
      pow_add, Nat.mul_comm]
    rfl
  omega

private theorem toPartition_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    let l := SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)
    l.length + l.sum.size ≤ 24 * φ.length + 24 := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  have hn := CNF.numVars_le_mul_length hφ
  have hlen : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).length =
      (ThreeSAT.toSubsetSum φ).numbers.length + 2 := by
    simp [SubsetSum.toPartition]
  have hsize : (SubsetSum.toPartition (ThreeSAT.toSubsetSum φ)).sum.size ≤
      4 * (φ.numVars + φ.length) + 3 :=
    Nat.size_le.mpr (toPartition_sum_lt φ)
  dsimp only
  omega

private theorem partition_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime Partition (encList encNat) (fun l => l.length + l.sum.size) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet Partition) (encList encNat) ErrorModel.bounded
      (fun l => l.length + l.sum.size) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    (SubsetSum.computableInPolyTime_toPartition.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun _ hφ => (toSubsetSum_mem_iff_sat hφ).trans (SubsetSum.toPartition_mem_iff _).symm)
    (K := 24) fun _ hφ => toPartition_size_le hφ

/-- Under SH, `Partition` has no fixed power saving below one in the exponent measured in the
list length plus the binary bit-length of the total sum. -/
theorem SH.not_decidableInPowerExpTime_Partition (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Partition (encList encNat) (fun l => l.length + l.sum.size) p :=
  (partition_power_lower_bounds hp hp1).1 h

/-- Under rSH, `Partition` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the list length plus the total-sum bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Partition (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Partition) (encList encNat) ErrorModel.bounded
      (fun l => l.length + l.sum.size) p :=
  (partition_power_lower_bounds hp hp1).2 h

/-! ### Knapsack -/

private theorem toKnapsack_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    let x := SubsetSum.toKnapsack (ThreeSAT.toSubsetSum φ)
    x.items.length + x.capacity.size + x.goal.size ≤ 32 * φ.length + 32 := by
  have ⟨h1, h2, _⟩ := toSubsetSum_bounds φ
  have hn := CNF.numVars_le_mul_length hφ
  simp only [SubsetSum.toKnapsack, List.length_map]
  omega

private theorem knapsack_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime Knapsack encKnapsack
      (fun x => x.items.length + x.capacity.size + x.goal.size) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet Knapsack) encKnapsack ErrorModel.bounded
      (fun x => x.items.length + x.capacity.size + x.goal.size) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    (SubsetSum.computableInPolyTime_toKnapsack.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun _ hφ => (toSubsetSum_mem_iff_sat hφ).trans (SubsetSum.toKnapsack_mem_iff _).symm)
    (K := 32) fun _ hφ => toKnapsack_size_le hφ

/-- Under SH, `Knapsack` has no fixed power saving below one in the exponent measured in the
item count plus the binary bit-lengths of the capacity and goal. -/
theorem SH.not_decidableInPowerExpTime_Knapsack (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime Knapsack encKnapsack
      (fun x => x.items.length + x.capacity.size + x.goal.size) p :=
  (knapsack_power_lower_bounds hp hp1).1 h

/-- Under rSH, `Knapsack` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the item count plus the capacity and goal bit-lengths. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_Knapsack (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet Knapsack) encKnapsack ErrorModel.bounded
      (fun x => x.items.length + x.capacity.size + x.goal.size) p :=
  (knapsack_power_lower_bounds hp hp1).2 h

/-! ### ZeroOneIP -/

private theorem toZeroOneIP_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    let C := SubsetSum.toZeroOneIP (ThreeSAT.toSubsetSum φ)
    C.length + (C.map fun c => c.coeffs.length).sum ≤ 8 * φ.length + 8 := by
  have ⟨h1, _, _⟩ := toSubsetSum_bounds φ
  have hn := CNF.numVars_le_mul_length hφ
  simp only [SubsetSum.toZeroOneIP, List.length_singleton, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  omega

private theorem zeroOneIP_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime ZeroOneIP encZeroOneIP
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet ZeroOneIP) encZeroOneIP ErrorModel.bounded
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    (SubsetSum.computableInPolyTime_toZeroOneIP.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun _ hφ => (toSubsetSum_mem_iff_sat hφ).trans (SubsetSum.toZeroOneIP_mem_iff _).symm)
    (K := 8) fun _ hφ => toZeroOneIP_size_le hφ

/-- Under SH, `ZeroOneIP` has no fixed power saving below one in the exponent measured in the
number of equations plus total variable-coefficient entries. -/
theorem SH.not_decidableInPowerExpTime_ZeroOneIP (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime ZeroOneIP encZeroOneIP
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p :=
  (zeroOneIP_power_lower_bounds hp hp1).1 h

/-- Under rSH, `ZeroOneIP` has no bounded-error solver with a fixed power saving below one in
the exponent measured in the number of equations plus total coefficient entries. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_ZeroOneIP (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet ZeroOneIP) encZeroOneIP ErrorModel.bounded
      (fun C => C.length + (C.map fun c => c.coeffs.length).sum) p :=
  (zeroOneIP_power_lower_bounds hp hp1).2 h

/-! ### JobSequencing -/

private theorem toJobSequencing_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    let x := SubsetSum.toJobSequencing (ThreeSAT.toSubsetSum φ)
    x.jobs.length + x.bound.size ≤ 24 * φ.length + 24 := by
  have ⟨h1, _, hsum⟩ := toSubsetSum_bounds φ
  have hn := CNF.numVars_le_mul_length hφ
  dsimp only [SubsetSum.toJobSequencing]
  split_ifs with ht
  · have hbound : ((ThreeSAT.toSubsetSum φ).numbers.sum - (ThreeSAT.toSubsetSum φ).target).size ≤
        4 * (φ.numVars + φ.length) + 1 :=
      Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hsum)
    simp only [List.length_map]
    omega
  · simp only [List.length_singleton, Nat.size_zero, add_zero]
    omega

private theorem jobSequencing_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime JobSequencing encJobSequencing
      (fun x => x.jobs.length + x.bound.size) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet JobSequencing) encJobSequencing ErrorModel.bounded
      (fun x => x.jobs.length + x.bound.size) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    (SubsetSum.computableInPolyTime_toJobSequencing.comp ThreeSAT.computableInPolyTime_toSubsetSum)
    (fun _ hφ => (toSubsetSum_mem_iff_sat hφ).trans (SubsetSum.toJobSequencing_mem_iff _).symm)
    (K := 24) fun _ hφ => toJobSequencing_size_le hφ

/-- Under SH, `JobSequencing` has no fixed power saving below one in the exponent measured in
the number of jobs plus the binary bit-length of the penalty bound. -/
theorem SH.not_decidableInPowerExpTime_JobSequencing (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime JobSequencing encJobSequencing
      (fun x => x.jobs.length + x.bound.size) p :=
  (jobSequencing_power_lower_bounds hp hp1).1 h

/-- Under rSH, `JobSequencing` has no bounded-error solver with a fixed power saving below one
in the exponent measured in the number of jobs plus the penalty-bound bit-length. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_JobSequencing (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet JobSequencing) encJobSequencing ErrorModel.bounded
      (fun x => x.jobs.length + x.bound.size) p :=
  (jobSequencing_power_lower_bounds hp hp1).2 h

/-! ### Unweighted SimpleMaxCut -/

private theorem toNAEEUThreeSAT_of_positive (φ : CNF ℕ) :
    toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ) =
      (toPositiveOneInExactThreeSATThree φ).flatMap NAEEUThreeSAT.clause := by
  have hcheck : PositiveOneInExactThreeSAT.syntaxCheck (toPositiveOneInExactThreeSATThree φ) =
      true :=
    (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mpr
      ⟨exactClauses_toPositiveOneInExactThreeSATThree φ,
        positive_toPositiveOneInExactThreeSATThree φ⟩
  simp [toNAEEUThreeSAT, hcheck]

private def threeSATToSimpleMaxCut (φ : CNF ℕ) : SimpleMaxCutInstance :=
  toSimpleMaxCut (toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ))

private theorem computableInPolyTime_threeSATToSimpleMaxCut :
    ComputableInPolyTime threeSATToSimpleMaxCut encCNF encSimpleMaxCut := by
  unfold threeSATToSimpleMaxCut
  fun_prop

private theorem toSimpleMaxCut_of_width_mem_iff {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    φ ∈ SAT ↔ threeSATToSimpleMaxCut φ ∈ SimpleMaxCut := by
  set ψ₁ := toPositiveOneInExactThreeSATThree φ
  set ψ₂ := toNAEEUThreeSAT ψ₁
  have hexact : ψ₂.IsExactThreeDistinct := by
    rw [show ψ₂ = ψ₁.flatMap NAEEUThreeSAT.clause from toNAEEUThreeSAT_of_positive φ]
    intro c hc
    obtain ⟨d, hd, hcd⟩ := List.mem_flatMap.mp hc
    exact NAEEUThreeSAT.exact_clause d (exactClauses_toPositiveOneInExactThreeSATThree φ d hd) c hcd
  rw [threeSATToSimpleMaxCut, toSimpleMaxCut_mem_iff fun c hc => (hexact c hc).1]
  have hnae : ψ₂.NAESatisfiable ↔ ψ₂ ∈ NAEEUThreeSAT :=
    ⟨fun h => ⟨hexact, h⟩, fun h => h.2⟩
  rw [hnae, mem_NAEEUThreeSAT_toNAEEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]
  exact ⟨fun h => ⟨hφ, h⟩, fun h => h.2⟩

private theorem length_edges_toSimpleMaxCut_of_width {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    (threeSATToSimpleMaxCut φ).graph.edges.length ≤ 48672 * φ.length + 12168 := by
  have hcl : ∀ c : Clause ℕ, (NAEEUThreeSAT.clause c).length = 4 := fun _ => rfl
  rw [threeSATToSimpleMaxCut, length_edges_toSimpleMaxCut, toNAEEUThreeSAT_of_positive,
    List.length_flatMap]
  simp only [hcl, List.map_const', List.sum_replicate, smul_eq_mul]
  have hpos : (toPositiveOneInExactThreeSATThree φ).length ≤ 169 * (toThreeSATThree φ).length :=
    CNF.PositiveExactOneCompile.length_formula_le (toThreeSATThree φ)
  have hvars := CNF.length_vars_le_mul_length hφ
  have hsplit := length_toThreeSATThree φ hφ
  omega

private theorem toSimpleMaxCut_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    (threeSATToSimpleMaxCut φ).graph.vertices.length +
      (threeSATToSimpleMaxCut φ).graph.edges.length ≤ 146016 * φ.length + 146016 := by
  have hv := SimpleMaxCut.length_vertices_subdivide
    (SimpleMaxCut.formulaEdges (toNAEEUThreeSAT (toPositiveOneInExactThreeSATThree φ)))
  have he := length_edges_toSimpleMaxCut_of_width hφ
  dsimp only [threeSATToSimpleMaxCut, toSimpleMaxCut] at hv he ⊢
  omega

private theorem simpleMaxCut_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (SH → ¬DecidableInPowerExpTime SimpleMaxCut encSimpleMaxCut
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet SimpleMaxCut) encSimpleMaxCut ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
    computableInPolyTime_threeSATToSimpleMaxCut
    (fun _ hφ => toSimpleMaxCut_of_width_mem_iff hφ) (K := 146016)
    fun _ hφ => toSimpleMaxCut_size_le hφ

/-- Under SH, unweighted `SimpleMaxCut` has no fixed power saving below one in the exponent
measured in the number of declared vertices plus edges. -/
theorem SH.not_decidableInPowerExpTime_SimpleMaxCut (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime SimpleMaxCut encSimpleMaxCut
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (simpleMaxCut_power_lower_bounds hp hp1).1 h

/-- Under rSH, unweighted `SimpleMaxCut` has no bounded-error solver with a fixed power saving
below one in the exponent measured in the number of declared vertices plus edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_SimpleMaxCut (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet SimpleMaxCut) encSimpleMaxCut ErrorModel.bounded
      (fun x => x.graph.vertices.length + x.graph.edges.length) p :=
  (simpleMaxCut_power_lower_bounds hp hp1).2 h

/-! ### Weighted MaxCut -/

private def unitWeightMaxCut (x : SimpleMaxCutInstance) : MaxCutInstance :=
  ⟨x.graph.edges.map fun e => ⟨e.1, e.2, 1⟩, x.bound⟩

private theorem computableInPolyTime_unitWeightMaxCut :
    ComputableInPolyTime unitWeightMaxCut encSimpleMaxCut encMaxCut := by
  unfold unitWeightMaxCut
  fun_prop

private theorem cutWeight_unitWeight (E : List (ℕ × ℕ)) (side : ℕ → Bool) :
    MaxCut.cutWeight (E.map fun e => ⟨e.1, e.2, 1⟩) side = SimpleMaxCut.crossCount E side := by
  simp only [MaxCut.cutWeight, MaxCut.crosses, SimpleMaxCut.crossCount, List.filter_map,
    List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.countP_eq_length_filter]

private theorem unitWeightMaxCut_mem_iff (ψ : CNF ℕ) :
    unitWeightMaxCut (toSimpleMaxCut ψ) ∈ MaxCut ↔ toSimpleMaxCut ψ ∈ SimpleMaxCut := by
  have hnd : (SimpleMaxCut.orientations (toSimpleMaxCut ψ).graph.edges).Nodup :=
    SimpleMaxCut.nodup_orientations_subdivide _
  have hV : ∀ e ∈ (toSimpleMaxCut ψ).graph.edges,
      e.1 ∈ (toSimpleMaxCut ψ).graph.vertices ∧ e.2 ∈ (toSimpleMaxCut ψ).graph.vertices :=
    SimpleMaxCut.endpoints_mem_subdivide _
  rw [SimpleMaxCut.mem_SimpleMaxCut_iff]
  simp only [SimpleMaxCut.card_interedges_eq_crossCount _ _ hnd hV, MaxCut, Set.mem_ofPred_eq,
    unitWeightMaxCut, cutWeight_unitWeight]
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.filter (· ∈ (toSimpleMaxCut ψ).graph.vertices),
      fun _ hv => (Finset.mem_filter.1 hv).2, ?_⟩
    rwa [SimpleMaxCut.crossCount_congr (side' := fun v => decide (v ∈ S)) fun e he => by
      simp [Finset.mem_filter, (hV e he).1, (hV e he).2]]
  · rintro ⟨S, -, hS⟩
    exact ⟨S, hS⟩

private theorem toMaxCut_size_le {φ : CNF ℕ} (hφ : ∀ c ∈ φ, c.length ≤ 3) :
    let x := unitWeightMaxCut (threeSATToSimpleMaxCut φ)
    (MaxCut.endpoints x.edges).toFinset.card + x.edges.length ≤ 146016 * φ.length + 146016 := by
  set x := unitWeightMaxCut (threeSATToSimpleMaxCut φ)
  have hcard : (MaxCut.endpoints x.edges).toFinset.card ≤ 2 * x.edges.length :=
    (List.toFinset_card_le _).trans_eq (MaxCut.length_endpoints x.edges)
  have he : x.edges.length ≤ 48672 * φ.length + 12168 := by
    simpa only [x, unitWeightMaxCut, List.length_map] using
      length_edges_toSimpleMaxCut_of_width hφ
  omega

private theorem maxCut_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
      (SH → ¬DecidableInPowerExpTime MaxCut encMaxCut
        (fun x => (MaxCut.endpoints x.edges).toFinset.card + x.edges.length) p) ∧
      (rSH → ¬SolvesWithErrorInPowerExpTime (ofSet MaxCut) encMaxCut ErrorModel.bounded
        (fun x => (MaxCut.endpoints x.edges).toFinset.card + x.edges.length) p) :=
  power_lower_bounds_of_linear_reduction hp hp1
      (computableInPolyTime_unitWeightMaxCut.comp computableInPolyTime_threeSATToSimpleMaxCut)
      (fun _ hφ => (toSimpleMaxCut_of_width_mem_iff hφ).trans (unitWeightMaxCut_mem_iff _).symm)
      (K := 146016) fun _ hφ => toMaxCut_size_le hφ

/-- Under SH, weighted `MaxCut` has no fixed power saving below one in the exponent measured
in the number of distinct endpoint vertices plus weighted edges. -/
theorem SH.not_decidableInPowerExpTime_MaxCut (h : SH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬DecidableInPowerExpTime MaxCut encMaxCut
      (fun x => (MaxCut.endpoints x.edges).toFinset.card + x.edges.length) p :=
  (maxCut_power_lower_bounds hp hp1).1 h

/-- Under rSH, weighted `MaxCut` has no bounded-error solver with a fixed power saving below
one in the exponent measured in the number of distinct endpoint vertices plus weighted edges. -/
theorem rSH.not_solvesWithErrorInPowerExpTime_MaxCut (h : rSH) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) :
    ¬SolvesWithErrorInPowerExpTime (ofSet MaxCut) encMaxCut ErrorModel.bounded
      (fun x => (MaxCut.endpoints x.edges).toFinset.card + x.edges.length) p :=
  (maxCut_power_lower_bounds hp hp1).2 h

end Cslib.Complexity
