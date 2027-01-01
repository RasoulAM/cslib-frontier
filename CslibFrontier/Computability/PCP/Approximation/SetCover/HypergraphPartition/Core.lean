/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.Nat.Radix.Digit
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Combinatorics.FiniteCover
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit hypergraph partition systems: core three-stage construction

A *hypergraph partition system* `B(u, L, D, ℓ)` ([Feige1998]; [Moshkovitz2015], Lemma 4.9;
[DinurSteurer2014], Definition 6.5) consists of a ground universe `[0, u)` and `L`
partitions `P₀, …, P_{L-1}` into `D` disjoint blocks each, such that no `ℓ` blocks from pairwise
distinct partitions cover `[0, u)`. This generalizes the `2`-part `Cslib.PCP.PartitionGadget` in
`PartitionGadget.lean` (Christian Reitwiessner, Samuel Schlesinger) to arbitrary `D`-part
partitions.

This module defines `HypergraphPartitionSystem` and builds the deterministic three-stage explicit
construction (`explicitPartitionSystem`, inspired by anti-universal sets and derandomized splitters
[NaorSchulmanSrinivasan1995]):

1. **Stage 1 (prime-modulo injective hash):** take the first `T₁ = ℓ² (⌈log₂ L⌉ + 1) + 1` primes
   (`stage1Primes`) below `stage1Bound L ℓ` via `Nat.le_card_primesLE_mul_log`. Every `ℓ`-subset
   `I ⊆ [0, L)` injects into `[0, r)` modulo some prime (`exists_prime_injOn`).
2. **Stage 2 (`2m`-wise independent polynomial hash splitter):** over `ZMod P` with
   `P = bertrandPrime (max r (b²) + 1)`, evaluate degree-`< 2m` polynomials (`bucketOf`) reduced
   modulo `b`. By Bellare–Rompel moment concentration (`dens_abs_sum_sub_expect_le`), every
   `ℓ`-subset splits into `b` buckets of size at most `t` (`exists_hash_bucketLoad_le`).
3. **Stage 3 (method of conditional expectations):** greedily build an anti-universal table `A₁`
   (`antiUniversalTable`) of `u₁` vectors in `[0, D)^r` hitting every `(t', D)`-tuple of forbidden
   coordinates (`antiUniversalTable_separates`), using exact integer scores (`condScore`).

Companion modules
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition.PolyTime` and
`CslibFrontier.Computability.PCP.Approximation.SetCover.HypergraphPartition` add the multi-tape
polynomial-time certificates and asymptotic logarithmic universe bounds.

## Main definitions

* `Cslib.PCP.HypergraphPartitionSystem`: `D`-part hypergraph partition system and `Separates`.
* `Cslib.PCP.PartitionParams`, `Cslib.PCP.encPartitionParams`: executable parameter record.
* `Cslib.PCP.stage1Primes`, `Cslib.PCP.bucketOf`, `Cslib.PCP.antiUniversalTable`: three stages.
* `Cslib.PCP.explicitPartEval`, `Cslib.PCP.explicitSize`, `Cslib.PCP.explicitPartitionSystem`:
  combined explicit three-stage partition system.

## Main results

* `Cslib.PCP.HypergraphPartitionSystem.exists_same_partition_of_covers`: small covers share a
  partition.
* `Cslib.PCP.exists_prime_injOn`, `Cslib.PCP.exists_hash_bucketLoad_le`,
  `Cslib.PCP.antiUniversalTable_separates`: Stage 1–3 guarantees.
* `Cslib.PCP.explicitPartitionSystem_separates`: combined separation theorem.

## References

Reuses in-repo libraries by Christian Reitwiessner, Samuel Schlesinger, Erik Demaine, Renfei Zhou,
Uladzislau Artsemyeu, Karn Seth, Phillipp Schoppmann, Rasoul, and Anthropic, PBC
(`PartitionGadget.lean`, `Concentration.lean`, `Polynomial.lean`, `PrimeCounting.lean`,
`Totient.lean`, `FiniteCover.lean`, `Digit.lean`, `Prime.lean`, `Structure.lean`).

* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
* [I. Dinur, D. Steurer, *Analytical approach to parallel repetition*][DinurSteurer2014]
  (arXiv:1305.1979v3, Definition 6.5)
* [D. Moshkovitz, *The projection games conjecture and the NP-hardness of ln n-approximating
  set-cover*][Moshkovitz2015] (ToC 11(7):221–235, Lemma 4.9)
* [M. Naor, L. J. Schulman, A. Srinivasan, *Splitters and near-optimal derandomization*]
  [NaorSchulmanSrinivasan1995]
-/

public section

open scoped Finset BigOperators
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Cslib.PCP

/-! ### Core hypergraph partition system structure -/

/-- A `D`-part hypergraph partition system `B(u, L, D, ℓ)`: a universe `[0, size)` together with
`numPartitions` partitions into `numParts` blocks each (`part x i < numParts`). -/
structure HypergraphPartitionSystem where
  /-- Universe size `u`. -/
  size : ℕ
  /-- Number of partitions `L`. -/
  numPartitions : ℕ
  /-- Number of disjoint blocks `D` in each partition. -/
  numParts : ℕ
  /-- Block index of element `x` in partition `i`. -/
  part : ℕ → ℕ → ℕ
  /-- Every in-bounds element and partition maps to a valid block `< numParts`. -/
  part_lt : ∀ x < size, ∀ i < numPartitions, part x i < numParts

namespace HypergraphPartitionSystem

scoped grind_pattern part_lt => self.part x i

/-- `P` separates up to `ℓ` partitions when no choice of at most `ℓ` blocks from pairwise distinct
partitions covers `[0, P.size)`. -/
@[expose] def Separates (P : HypergraphPartitionSystem) (ℓ : ℕ) : Prop :=
  ∀ (I : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ I, i < P.numPartitions) → I.card ≤ ℓ →
    ∃ x < P.size, ∀ i ∈ I, P.part x i ≠ f i

/-- Separation is downward-monotone in the partition bound `ℓ`. -/
theorem Separates.mono {P : HypergraphPartitionSystem} {ℓ₁ ℓ₂ : ℕ}
    (h : P.Separates ℓ₂) (hle : ℓ₁ ≤ ℓ₂) : P.Separates ℓ₁ :=
  fun I f hI hcard => h I f hI (hcard.trans hle)

/-- **Anti-cover property**: any family of at most `ℓ` blocks `(i, j)` covering `[0, P.size)` must
contain two distinct blocks from the same partition. -/
theorem exists_same_partition_of_covers {P : HypergraphPartitionSystem} {ℓ : ℕ}
    (hsep : P.Separates ℓ) (C : Finset (ℕ × ℕ)) (hC : ∀ p ∈ C, p.1 < P.numPartitions)
    (hcard : C.card ≤ ℓ) (hcov : ∀ x < P.size, ∃ p ∈ C, P.part x p.1 = p.2) :
    ∃ p ∈ C, ∃ q ∈ C, p.1 = q.1 ∧ p.2 ≠ q.2 := by
  classical
  by_contra hno
  push Not at hno
  let I : Finset ℕ := C.image Prod.fst
  let f : ℕ → ℕ := fun i => if h : ∃ p ∈ C, p.1 = i then h.choose.2 else 0
  have hI : ∀ i ∈ I, i < P.numPartitions := fun i hi => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
    exact hC p hp
  obtain ⟨x, hx, hmiss⟩ := hsep I f hI (Finset.card_image_le.trans hcard)
  obtain ⟨p, hp, hpx⟩ := hcov x hx
  have hex : ∃ q ∈ C, q.1 = p.1 := ⟨p, hp, rfl⟩
  have hfp : f p.1 = p.2 := by
    simp only [f, hex, ↓reduceDIte]
    exact hno hex.choose hex.choose_spec.1 p hp hex.choose_spec.2
  exact hmiss p.1 (Finset.mem_image_of_mem _ hp) (hpx.trans hfp.symm)

end HypergraphPartitionSystem

/-! ### Stage 1: prime-modulo injective hashing -/

/-- Number of primes used in Stage 1: `ℓ² (⌈log₂ L⌉ + 1) + 1`. -/
def stage1Count (L ℓ : ℕ) : ℕ := ℓ * ℓ * (Nat.clog 2 L + 1) + 1

/-- Defining equation for `stage1Count`. -/
@[scoped grind =]
theorem stage1Count_eq (L ℓ : ℕ) : stage1Count L ℓ = ℓ * ℓ * (Nat.clog 2 L + 1) + 1 := by rfl

/-- `stage1Count L ℓ` is always positive. -/
theorem stage1Count_pos (L ℓ : ℕ) : 0 < stage1Count L ℓ := by
  rw [stage1Count_eq]
  exact Nat.succ_pos _

scoped grind_pattern stage1Count_pos => stage1Count L ℓ

/-- Explicit Chebyshev upper bound guaranteeing at least `stage1Count L ℓ` primes. -/
def stage1Bound (L ℓ : ℕ) : ℕ :=
  let T := stage1Count L ℓ
  (T + 1) * (2 * Nat.clog 2 (T + 1) + 4)

/-- Defining equation for `stage1Bound`. -/
@[scoped grind =]
theorem stage1Bound_eq (L ℓ : ℕ) :
    stage1Bound L ℓ =
      (stage1Count L ℓ + 1) * (2 * Nat.clog 2 (stage1Count L ℓ + 1) + 4) := by rfl

/-- `stage1Bound L ℓ` is at least `8`. -/
theorem eight_le_stage1Bound (L ℓ : ℕ) : 8 ≤ stage1Bound L ℓ := by
  have hT : 1 ≤ stage1Count L ℓ := stage1Count_pos L ℓ
  rw [stage1Bound_eq]
  nlinarith

/-- First `stage1Count L ℓ` primes below `stage1Bound L ℓ`. -/
def stage1Primes (L ℓ : ℕ) : List ℕ :=
  ((List.range (stage1Bound L ℓ + 1)).filter fun q => decide q.Prime).take (stage1Count L ℓ)

/-- Defining equation for `stage1Primes`. -/
theorem stage1Primes_eq (L ℓ : ℕ) :
    stage1Primes L ℓ =
      ((List.range (stage1Bound L ℓ + 1)).filter fun q => decide q.Prime).take
        (stage1Count L ℓ) := by rfl

private theorem card_filter_primes_eq (B : ℕ) :
    ((List.range (B + 1)).filter fun q => decide q.Prime).length = #(Nat.primesLE B) := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext q
  simp [Nat.mem_primesLE]

/-- `stage1Primes L ℓ` has exact length `stage1Count L ℓ`. -/
@[simp, scoped grind =]
theorem length_stage1Primes (L ℓ : ℕ) : (stage1Primes L ℓ).length = stage1Count L ℓ := by
  rw [stage1Primes_eq, List.length_take, card_filter_primes_eq, Nat.min_eq_left]
  refine (Nat.le_card_primesLE_mul_log (stage1Count L ℓ)).trans (Finset.card_le_card fun q hq => ?_)
  rw [Nat.mem_primesLE] at hq ⊢
  refine ⟨hq.1.trans ?_, hq.2⟩
  rw [stage1Bound_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 _)) 4)

/-- Every entry of `stage1Primes L ℓ` is a prime at most `stage1Bound L ℓ`. -/
theorem mem_stage1Primes {L ℓ q : ℕ} (hq : q ∈ stage1Primes L ℓ) :
    q.Prime ∧ q ≤ stage1Bound L ℓ := by
  rw [stage1Primes_eq] at hq
  have hmem := List.mem_of_mem_take hq
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
  exact ⟨hmem.2, Nat.lt_succ_iff.1 hmem.1⟩

/-- `stage1Primes L ℓ` has no duplicate primes. -/
theorem nodup_stage1Primes (L ℓ : ℕ) : (stage1Primes L ℓ).Nodup := by
  rw [stage1Primes_eq]
  exact (List.nodup_range.filter _).take

/-- **Stage 1 injectivity**: for every `I ⊆ [0, L)` of size at most `ℓ`, some prime `q` in
`stage1Primes L ℓ` makes `i ↦ i % q` injective on `I`. -/
theorem exists_prime_injOn {L ℓ : ℕ} (I : Finset ℕ) (hI : ∀ i ∈ I, i < L) (hcard : I.card ≤ ℓ) :
    ∃ (idx : ℕ) (hidx : idx < (stage1Primes L ℓ).length),
      Set.InjOn (fun i => i % (stage1Primes L ℓ)[idx]'hidx) (I : Set ℕ) := by
  let bad : Finset ℕ := (I ×ˢ I).biUnion fun p =>
    if p.1 < p.2 then (p.2 - p.1).primeFactors else ∅
  have hbad_card : bad.card < (stage1Primes L ℓ).toFinset.card := by
    rw [List.toFinset_card_of_nodup (nodup_stage1Primes L ℓ), length_stage1Primes, stage1Count_eq]
    have hle : bad.card ≤ (I ×ˢ I).card * (Nat.clog 2 L + 1) := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (Nat.clog 2 L + 1)
        fun p hp => ?_).trans_eq (smul_eq_mul _ _))
      split_ifs with hlt
      · exact (((Nat.card_primeFactors_le_log (p.2 - p.1)).trans
          (Nat.log_mono_right ((Nat.sub_le _ _).trans
            (hI p.2 (Finset.mem_product.1 hp).2).le))).trans
          (Nat.log_le_clog 2 L)).trans (Nat.le_succ _)
      · simp
    rw [Finset.card_product] at hle
    exact hle.trans_lt (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul hcard hcard)))
  obtain ⟨q, hq_mem, hq_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hq_mem)
  refine ⟨idx, hidx, fun x hx y hy hmod => ?_⟩
  by_contra hne
  have hnot (a) (ha : a ∈ I) (b) (hb : b ∈ I) (hab : a < b) :
      ¬ (stage1Primes L ℓ)[idx] ∣ (b - a) := fun hdvd => hq_not_bad <|
    Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, by
      rw [ite_eq_left hab]
      exact Nat.mem_primeFactors.2
        ⟨(mem_stage1Primes (List.getElem_mem hidx)).1, hdvd, (Nat.sub_pos_of_lt hab).ne'⟩⟩
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact hnot x hx y hy hxy ((Nat.modEq_iff_dvd' hxy.le).1 hmod)
  · exact hnot y hy x hx hyx ((Nat.modEq_iff_dvd' hyx.le).1 hmod.symm)

/-! ### Stage 2: `2m`-wise independent polynomial hash bucket splitting -/

/-- Prime field modulus for Stage 2: `bertrandPrime (max r (b²) + 1)`. -/
def stage2Prime (r b : ℕ) : ℕ := Cslib.bertrandPrime (max r (b * b) + 1)

/-- Defining equation for `stage2Prime`. -/
theorem stage2Prime_eq (r b : ℕ) :
    stage2Prime r b = Cslib.bertrandPrime (max r (b * b) + 1) := by rfl

/-- `stage2Prime r b` is prime and lies in `(max r (b²) + 1, 2 * (max r (b²) + 1)]`. -/
theorem stage2Prime_spec (r b : ℕ) :
    (stage2Prime r b).Prime ∧ max r (b * b) + 1 < stage2Prime r b ∧
      stage2Prime r b ≤ 2 * (max r (b * b) + 1) := by
  rw [stage2Prime_eq]
  exact Cslib.bertrandPrime_spec (Nat.succ_ne_zero _)

/-- Evaluate the ascending-coefficient polynomial `∑ j, coeffs[j] * y ^ j` modulo `P`
(returning `0` when `P = 0`). -/
def evalPolyMod (P : ℕ) (coeffs : List ℕ) (y : ℕ) : ℕ :=
  if P = 0 then 0
  else (coeffs.foldl (fun (st : ℕ × ℕ) c => ((st.1 + c * st.2) % P, (st.2 * y) % P))
    (0, 1 % P)).1

/-- Defining equation for `evalPolyMod`. -/
theorem evalPolyMod_eq (P : ℕ) (coeffs : List ℕ) (y : ℕ) :
    evalPolyMod P coeffs y =
      if P = 0 then 0
      else (coeffs.foldl (fun (st : ℕ × ℕ) c => ((st.1 + c * st.2) % P, (st.2 * y) % P))
        (0, 1 % P)).1 := by rfl

/-- Stage 2 bucket index of `y` under seed `s < P ^ deg` modulo `b` (or `0` if `b = 0`). -/
def bucketOf (P b deg s y : ℕ) : ℕ :=
  if b = 0 then 0 else evalPolyMod P (Cslib.Radix.baseDigits P deg s) y % b

/-- Defining equation for `bucketOf`. -/
theorem bucketOf_eq (P b deg s y : ℕ) :
    bucketOf P b deg s y =
      if b = 0 then 0 else evalPolyMod P (Cslib.Radix.baseDigits P deg s) y % b := by rfl

/-- `bucketOf P b deg s y < b` whenever `0 < b`. -/
theorem bucketOf_lt {P b : ℕ} (hb : 0 < b) (deg s y : ℕ) : bucketOf P b deg s y < b := by
  rw [bucketOf_eq, ite_eq_right hb.ne']
  exact Nat.mod_lt _ hb

scoped grind_pattern bucketOf_lt => bucketOf P b deg s y

/-- `evalPolyMod P coeffs y < P` whenever `0 < P`. -/
theorem evalPolyMod_lt {P : ℕ} (hP : 0 < P) (coeffs : List ℕ) (y : ℕ) :
    evalPolyMod P coeffs y < P := by
  suffices ∀ (acc pw : ℕ), acc < P →
      (coeffs.foldl (fun (st : ℕ × ℕ) c => ((st.1 + c * st.2) % P, (st.2 * y) % P))
        (acc, pw)).1 < P by
    rw [evalPolyMod_eq, ite_eq_right hP.ne']
    exact this 0 (1 % P) hP
  induction coeffs with
  | nil => intro acc _ h; exact h
  | cons c cs ih => intro acc pw _; exact ih _ _ (Nat.mod_lt _ hP)

/-- Over `ZMod P` (`0 < P`), `evalPolyMod P coeffs y` equals the ascending polynomial evaluation. -/
theorem evalPolyMod_cast_zmod {P : ℕ} (hP : 0 < P) (coeffs : List ℕ) (y : ℕ) :
    ((evalPolyMod P coeffs y : ℕ) : ZMod P) =
      ∑ j : Fin coeffs.length, ((coeffs.getD j.val 0 : ℕ) : ZMod P) * (y : ZMod P) ^ j.val := by
  suffices ∀ (acc pw : ℕ),
      (((coeffs.foldl (fun (st : ℕ × ℕ) c => ((st.1 + c * st.2) % P, (st.2 * y) % P))
        (acc, pw)).1 : ℕ) : ZMod P) =
        (acc : ZMod P) + (pw : ZMod P) *
          ∑ j : Fin coeffs.length,
            ((coeffs.getD j.val 0 : ℕ) : ZMod P) * (y : ZMod P) ^ j.val by
    simpa [evalPolyMod_eq, hP.ne', ZMod.natCast_mod] using this 0 (1 % P)
  induction coeffs with
  | nil => intro acc pw; simp
  | cons c cs ih =>
    intro acc pw
    simp only [List.foldl_cons, ih, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Fin.sum_univ_succ, List.length_cons, Fin.val_zero, List.getD_cons_zero, pow_zero, mul_one,
      Fin.val_succ, List.getD_cons_succ, pow_succ', Finset.mul_sum]
    ring_nf
    simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm, add_assoc]

private theorem expect_zmod_mod_eq_le {P b : ℕ} [NeZero P] (hb : 0 < b) (j : ℕ) :
    (𝔼 v : ZMod P, if v.val % b = j then (1 : ℝ) else 0) ≤ 1 / (b : ℝ) + 1 / (P : ℝ) := by
  have hP0 : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hcard : #(Finset.univ.filter fun v : ZMod P => v.val % b = j) ≤ P / b + 1 :=
    (Finset.card_le_card (t := (Finset.range (P / b + 1)).image
      fun k : ℕ => ((k * b + j : ℕ) : ZMod P)) fun v hv =>
      Finset.mem_image.2 ⟨v.val / b,
        Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt v).le)), by
          rw [← (Finset.mem_filter.1 hv).2, mul_comm, Nat.div_add_mod,
            ZMod.natCast_zmod_val]⟩).trans (Finset.card_image_le.trans (by simp))
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_boole]
  have hle : (#(Finset.univ.filter fun v : ZMod P => v.val % b = j) : ℝ) ≤ (P : ℝ) / b + 1 :=
    (Nat.cast_le.2 hcard).trans <| by
      simpa [Nat.cast_add] using add_le_add Nat.cast_div_le (le_refl (1 : ℝ))
  exact (div_le_div_of_nonneg_right hle hP0.le).trans_eq (by field_simp)

private theorem dens_heavyBucket_polynomialHash_le {P b m ℓ t : ℕ} [Fact P.Prime]
    (hb : 1 ≤ b) (hm : 1 ≤ m) (S' : Finset (ZMod P)) (hcard : S'.card ≤ ℓ)
    {μ a : ℝ} (hμ : (ℓ : ℝ) * (1 / (b : ℝ) + 1 / (P : ℝ)) ≤ μ)
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) (hgap : μ + a ≤ (t : ℝ) + 1) (j : Fin b) :
    (Finset.dens {c : Fin (2 * m) → ZMod P |
      t + 1 ≤ #(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j.val)} : ℝ) ≤
      2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m := by
  classical
  let g (_ : ZMod P) (v : ZMod P) : ℝ := if v.val % b = j.val then 1 else 0
  have hmean : ∑ z ∈ S', (𝔼 v : ZMod P, g z v) ≤ μ :=
    (Finset.sum_le_sum fun _ _ => expect_zmod_mod_eq_le (by omega) j.val).trans <| by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)).trans hμ
  have hsub : Finset.univ.filter (fun c : Fin (2 * m) → ZMod P =>
      t + 1 ≤ #(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j.val)) ⊆
      Finset.univ.filter fun c =>
        a ≤ |∑ z ∈ S', (g z (Cslib.Probability.polynomialHash c z) - 𝔼 v : ZMod P, g z v)| := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [Finset.sum_sub_distrib, show ∑ z ∈ S', g z (Cslib.Probability.polynomialHash c z) =
      (#(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j.val) : ℝ) by
        simp [g, Finset.sum_boole]]
    have hhc : (t : ℝ) + 1 ≤
        (#(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j.val) : ℝ) := by
      exact_mod_cast hc
    exact (by linarith : a ≤ _).trans (le_abs_self _)
  exact (NNRat.cast_le.2 (Finset.dens_le_dens hsub)).trans
    (Cslib.Probability.dens_abs_sum_sub_expect_le hm
      (Cslib.Probability.isKWiseIndependentHash_polynomialHash (F := ZMod P) (2 * m)) S' g
      (fun _ _ v => by dsimp only [g]; split_ifs <;> norm_num) hmean hmμ ha)

/-- **Stage 2 bucket splitting**: for `P = stage2Prime r b` and `2m`-wise independent polynomial
hashing over `ZMod P`, any `ℓ`-subset `S ⊆ [0, r)` admits a seed `s < P ^ (2 * m)` placing at most
`t` elements in every bucket modulo `b`, provided the Bellare–Rompel tail union bound is `< 1`. -/
theorem exists_hash_bucketLoad_le {r b m ℓ t : ℕ}
    (S : Finset ℕ) (hS : ∀ y ∈ S, y < r) (hcard : S.card ≤ ℓ)
    {μ a : ℝ} (hμ : (ℓ : ℝ) * (1 / (b : ℝ) + 1 / (stage2Prime r b : ℝ)) ≤ μ)
    (hmμ : 2 * (m : ℝ) ≤ 3 * μ) (ha : 0 < a) (hgap : μ + a ≤ (t : ℝ) + 1)
    (htail : (b : ℝ) * (2 * (3 * (m : ℝ) * μ / a ^ 2) ^ m) < 1) :
    ∃ s < stage2Prime r b ^ (2 * m),
      ∀ j < b, #(S.filter fun y => bucketOf (stage2Prime r b) b (2 * m) s y = j) ≤ t := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨0, Nat.pow_pos (stage2Prime_spec r 0).1.pos, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun hm0 => by
    subst hm0
    have h1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
    simp only [pow_zero, mul_one] at htail
    linarith
  set P := stage2Prime r b
  have hspec := stage2Prime_spec r b
  have : Fact P.Prime := ⟨hspec.1⟩
  have hrP : r < P := lt_of_le_of_lt ((le_max_left _ _).trans (Nat.le_succ _)) hspec.2.1
  let S' : Finset (ZMod P) := S.image (Nat.cast : ℕ → ZMod P)
  let bad (j : Fin b) : Finset (Fin (2 * m) → ZMod P) := Finset.univ.filter fun c =>
    t + 1 ≤ #(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j.val)
  have hunion : (Finset.dens (Finset.univ.biUnion bad) : ℝ) < 1 :=
    ((NNRat.cast_le (K := ℝ)).2 (Finset.dens_biUnion_le (s := Finset.univ) (t := bad))).trans_lt <|
      by simpa only [NNRat.cast_sum] using ((Finset.sum_le_sum fun j _ =>
        dens_heavyBucket_polynomialHash_le hb hm S' (Finset.card_image_le.trans hcard)
          hμ hmμ ha hgap j).trans_eq (by simp)).trans_lt htail
  have ⟨c, hc⟩ : ∃ c : Fin (2 * m) → ZMod P, c ∉ Finset.univ.biUnion bad := by
    by_contra hno
    push Not at hno
    simp [Finset.eq_univ_iff_forall.2 hno] at hunion
  obtain ⟨s, hs_lt, hs_dig⟩ := Cslib.Radix.exists_baseDigits_eq (B := P) (L := 2 * m)
    (fun j => (c j).val) (fun j => ZMod.val_lt (c j))
  refine ⟨s, hs_lt, fun j hj => ?_⟩
  have heval (y : ℕ) : evalPolyMod P (Cslib.Radix.baseDigits P (2 * m) s) y =
      (Cslib.Probability.polynomialHash c (y : ZMod P)).val := by
    rw [← ZMod.val_natCast_of_lt (evalPolyMod_lt hspec.1.pos _ _),
      evalPolyMod_cast_zmod hspec.1.pos, Cslib.Probability.polynomialHash]
    congr 1
    refine Fintype.sum_equiv (finCongr (Cslib.Radix.length_baseDigits P (2 * m) s)) _ _ fun k => ?_
    have hk : k.val < 2 * m := by simpa [Cslib.Radix.length_baseDigits] using k.isLt
    rw [finCongr_apply, Fin.val_cast, hs_dig ⟨k.val, hk⟩, ZMod.natCast_zmod_val]
    rfl
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod P)
      (S.filter fun y => bucketOf P b (2 * m) s y = j : Set ℕ) := fun x hx y hy hxy => by
    simpa [ZMod.val_natCast_of_lt ((hS x (Finset.mem_filter.1 hx).1).trans hrP),
      ZMod.val_natCast_of_lt ((hS y (Finset.mem_filter.1 hy).1).trans hrP)] using
      congrArg ZMod.val hxy
  have hc' : #(S'.filter fun z => (Cslib.Probability.polynomialHash c z).val % b = j) ≤ t := by
    have hnot : c ∉ bad ⟨j, hj⟩ := fun h =>
      hc (Finset.mem_biUnion.2 ⟨⟨j, hj⟩, Finset.mem_univ _, h⟩)
    simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_succ_iff] using
      hnot
  refine (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card fun z hz => ?_).trans hc')
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
  exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.1 hy).1, by
    simpa only [bucketOf_eq, ite_eq_right (by omega : b ≠ 0), heval y] using
      (Finset.mem_filter.1 hy).2⟩

/-! ### Stage 3: method of conditional expectations for anti-universal tables -/

/-- Exact integer conditional expectation score (scaled by `D ^ ts.length`) for prefix vector `v`
and forbidden coordinate-color tuple `ts`. -/
def condScore (D : ℕ) (v : List ℕ) (ts : List (ℕ × ℕ)) : ℕ :=
  (ts.map fun p =>
    if p.1 < v.length then (if v.getD p.1 D = p.2 then 0 else D) else D - 1).prod

/-- Defining equation for `condScore`. -/
theorem condScore_eq (D : ℕ) (v : List ℕ) (ts : List (ℕ × ℕ)) :
    condScore D v ts =
      (ts.map fun p =>
        if p.1 < v.length then (if v.getD p.1 D = p.2 then 0 else D) else D - 1).prod := by rfl

/-- Boolean check whether vector `v` hits (agrees on some coordinate with) tuple `ts`. -/
@[expose] def vecHitsTuple (D : ℕ) (v : List ℕ) (ts : List (ℕ × ℕ)) : Bool :=
  ts.any fun p => decide (v.getD p.1 D = p.2)

/-- A list of `(coord, color)` pairs is a valid `t`-tuple in `[0, r) × [0, D)` with distinct
coordinates. -/
@[expose] def IsValidTuple (r D t : ℕ) (ts : List (ℕ × ℕ)) : Prop :=
  ts.length = t ∧ (ts.map Prod.fst).Nodup ∧ ∀ p ∈ ts, p.1 < r ∧ p.2 < D

private theorem condScore_cons (D : ℕ) (v : List ℕ) (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    condScore D v (p :: rest) =
      (if p.1 < v.length then (if v.getD p.1 D = p.2 then 0 else D) else D - 1) *
        condScore D v rest := by
  simp [condScore_eq]

/-- Closed-form expression for `condScore D v ts` in terms of hit detection and prefix/suffix
coordinate counts. -/
theorem condScore_eq_pow (D : ℕ) (v : List ℕ) (ts : List (ℕ × ℕ)) :
    condScore D v ts =
      if ts.any (fun p => decide (p.1 < v.length) && decide (v.getD p.1 D = p.2)) then 0
      else (D - 1) ^ (ts.countP fun p => decide (v.length ≤ p.1)) *
        D ^ (ts.countP fun p => decide (p.1 < v.length)) := by
  induction ts with
  | nil => simp [condScore_eq]
  | cons p ps ih =>
    rw [condScore_cons, ih]
    simp only [List.any_cons, List.countP_cons, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hlt : p.1 < v.length
    · have hnot : ¬ v.length ≤ p.1 := by omega
      by_cases heq : v.getD p.1 D = p.2
      · rw [ite_eq_left hlt, ite_eq_left heq, zero_mul, ite_eq_left (Or.inl ⟨hlt, heq⟩)]
      · cases hany : ps.any fun q => decide (q.1 < v.length) && decide (v.getD q.1 D = q.2)
        · simp only [hlt, hnot, heq, Bool.false_eq_true, or_self, ↓reduceIte,
            and_false, pow_succ]
          ring
        · simp only [hlt, heq, or_true, ↓reduceIte, mul_zero]
    · have hge : v.length ≤ p.1 := by omega
      cases hany : ps.any fun q => decide (q.1 < v.length) && decide (v.getD q.1 D = q.2)
      · simp only [hlt, hge, Bool.false_eq_true, false_and, or_self, ↓reduceIte, pow_succ]
        ring
      · simp only [hlt, or_true, ↓reduceIte, mul_zero]

private theorem condScore_append_of_not_mem {D : ℕ} {v : List ℕ} {c : ℕ} {ts : List (ℕ × ℕ)}
    (hno : ∀ p ∈ ts, p.1 ≠ v.length) : condScore D (v ++ [c]) ts = condScore D v ts := by
  rw [condScore_eq, condScore_eq]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hne := hno p hp
  by_cases hlt : p.1 < v.length
  · have hlt' : p.1 < (v ++ [c]).length := by simp; omega
    have hget : (v ++ [c]).getD p.1 D = v.getD p.1 D := by
      rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
    rw [ite_eq_left hlt', ite_eq_left hlt, hget]
  · have hnot' : ¬ p.1 < (v ++ [c]).length := by simp; omega
    rw [ite_eq_right hnot', ite_eq_right hlt]

/-- **Exact conditional expectation identity**: summing `condScore D (v ++ [c]) ts` over `c < D`
equals `D * condScore D v ts` whenever `ts` has distinct coordinates and colors `< D`. -/
theorem sum_condScore_append_eq {D : ℕ} {ts : List (ℕ × ℕ)} (hnd : (ts.map Prod.fst).Nodup)
    (hcol : ∀ p ∈ ts, p.2 < D) (v : List ℕ) :
    ∑ c ∈ Finset.range D, condScore D (v ++ [c]) ts = D * condScore D v ts := by
  induction ts with
  | nil => simp [condScore_eq]
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcol' : ∀ q ∈ ps, q.2 < D := fun q hq => hcol q (List.mem_cons_of_mem _ hq)
    simp only [condScore_cons]
    by_cases hlt : p.1 < v.length
    · have hlt' (c : ℕ) : p.1 < (v ++ [c]).length := by simp; omega
      have hget (c : ℕ) : (v ++ [c]).getD p.1 D = v.getD p.1 D := by
        rw [List.getD_eq_getElem _ _ (hlt' c), List.getD_eq_getElem _ _ hlt,
          List.getElem_append_left hlt]
      simp only [hlt, hlt', hget, ↓reduceIte, ← Finset.mul_sum, ih hnd.2 hcol']
      ring
    · by_cases heq : p.1 = v.length
      · have hno : ∀ q ∈ ps, q.1 ≠ v.length := fun q hq h =>
          hnd.1 (List.mem_map.2 ⟨q, hq, h.trans heq.symm⟩)
        have hget (c : ℕ) : (v ++ [c]).getD p.1 D = c := by
          rw [heq, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp
        have hlt' (c : ℕ) : p.1 < (v ++ [c]).length := by simp [heq]
        simp only [hlt, hlt', hget, ↓reduceIte, condScore_append_of_not_mem hno, ← Finset.sum_mul]
        have hsum : ∑ c ∈ Finset.range D, (if c = p.2 then 0 else D) = (D - 1) * D := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
          have hflt : (Finset.range D).filter (fun c => ¬ c = p.2) =
              (Finset.range D).erase p.2 := by
            ext c
            simp [and_comm]
          rw [hflt, Finset.card_erase_of_mem (Finset.mem_range.2 (hcol p List.mem_cons_self)),
            Finset.card_range]
        rw [hsum]
        ring
      · have hnot' (c : ℕ) : ¬ p.1 < (v ++ [c]).length := by simp; omega
        simp only [hlt, hnot', ↓reduceIte, ← Finset.mul_sum, ih hnd.2 hcol']
        ring

/-- Total conditional score of prefix `v` over a list `rem` of still-uncovered tuples. -/
def totalCondScore (D : ℕ) (rem : List (List (ℕ × ℕ))) (v : List ℕ) : ℕ :=
  (rem.map (condScore D v)).sum

/-- Defining equation for `totalCondScore`. -/
theorem totalCondScore_eq (D : ℕ) (rem : List (List (ℕ × ℕ))) (v : List ℕ) :
    totalCondScore D rem v = (rem.map (condScore D v)).sum := by rfl

/-- Pick a color `c < D` maximizing `totalCondScore D rem (v ++ [c])`. -/
def pickBestColor (D : ℕ) (rem : List (List (ℕ × ℕ))) (v : List ℕ) : ℕ :=
  ((List.range D).foldl (fun (best : ℕ × ℕ) c =>
    let sc := totalCondScore D rem (v ++ [c])
    if best.2 < sc then (c, sc) else best) (0, 0)).1

/-- Defining equation for `pickBestColor`. -/
theorem pickBestColor_eq (D : ℕ) (rem : List (List (ℕ × ℕ))) (v : List ℕ) :
    pickBestColor D rem v =
      ((List.range D).foldl (fun (best : ℕ × ℕ) c =>
        let sc := totalCondScore D rem (v ++ [c])
        if best.2 < sc then (c, sc) else best) (0, 0)).1 := by rfl

/-- `pickBestColor D rem v` returns a color `< D` maximizing `totalCondScore D rem (v ++ [c])`. -/
theorem pickBestColor_spec {D : ℕ} (hD : 0 < D) (rem : List (List (ℕ × ℕ))) (v : List ℕ) :
    pickBestColor D rem v < D ∧
      ∀ c < D, totalCondScore D rem (v ++ [c]) ≤
        totalCondScore D rem (v ++ [pickBestColor D rem v]) := by
  let f (c : ℕ) := totalCondScore D rem (v ++ [c])
  have hinv : ∀ (l : List ℕ) (best : ℕ × ℕ),
      (best.1 < D ∧ best.2 ≤ f best.1) → (∀ c ∈ l, c < D) →
      let res := l.foldl (fun (b : ℕ × ℕ) c => if b.2 < f c then (c, f c) else b) best
      res.1 < D ∧ res.2 ≤ f res.1 ∧ best.2 ≤ res.2 ∧ ∀ c ∈ l, f c ≤ res.2 := by
    intro l
    induction l with
    | nil => intro best hb _; exact ⟨hb.1, hb.2, le_rfl, by simp⟩
    | cons a as ih =>
      intro best hb hl
      dsimp only [List.foldl_cons]
      split_ifs with hlt
      · obtain ⟨h1, h2, h3, h4⟩ := ih (a, f a) ⟨hl a List.mem_cons_self, le_rfl⟩
          fun c hc => hl c (List.mem_cons_of_mem a hc)
        exact ⟨h1, h2, hlt.le.trans h3, fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc'
          exacts [h3, h4 c hc']⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih best hb fun c hc => hl c (List.mem_cons_of_mem a hc)
        exact ⟨h1, h2, h3, fun c hc => by
          rcases List.mem_cons.1 hc with rfl | hc'
          exacts [(Nat.le_of_not_lt hlt).trans h3, h4 c hc']⟩
  obtain ⟨h1, h2, _, h4⟩ := hinv (List.range D) (0, 0) ⟨hD, Nat.zero_le _⟩
    fun c hc => List.mem_range.1 hc
  rw [pickBestColor_eq]
  exact ⟨h1, fun c hc => (h4 c (List.mem_range.2 hc)).trans h2⟩

/-- Build the next length-`r` vector in `[0, D)^r` coordinate-by-coordinate via conditional
expectations. -/
def greedyNextVec (r D : ℕ) (rem : List (List (ℕ × ℕ))) : List ℕ :=
  (List.range r).foldl (fun v _ => v ++ [pickBestColor D rem v]) []

/-- Defining equation for `greedyNextVec`. -/
theorem greedyNextVec_eq (r D : ℕ) (rem : List (List (ℕ × ℕ))) :
    greedyNextVec r D rem =
      (List.range r).foldl (fun v _ => v ++ [pickBestColor D rem v]) [] := by rfl

private theorem greedyNextVec_length_and_lt {r D : ℕ} (hD : 0 < D) (rem : List (List (ℕ × ℕ))) :
    (greedyNextVec r D rem).length = r ∧ ∀ c ∈ greedyNextVec r D rem, c < D := by
  rw [greedyNextVec_eq]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [ih.1], fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    exacts [ih.2 c hc, (List.mem_singleton.1 hc).symm ▸ (pickBestColor_spec hD rem _).1]

/-- `greedyNextVec r D rem` always has length `r` and entries at most `D`. -/
theorem greedyNextVec_length_and_le (r D : ℕ) (rem : List (List (ℕ × ℕ))) :
    (greedyNextVec r D rem).length = r ∧ ∀ c ∈ greedyNextVec r D rem, c ≤ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [greedyNextVec_eq]
    induction r with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp [ih.1], fun c hc => ?_⟩
      rcases List.mem_append.1 hc with hc | hc
      exacts [ih.2 c hc, by rw [List.mem_singleton.1 hc, pickBestColor_eq]; simp]
  · exact ⟨(greedyNextVec_length_and_lt hD rem).1,
      fun c hc => ((greedyNextVec_length_and_lt hD rem).2 c hc).le⟩

private theorem greedyNextVec_score_ge {r D t : ℕ} (hD : 1 ≤ D) {rem : List (List (ℕ × ℕ))}
    (hrem : ∀ ts ∈ rem, IsValidTuple r D t ts) :
    totalCondScore D rem [] ≤ totalCondScore D rem (greedyNextVec r D rem) := by
  have hstep (v : List ℕ) :
      totalCondScore D rem v ≤ totalCondScore D rem (v ++ [pickBestColor D rem v]) := by
    have hsum : ∑ c ∈ Finset.range D, totalCondScore D rem (v ++ [c]) =
        D * totalCondScore D rem v := by
      simp only [totalCondScore_eq]
      induction rem with
      | nil => simp
      | cons ts rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Nat.mul_add]
        have hts := hrem ts List.mem_cons_self
        rw [sum_condScore_append_eq hts.2.1 (fun p hp => (hts.2.2 p hp).2) v,
          ih fun ts' h => hrem ts' (List.mem_cons_of_mem _ h)]
    have hle : D * totalCondScore D rem v ≤
        D * totalCondScore D rem (v ++ [pickBestColor D rem v]) := by
      rw [← hsum]
      exact (Finset.sum_le_sum fun c hc =>
        (pickBestColor_spec hD rem v).2 c (Finset.mem_range.1 hc)).trans_eq (by simp)
    exact Nat.le_of_mul_le_mul_left hle hD
  suffices ∀ (k : ℕ) (v : List ℕ),
      totalCondScore D rem v ≤
        totalCondScore D rem ((List.range k).foldl (fun w _ => w ++ [pickBestColor D rem w]) v) by
    simpa [greedyNextVec_eq] using this r []
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro v
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    exact (hstep v).trans (ih _)

/-- **One-round reduction lemma**: removing tuples missed by `greedyNextVec r D rem` shrinks `rem`
by at least a factor `1 - ((D - 1) / D) ^ t`. -/
theorem greedyNextVec_remaining_le {r D t : ℕ} {rem : List (List (ℕ × ℕ))}
    (hrem : ∀ ts ∈ rem, IsValidTuple r D t ts) :
    D ^ t * (rem.filter (vecHitsTuple D (greedyNextVec r D rem))).length ≤
      (D ^ t - (D - 1) ^ t) * rem.length := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hnil : rem.filter (vecHitsTuple 0 (greedyNextVec r 0 rem)) = [] :=
        List.filter_eq_nil_iff.2 fun ts hts => by
          simp [List.eq_nil_of_length_eq_zero (hrem ts hts).1, vecHitsTuple]
      simp [hnil]
    · simp [Nat.zero_pow ht]
  set v := greedyNextVec r D rem
  have hvlen : v.length = r := (greedyNextVec_length_and_le r D rem).1
  have hsc := greedyNextVec_score_ge hD hrem
  have hinit : totalCondScore D rem [] = rem.length * (D - 1) ^ t := by
    rw [totalCondScore_eq]
    have hmap : ∀ ts ∈ rem, condScore D [] ts = (D - 1) ^ t := fun ts hts => by
      rw [condScore_eq]
      simp [List.map_const', (hrem ts hts).1]
    rw [List.map_congr_left hmap]
    simp
  have hfin_elem : ∀ ts ∈ rem, condScore D v ts = if vecHitsTuple D v ts then 0 else D ^ t := by
    intro ts hts
    have hval := hrem ts hts
    rw [condScore_eq_pow, vecHitsTuple, hvlen]
    have hany : ts.any (fun p => decide (p.1 < r) && decide (v.getD p.1 D = p.2)) =
        ts.any (fun p => decide (v.getD p.1 D = p.2)) :=
      Bool.eq_iff_iff.2 (by
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun ⟨p, hp, _, h2⟩ => ⟨p, hp, h2⟩,
          fun ⟨p, hp, h2⟩ => ⟨p, hp, (hval.2.2 p hp).1, h2⟩⟩)
    have hge : ts.countP (fun p => decide (r ≤ p.1)) = 0 :=
      List.countP_eq_zero.2 fun p hp => by
        simpa only [decide_eq_true_eq, not_le] using (hval.2.2 p hp).1
    have hlt : ts.countP (fun p => decide (p.1 < r)) = t := by
      rw [List.countP_eq_length.2 fun p hp => decide_eq_true (hval.2.2 p hp).1, hval.1]
    rw [hany, hge, hlt]
    simp
  have hfin : totalCondScore D rem v + D ^ t * (rem.filter (vecHitsTuple D v)).length =
      D ^ t * rem.length := by
    rw [totalCondScore_eq]
    suffices ∀ l : List (List (ℕ × ℕ)),
        (∀ ts ∈ l, condScore D v ts = if vecHitsTuple D v ts then 0 else D ^ t) →
        (l.map (condScore D v)).sum + D ^ t * (l.filter (vecHitsTuple D v)).length =
          D ^ t * l.length from this rem hfin_elem
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hl
      have ih' := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons,
        hl x List.mem_cons_self]
      cases vecHitsTuple D v x
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_add, mul_one]; omega
      · simp only [↓reduceIte, List.length_cons, zero_add, mul_add, mul_one]; omega
  have hle1 : (D - 1) ^ t * rem.length ≤ D ^ t * rem.length :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le D 1) t)
  have hsc' : (D - 1) ^ t * rem.length ≤ totalCondScore D rem v := by
    rw [hinit, mul_comm] at hsc; exact hsc
  rw [Nat.sub_mul]
  omega

/-- Executable check that a list of `(coord, color)` pairs has pairwise distinct coordinates. -/
@[expose] def hasDistinctCoords (ts : List (ℕ × ℕ)) : Bool :=
  (List.range ts.length).all fun i =>
    (List.range ts.length).all fun j =>
      decide (i = j) || decide ((ts.getD i (0, 0)).1 ≠ (ts.getD j (0, 0)).1)

private theorem hasDistinctCoords_iff (ts : List (ℕ × ℕ)) :
    hasDistinctCoords ts = true ↔ (ts.map Prod.fst).Nodup := by
  simp only [hasDistinctCoords, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.Nodup, List.pairwise_iff_getElem, List.length_map, List.getElem_map]
  refine ⟨fun h i j hi hj hij => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
        using (h i hi j hj).resolve_left hij.ne,
    fun h i hi j hj => (eq_or_ne i j).imp_right fun hne => by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact hne.lt_or_gt.elim (h i j hi hj) fun hij => (h j i hj hi hij).symm⟩

/-- Fuel-capped enumeration of all valid `t`-tuples in `[0, r) × [0, D)` via base-`(r * D)` digits.
-/
def enumBadTuplesCapped (r D t M : ℕ) : List (List (ℕ × ℕ)) :=
  if r * D = 0 then []
  else ((List.range (min M ((r * D) ^ t))).map fun code =>
    (Cslib.Radix.baseDigits (r * D) t code).map fun x => (x / D, x % D)).filter hasDistinctCoords

/-- Defining equation for `enumBadTuplesCapped`. -/
theorem enumBadTuplesCapped_eq_def (r D t M : ℕ) :
    enumBadTuplesCapped r D t M =
      if r * D = 0 then []
      else ((List.range (min M ((r * D) ^ t))).map fun code =>
        (Cslib.Radix.baseDigits (r * D) t code).map fun x => (x / D, x % D)).filter
        hasDistinctCoords := by rfl

private theorem mem_enumBadTuplesCapped_of_valid {r D t M : ℕ} (hr : 0 < r) (hD : 0 < D)
    (hM : (r * D) ^ t ≤ M) {ts : List (ℕ × ℕ)} (hts : IsValidTuple r D t ts) :
    ts ∈ enumBadTuplesCapped r D t M := by
  rcases hts with ⟨rfl, hnd, hlt⟩
  obtain ⟨code, hcode, hbase⟩ := Cslib.Radix.exists_baseDigits_eq (B := r * D)
    (fun k : Fin ts.length => D * ts[k.val].1 + ts[k.val].2) fun k => by
      have h := hlt _ (List.getElem_mem k.isLt)
      nlinarith [h.1, h.2]
  rw [enumBadTuplesCapped_eq_def, ite_eq_right (Nat.mul_pos hr hD).ne', List.mem_filter,
    List.mem_map]
  refine ⟨⟨code, List.mem_range.2 (by rw [Nat.min_eq_right hM]; exact hcode),
    List.ext_getElem (by simp) fun k _ hk => ?_⟩, (hasDistinctCoords_iff ts).2 hnd⟩
  have hget := hbase ⟨k, hk⟩
  rw [List.getD_eq_getElem _ _ (by simpa [Cslib.Radix.length_baseDigits] using hk)] at hget
  simp [List.getElem_map, hget, Nat.mul_add_div hD,
    Nat.div_eq_of_lt (hlt _ (List.getElem_mem hk)).2,
    Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hk)).2]

/-- Number of rows `u₁` in the Stage 3 anti-universal table for parameters `(r, D, t)`. -/
def stage3Size (r D t : ℕ) : ℕ :=
  let t' := min r t
  let q := (D ^ t' + (D - 1) ^ t' - 1) / (D - 1) ^ t'
  q * (Nat.clog 2 ((r * D) ^ t' + 1) + 1)

/-- Defining equation for `stage3Size`. -/
theorem stage3Size_eq (r D t : ℕ) :
    stage3Size r D t =
      let t' := min r t
      let q := (D ^ t' + (D - 1) ^ t' - 1) / (D - 1) ^ t'
      q * (Nat.clog 2 ((r * D) ^ t' + 1) + 1) := by rfl

/-- `stage3Size r D t` is positive whenever `2 ≤ D`. -/
theorem stage3Size_pos {r D : ℕ} (hD : 2 ≤ D) (t : ℕ) : 0 < stage3Size r D t := by
  rw [stage3Size_eq]
  dsimp only
  have h1 : 0 < (D - 1) ^ min r t := Nat.pow_pos (by omega)
  have h2 : (D - 1) ^ min r t ≤ D ^ min r t := Nat.pow_le_pow_left (Nat.sub_le D 1) _
  exact Nat.mul_pos (Nat.div_pos (by omega) h1) (Nat.succ_pos _)

/-- Fuel-capped Stage 3 anti-universal table builder running in `ComputableInPolyTime` in `M`. -/
def antiUniversalTableCapped (r D t M : ℕ) : List (List ℕ) :=
  let t' := min r t
  ((List.range (min M (stage3Size r D t))).foldl
    (fun (st : List (List ℕ) × List (List (ℕ × ℕ))) _ =>
      let v := greedyNextVec r D st.2
      (st.1 ++ [v], st.2.filter (vecHitsTuple D v)))
    ([], enumBadTuplesCapped r D t' M)).1

/-- Defining equation for `antiUniversalTableCapped`. -/
theorem antiUniversalTableCapped_eq_def (r D t M : ℕ) :
    antiUniversalTableCapped r D t M =
      let t' := min r t
      ((List.range (min M (stage3Size r D t))).foldl
        (fun (st : List (List ℕ) × List (List (ℕ × ℕ))) _ =>
          let v := greedyNextVec r D st.2
          (st.1 ++ [v], st.2.filter (vecHitsTuple D v)))
        ([], enumBadTuplesCapped r D t' M)).1 := by rfl

/-- Uncapped Stage 3 deterministic anti-universal table `A₁` of `stage3Size r D t` rows. -/
def antiUniversalTable (r D t : ℕ) : List (List ℕ) :=
  antiUniversalTableCapped r D t (max ((r * D) ^ min r t) (stage3Size r D t))

/-- Defining equation for `antiUniversalTable`. -/
theorem antiUniversalTable_eq (r D t : ℕ) :
    antiUniversalTable r D t =
      antiUniversalTableCapped r D t (max ((r * D) ^ min r t) (stage3Size r D t)) := by rfl

/-- `antiUniversalTableCapped` agrees with `antiUniversalTable` when `M` dominates both
`(r * D) ^ min r t` and `stage3Size r D t`. -/
theorem antiUniversalTableCapped_eq {r D t M : ℕ}
    (hW : (r * D) ^ min r t ≤ M) (hu : stage3Size r D t ≤ M) :
    antiUniversalTableCapped r D t M = antiUniversalTable r D t := by
  rw [antiUniversalTable_eq, antiUniversalTableCapped_eq_def, antiUniversalTableCapped_eq_def]
  dsimp only
  rw [enumBadTuplesCapped_eq_def, enumBadTuplesCapped_eq_def,
    Nat.min_eq_right hu, Nat.min_eq_right (le_max_right _ _),
    Nat.min_eq_right hW, Nat.min_eq_right (le_max_left _ _)]

private theorem antiUniversalTable_fold_len_rows (r D : ℕ) (initRem : List (List (ℕ × ℕ))) :
    ∀ k,
      let res := (List.range k).foldl
        (fun (st : List (List ℕ) × List (List (ℕ × ℕ))) _ =>
          let v := greedyNextVec r D st.2
          (st.1 ++ [v], st.2.filter (vecHitsTuple D v)))
        ([], initRem)
      res.1.length = k ∧ (0 < D → ∀ v ∈ res.1, v.length = r ∧ ∀ c ∈ v, c < D) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, by simp⟩
  | succ k ih =>
    obtain ⟨hlen, hrows⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [hlen], fun hD w hw => ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    exacts [hrows hD w hw, (List.mem_singleton.1 hw).symm ▸ greedyNextVec_length_and_lt hD _]

private theorem antiUniversalTable_fold_inv {r D t' M : ℕ} (hr : 0 < r) (hD : 2 ≤ D) (k : ℕ) :
    let res := (List.range k).foldl
      (fun (st : List (List ℕ) × List (List (ℕ × ℕ))) _ =>
        let v := greedyNextVec r D st.2
        (st.1 ++ [v], st.2.filter (vecHitsTuple D v)))
      ([], enumBadTuplesCapped r D t' M)
    (∀ ts ∈ res.2, IsValidTuple r D t' ts) ∧
    (∀ ts ∈ enumBadTuplesCapped r D t' M, ts ∈ res.2 ∨ ∃ v ∈ res.1, vecHitsTuple D v ts = false) ∧
    (D ^ t') ^ k * res.2.length ≤ (D ^ t' - (D - 1) ^ t') ^ k * (r * D) ^ t' := by
  induction k with
  | zero =>
    have hrD := Nat.mul_pos hr (by omega : 0 < D)
    simp only [List.range_zero, List.foldl_nil, pow_zero, one_mul, enumBadTuplesCapped_eq_def,
      ite_eq_right hrD.ne']
    refine ⟨fun _ h => ?_, fun _ h => Or.inl h, (List.length_filter_le _ _).trans (by simp)⟩
    obtain ⟨⟨code, _, rfl⟩, hd⟩ := (List.mem_filter.1 h).imp_left List.mem_map.1
    exact ⟨by simp, (hasDistinctCoords_iff _).1 hd, fun _ hp =>
      let ⟨x, hx, he⟩ := List.mem_map.1 hp
      he ▸ ⟨(Nat.div_lt_iff_lt_mul (by omega)).2 (Cslib.Radix.mem_baseDigits_lt hrD t' code x hx),
        Nat.mod_lt x (by omega)⟩⟩
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact ⟨fun ts hts => ih.1 ts (List.mem_of_mem_filter hts), fun ts hts =>
      (ih.2.1 ts hts).elim
        (fun h => if ht : vecHitsTuple D _ ts = true then Or.inl (List.mem_filter.2 ⟨h, ht⟩)
          else Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, Bool.eq_false_iff.2 ht⟩)
        fun ⟨w, hw, hm⟩ => Or.inr ⟨w, List.mem_append_left _ hw, hm⟩,
      by
        rw [pow_succ, pow_succ']
        nlinarith [Nat.mul_le_mul_left ((D ^ t') ^ k) (greedyNextVec_remaining_le ih.1),
          Nat.mul_le_mul_left (D ^ t' - (D - 1) ^ t') ih.2.2]⟩

/-- Length of `antiUniversalTable r D t` equals `stage3Size r D t`. -/
@[simp, scoped grind =]
theorem length_antiUniversalTable (r D t : ℕ) :
    (antiUniversalTable r D t).length = stage3Size r D t := by
  rw [antiUniversalTable_eq, antiUniversalTableCapped_eq_def, Nat.min_eq_right (le_max_right _ _)]
  exact (antiUniversalTable_fold_len_rows r D _ (stage3Size r D t)).1

/-- Every row of `antiUniversalTable r D t` has length `r` and entries `< D` whenever `0 < D`. -/
theorem mem_antiUniversalTable {r D : ℕ} (hD : 0 < D) (t : ℕ) {v : List ℕ}
    (hv : v ∈ antiUniversalTable r D t) : v.length = r ∧ ∀ c ∈ v, c < D := by
  rw [antiUniversalTable_eq, antiUniversalTableCapped_eq_def,
    Nat.min_eq_right (le_max_right _ _)] at hv
  exact (antiUniversalTable_fold_len_rows r D _ (stage3Size r D t)).2 hD v hv

private theorem stage3_strict_decay {W D t' : ℕ} (hD : 2 ≤ D) :
    let q := (D ^ t' + (D - 1) ^ t' - 1) / (D - 1) ^ t'
    let u₁ := q * (Nat.clog 2 (W + 1) + 1)
    (D ^ t' - (D - 1) ^ t') ^ u₁ * W < (D ^ t') ^ u₁ := by
  intro q u₁
  have h1 : 0 < (D - 1) ^ t' := Nat.pow_pos (by omega)
  have hq : 1 ≤ q := Nat.div_pos (by have := Nat.pow_le_pow_left (Nat.sub_le D 1) t'; omega) h1
  have hratio : (D ^ t' - (D - 1) ^ t') * q ≤ (q - 1) * D ^ t' := by
    have hlt : D ^ t' + (D - 1) ^ t' - 1 < q * (D - 1) ^ t' + (D - 1) ^ t' := Nat.lt_div_mul_add h1
    zify [Nat.pow_le_pow_left (Nat.sub_le D 1) t', hq,
      show 1 ≤ D ^ t' + (D - 1) ^ t' by omega] at hlt ⊢
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right (a := q ^ u₁) <| by
    rw [mul_right_comm]
    exact (Nat.mul_le_mul (by simpa only [mul_pow] using Nat.pow_le_pow_left hratio u₁)
      ((Nat.le_add_right W 1).trans (Nat.le_pow_clog (b := 2) (by decide) _))).trans_lt <| by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_lt_mul_of_pos_right
        (n := 2 ^ Nat.clog 2 (W + 1) * (q - 1) ^ u₁)
        (Cslib.ForMathlib.Nat.two_pow_mul_pred_pow_mul_succ_lt hq _)
        (Nat.pow_pos (Nat.pow_pos (by omega : 0 < D) (n := t')) (n := u₁))

/-- **Stage 3 anti-universality**: for `2 ≤ D`, every `I ⊆ [0, r)` of size at most `t` and every
color function `f : ℕ → ℕ` are completely missed by some row of `antiUniversalTable r D t`. -/
theorem antiUniversalTable_separates {r D t : ℕ} (hD : 2 ≤ D) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < r) (hcard : I.card ≤ t) (f : ℕ → ℕ) :
    ∃ row < (antiUniversalTable r D t).length,
      ∀ i ∈ I, ((antiUniversalTable r D t).getD row []).getD i 0 ≠ f i := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, length_antiUniversalTable 0 D t ▸ stage3Size_pos hD t,
      fun i hi => absurd (hI i hi) (Nat.not_lt_zero i)⟩
  have hsub : I ⊆ Finset.range r := fun i hi => Finset.mem_range.2 (hI i hi)
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq
    (show min r t - I.card ≤ (Finset.range r \ I).card by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
      omega)
  have hfold := antiUniversalTable_fold_inv (t' := min r t)
    (M := max ((r * D) ^ min r t) (stage3Size r D t)) hr hD (stage3Size r D t)
  obtain ⟨v, hv_mem, hv_miss⟩ := (hfold.2.1 _ <| mem_enumBadTuplesCapped_of_valid hr (by omega)
    (le_max_left _ _) (ts := (I ∪ J).toList.map fun i => (i, if f i < D then f i else 0))
    ⟨by
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_range r)
        simp only [List.length_map, Finset.length_toList,
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hJsub), hJcard]
        omega,
      by simpa [List.map_map, Function.comp_def] using Finset.nodup_toList (I ∪ J),
      fun _ hp => let ⟨i, hi, he⟩ := List.mem_map.1 hp
        he ▸ ⟨Finset.mem_range.1 (Finset.union_subset hsub (hJsub.trans Finset.sdiff_subset)
          (Finset.mem_toList.1 hi)), by split_ifs <;> omega⟩⟩).resolve_left
    fun hmem => absurd ((Nat.le_mul_of_pos_right _ (List.length_pos_of_mem hmem)).trans hfold.2.2)
      (not_le_of_gt <| stage3Size_eq r D t ▸
        stage3_strict_decay (W := (r * D) ^ min r t) (t' := min r t) hD)
  obtain ⟨row, hrow, rfl⟩ := List.mem_iff_getElem.1 (show v ∈ antiUniversalTable r D t by
    rwa [antiUniversalTable_eq, antiUniversalTableCapped_eq_def,
      Nat.min_eq_right (le_max_right _ _)])
  refine ⟨row, hrow, fun i hi => ?_⟩
  have ⟨hlen, hlt⟩ := mem_antiUniversalTable (by omega) t (List.getElem_mem hrow)
  rw [List.getD_eq_getElem _ _ hrow, List.getD_eq_getElem _ _ (hlen.symm ▸ hI i hi)]
  exact if hfi : f i < D then by
    simpa only [decide_eq_true_eq, List.getD_eq_getElem _ _ (hlen.symm ▸ hI i hi)] using
      List.any_eq_false.1 hv_miss (i, f i)
        (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.subset_union_left hi), by simp [hfi]⟩)
  else Nat.ne_of_lt ((hlt _ (List.getElem_mem (hlen.symm ▸ hI i hi))).trans_le (not_lt.1 hfi))

/-! ### Combined three-stage explicit partition system -/

/-- Executable parameter record for the three-stage explicit hypergraph partition system. -/
structure PartitionParams where
  /-- Number of partitions `L`. -/
  numPartitions : ℕ
  /-- Number of blocks per partition `D`. -/
  numParts : ℕ
  /-- Number of buckets `b` in Stage 2. -/
  buckets : ℕ
  /-- Per-bucket threshold `t` in Stage 3. -/
  bucketCap : ℕ
  /-- Half the polynomial-hash independence degree `m` (`2m`-wise independence in Stage 2). -/
  halfIndep : ℕ
  /-- Target number of partitions `ℓ` separated by the system. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `PartitionParams` (binary `numPartitions`, unary small parameters). -/
enc_structure encPartitionParams : PartitionParams where
  numPartitions : encNat,
  numParts : encUnary,
  buckets : encUnary,
  bucketCap : encUnary,
  halfIndep : encUnary,
  target : encUnary

attribute [fun_prop] encPartitionParams_numPartitions_polyTime
  encPartitionParams_numParts_polyTime encPartitionParams_buckets_polyTime
  encPartitionParams_bucketCap_polyTime encPartitionParams_halfIndep_polyTime
  encPartitionParams_target_polyTime encPartitionParams_mk_polyTime

/-- Evaluate the three-stage block index of element `x` in partition `i` given precomputed Stage 1
primes `primes` and Stage 3 anti-universal table `A₁`. -/
def explicitPartEval (p : PartitionParams) (primes : List ℕ) (A₁ : List (List ℕ))
    (x i : ℕ) : ℕ :=
  let T₁ := stage1Count p.numPartitions p.target
  let r := stage1Bound p.numPartitions p.target
  let P := stage2Prime r p.buckets
  let H₂ := P ^ (2 * p.halfIndep)
  let rest := x / T₁
  let y := i % max 1 (primes.getD (x % T₁) 1)
  let k := bucketOf P p.buckets (2 * p.halfIndep) (rest % H₂) y
  let row := (Cslib.Radix.baseDigits A₁.length p.buckets (rest / H₂)).getD k 0
  (A₁.getD row []).getD y 0

/-- Defining equation for `explicitPartEval`. -/
theorem explicitPartEval_eq (p : PartitionParams) (primes : List ℕ) (A₁ : List (List ℕ))
    (x i : ℕ) :
    explicitPartEval p primes A₁ x i =
      let T₁ := stage1Count p.numPartitions p.target
      let r := stage1Bound p.numPartitions p.target
      let P := stage2Prime r p.buckets
      let H₂ := P ^ (2 * p.halfIndep)
      let rest := x / T₁
      let y := i % max 1 (primes.getD (x % T₁) 1)
      let k := bucketOf P p.buckets (2 * p.halfIndep) (rest % H₂) y
      let row := (Cslib.Radix.baseDigits A₁.length p.buckets (rest / H₂)).getD k 0
      (A₁.getD row []).getD y 0 := by rfl

/-- Total universe size `T₁ * P ^ (2 * m) * u₁ ^ b` of the three-stage explicit partition system. -/
def explicitSize (p : PartitionParams) : ℕ :=
  let r := stage1Bound p.numPartitions p.target
  stage1Count p.numPartitions p.target *
    stage2Prime r p.buckets ^ (2 * p.halfIndep) *
    stage3Size r p.numParts p.bucketCap ^ p.buckets

/-- Defining equation for `explicitSize`. -/
theorem explicitSize_eq (p : PartitionParams) :
    explicitSize p =
      let r := stage1Bound p.numPartitions p.target
      stage1Count p.numPartitions p.target *
        stage2Prime r p.buckets ^ (2 * p.halfIndep) *
        stage3Size r p.numParts p.bucketCap ^ p.buckets := by rfl

/-- `explicitSize p` is positive whenever `2 ≤ p.numParts`. -/
theorem explicitSize_pos {p : PartitionParams} (hD : 2 ≤ p.numParts) : 0 < explicitSize p := by
  rw [explicitSize_eq]
  exact Nat.mul_pos (Nat.mul_pos (stage1Count_pos _ _)
    (Nat.pow_pos (stage2Prime_spec _ _).1.pos)) (Nat.pow_pos (stage3Size_pos hD _))

private theorem explicitPartEval_lt {p : PartitionParams} (hD : 2 ≤ p.numParts) (x i : ℕ) :
    explicitPartEval p (stage1Primes p.numPartitions p.target)
      (antiUniversalTable (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap) x i <
      p.numParts := by
  set r := stage1Bound p.numPartitions p.target
  set A₁ := antiUniversalTable r p.numParts p.bucketCap
  have hu1 : 0 < A₁.length := by
    rw [length_antiUniversalTable]
    exact stage3Size_pos hD _
  rw [explicitPartEval_eq]
  dsimp only
  set y := i % max 1 ((stage1Primes p.numPartitions p.target).getD
    (x % stage1Count p.numPartitions p.target) 1)
  set row := (Cslib.Radix.baseDigits A₁.length p.buckets
    (x / stage1Count p.numPartitions p.target /
      stage2Prime r p.buckets ^ (2 * p.halfIndep))).getD
    (bucketOf (stage2Prime r p.buckets) p.buckets (2 * p.halfIndep)
      (x / stage1Count p.numPartitions p.target %
        stage2Prime r p.buckets ^ (2 * p.halfIndep)) y) 0
  have hrow : row < A₁.length := Cslib.Radix.getD_baseDigits_lt hu1
  rw [List.getD_eq_getElem _ _ hrow]
  have hmem := mem_antiUniversalTable (by omega) p.bucketCap (List.getElem_mem hrow)
  by_cases hy : y < r
  · rw [List.getD_eq_getElem _ _ (hmem.1.symm ▸ hy)]
    exact hmem.2 _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : A₁[row].length ≤ y), Option.getD_none]
    omega

/-- **Three-stage explicit hypergraph partition system** `B(u, L, D, ℓ)`. -/
def explicitPartitionSystem (p : PartitionParams) (hD : 2 ≤ p.numParts) :
    HypergraphPartitionSystem where
  size := explicitSize p
  numPartitions := p.numPartitions
  numParts := p.numParts
  part x i :=
    explicitPartEval p (stage1Primes p.numPartitions p.target)
      (antiUniversalTable (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap) x i
  part_lt x _ i _ := explicitPartEval_lt hD x i

/-- The universe size of `explicitPartitionSystem p hD` is `explicitSize p`. -/
@[simp, scoped grind =]
theorem explicitPartitionSystem_size (p : PartitionParams) (hD : 2 ≤ p.numParts) :
    (explicitPartitionSystem p hD).size = explicitSize p := by rfl

/-- The number of partitions of `explicitPartitionSystem p hD` is `p.numPartitions`. -/
@[simp, scoped grind =]
theorem explicitPartitionSystem_numPartitions (p : PartitionParams) (hD : 2 ≤ p.numParts) :
    (explicitPartitionSystem p hD).numPartitions = p.numPartitions := by rfl

/-- The number of blocks per partition of `explicitPartitionSystem p hD` is `p.numParts`. -/
@[simp, scoped grind =]
theorem explicitPartitionSystem_numParts (p : PartitionParams) (hD : 2 ≤ p.numParts) :
    (explicitPartitionSystem p hD).numParts = p.numParts := by rfl

/-- Defining equation for `(explicitPartitionSystem p hD).part`. -/
theorem explicitPartitionSystem_part (p : PartitionParams) (hD : 2 ≤ p.numParts) (x i : ℕ) :
    (explicitPartitionSystem p hD).part x i =
      explicitPartEval p (stage1Primes p.numPartitions p.target)
        (antiUniversalTable (stage1Bound p.numPartitions p.target) p.numParts p.bucketCap)
        x i := by rfl

private theorem triple_encode_decode {T₁ H₂ U₃ idx₁ s aTuple : ℕ}
    (hidx₁ : idx₁ < T₁) (hs : s < H₂) (ha : aTuple < U₃) :
    let x := idx₁ + T₁ * (s + H₂ * aTuple)
    x < T₁ * H₂ * U₃ ∧ x % T₁ = idx₁ ∧ (x / T₁) % H₂ = s ∧ (x / T₁) / H₂ = aTuple := by
  have hT₁ : 0 < T₁ := Nat.zero_lt_of_lt hidx₁
  have hH₂ : 0 < H₂ := Nat.zero_lt_of_lt hs
  have hinner : s + H₂ * aTuple < H₂ * U₃ :=
    (Nat.add_lt_add_right hs _).trans_le ((by ring : H₂ + H₂ * aTuple = H₂ * (aTuple + 1)) ▸
      Nat.mul_le_mul_left _ ha)
  have hlt : idx₁ + T₁ * (s + H₂ * aTuple) < T₁ * H₂ * U₃ :=
    (Nat.add_lt_add_right hidx₁ _).trans_le <|
      calc T₁ + T₁ * (s + H₂ * aTuple) = T₁ * (s + H₂ * aTuple + 1) := by ring
        _ ≤ T₁ * (H₂ * U₃) := Nat.mul_le_mul_left _ hinner
        _ = T₁ * H₂ * U₃ := by ring
  have hdiv1 : (idx₁ + T₁ * (s + H₂ * aTuple)) / T₁ = s + H₂ * aTuple := by
    rw [Nat.add_mul_div_left _ _ hT₁, Nat.div_eq_of_lt hidx₁, zero_add]
  exact ⟨hlt, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hidx₁],
    by rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs],
    by rw [hdiv1, Nat.add_mul_div_left _ _ hH₂, Nat.div_eq_of_lt hs, zero_add]⟩

/-- **Combined separation theorem**: whenever the Stage 2 Bellare–Rompel tail bound is `< 1`,
`explicitPartitionSystem p hD` separates up to `p.target` partitions. -/
theorem explicitPartitionSystem_separates (p : PartitionParams) (hD : 2 ≤ p.numParts)
    (hb : 1 ≤ p.buckets) {μ a : ℝ}
    (hμ : (p.target : ℝ) * (1 / (p.buckets : ℝ) +
      1 / (stage2Prime (stage1Bound p.numPartitions p.target) p.buckets : ℝ)) ≤ μ)
    (hmμ : 2 * (p.halfIndep : ℝ) ≤ 3 * μ) (ha : 0 < a)
    (hgap : μ + a ≤ (p.bucketCap : ℝ) + 1)
    (htail : (p.buckets : ℝ) * (2 * (3 * (p.halfIndep : ℝ) * μ / a ^ 2) ^ p.halfIndep) < 1) :
    (explicitPartitionSystem p hD).Separates p.target := by
  classical
  intro I f hI hcard
  set T₁ := stage1Count p.numPartitions p.target
  set r := stage1Bound p.numPartitions p.target
  set P := stage2Prime r p.buckets
  set H₂ := P ^ (2 * p.halfIndep)
  set A₁ := antiUniversalTable r p.numParts p.bucketCap
  set u₁ := stage3Size r p.numParts p.bucketCap
  have hA₁_len : A₁.length = u₁ := length_antiUniversalTable r p.numParts p.bucketCap
  obtain ⟨idx₁, hidx₁, hinj⟩ := exists_prime_injOn I hI hcard
  have hidx₁_T₁ : idx₁ < T₁ := by simpa [length_stage1Primes] using hidx₁
  let q := (stage1Primes p.numPartitions p.target)[idx₁]
  have hq_spec := mem_stage1Primes (List.getElem_mem hidx₁)
  let S : Finset ℕ := I.image fun i => i % q
  have hS_lt : ∀ y ∈ S, y < r := fun y hy => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact (Nat.mod_lt i hq_spec.1.pos).trans_le hq_spec.2
  obtain ⟨s, hs_lt, hs_load⟩ := exists_hash_bucketLoad_le S hS_lt
    (Finset.card_image_le.trans hcard) hμ hmμ ha hgap htail
  let fS (y : ℕ) : ℕ := if h : ∃ i ∈ I, i % q = y then f h.choose else 0
  have hbucket (k : Fin p.buckets) :
      ∃ row < u₁, ∀ y ∈ S.filter (fun y => bucketOf P p.buckets (2 * p.halfIndep) s y = k.val),
        (A₁.getD row []).getD y 0 ≠ fS y := by
    obtain ⟨row, hrow, hmiss⟩ := antiUniversalTable_separates hD
      (S.filter fun y => bucketOf P p.buckets (2 * p.halfIndep) s y = k.val)
      (fun y hy => hS_lt y (Finset.mem_filter.1 hy).1) (hs_load k.val k.isLt) fS
    exact ⟨row, hA₁_len ▸ hrow, hmiss⟩
  choose rows hrows_lt hrows_miss using hbucket
  obtain ⟨aTuple, ha_lt, ha_dig⟩ := Cslib.Radix.exists_baseDigits_eq rows hrows_lt
  obtain ⟨hx_lt, hmod1, hmod2, hdiv2⟩ := triple_encode_decode hidx₁_T₁ hs_lt ha_lt
  refine ⟨idx₁ + T₁ * (s + H₂ * aTuple),
    by rw [explicitPartitionSystem_size, explicitSize_eq]; exact hx_lt, fun i hi => ?_⟩
  have hidx₁' : idx₁ < (stage1Primes p.numPartitions p.target).length := by
    simpa [explicitPartitionSystem_numPartitions] using hidx₁
  have hmax_q : max 1 (stage1Primes p.numPartitions p.target)[idx₁] = q :=
    Nat.max_eq_right hq_spec.1.one_lt.le
  rw [explicitPartitionSystem_part, explicitPartEval_eq]
  dsimp only
  rw [hmod1, hmod2, hdiv2, List.getD_eq_getElem _ _ hidx₁', hmax_q, hA₁_len]
  have hk_lt : bucketOf P p.buckets (2 * p.halfIndep) s (i % q) < p.buckets :=
    bucketOf_lt (by omega) _ _ _
  rw [ha_dig ⟨_, hk_lt⟩]
  have hfS_eq : fS (i % q) = f i := by
    have hex : ∃ i' ∈ I, i' % q = i % q := ⟨i, hi, rfl⟩
    simp only [fS, hex, ↓reduceDIte]
    exact congrArg f (hinj hex.choose_spec.1 hi hex.choose_spec.2)
  rw [← hfS_eq]
  exact hrows_miss ⟨_, hk_lt⟩ (i % q) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hi, rfl⟩)

end Cslib.PCP

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib.PCP

-- Non-vacuity check: `antiUniversalTable` on `(r = 3, D = 2, t = 1)` builds a valid table.
private example :
    0 < (antiUniversalTable 3 2 1).length ∧
      ∀ v ∈ antiUniversalTable 3 2 1, v.length = 3 ∧ ∀ c ∈ v, c < 2 :=
  ⟨by rw [length_antiUniversalTable]; exact stage3Size_pos (by decide) 1,
    fun _ hv => mem_antiUniversalTable (by decide) 1 hv⟩

-- Non-vacuity check: `explicitPartitionSystem_separates` applies with
-- `bucketCap < target < numPartitions`.
private example :
    let p : PartitionParams := ⟨200, 3, 4, 50, 4, 100⟩
    p.bucketCap < p.target ∧ p.target < p.numPartitions ∧
      (explicitPartitionSystem p (by decide)).Separates p.target := by
  refine ⟨by decide, by decide,
    explicitPartitionSystem_separates (μ := 26) (a := 25) _ (by decide) (by decide)
      ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hP : (100 : ℝ) ≤ stage2Prime (stage1Bound 200 100) 4 := by
    have hT : 100 ≤ stage1Count 200 100 := by rw [stage1Count_eq]; nlinarith
    have hr : 100 ≤ stage1Bound 200 100 := by rw [stage1Bound_eq]; nlinarith
    have hgt := (stage2Prime_spec (stage1Bound 200 100) 4).2.1
    have hP_nat : 100 ≤ stage2Prime (stage1Bound 200 100) 4 := by omega
    exact_mod_cast hP_nat
  have hinv : 1 / (stage2Prime (stage1Bound 200 100) 4 : ℝ) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) hP
  nlinarith

end Cslib.PCP
