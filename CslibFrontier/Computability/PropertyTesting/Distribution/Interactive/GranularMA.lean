/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.IdentityReduction
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import CslibFrontier.Probability.CorrelatedSampling.Grid
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Amplification
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Granular distributions and the generic MA distribution tester

Every distribution `p` on a finite domain `α` of size `n` can be rounded to a `1 / M`-grid
distribution `Cslib.Probability.CorrelatedSampling.GridDist α M` whose masses are integer
multiples of `1 / M`, incurring total variation error at most `n / (2 * M)`
(`Cslib.Probability.CorrelatedSampling.exists_gridDist_dist_le`). There are at most `(M + 1) ^ n`
such grid distributions (`Cslib.Probability.CorrelatedSampling.card_gridDist_le`), giving proof
bit-length at most `n * ⌈log₂(M + 1)⌉` (`hasCommBound_gridDist`).

Combining grid rounding with Goldreich's identity tester
(`Cslib.DistributionTesting.identityTester`) and majority amplification yields Chiesa and Gur's
generic Merlin-Arthur distribution tester for every property `P` on a finite domain
[Chiesa and Gur, Section 5.1, p. 53:7][ChiesaGur2018]: the prover supplies a grid approximation
`g : GridDist α M` to `p`, the verifier checks `NearTo g.toPMF P (ε / 2)` without drawing samples,
and then runs the amplified identity tester for `g.toPMF` at proximity `ε / 2`
(`genericMAVerifier`, `isMADistTester_genericMAVerifier`).
Choosing `k = O(√n / ε²)` and `M = O(k * n)` gives an MA tester for every distribution property
`P` using `O(√n / ε²)` samples and `O(n log(n / ε))` proof bits
(`exists_maDistTester_any_property`).

Scope note: `exists_maDistTester_any_property` formalizes the `O(√n / ε²)` worst-case special case
sketched in [ChiesaGur2018, Section 5.1, p. 53:7], which recovers the `O(√n)` worst-case sample
bound of [ChiesaGur2018, Theorem 1(1), p. 53:3] at constant `ε`, rather than the sharper
instance-optimal `O(max_{D ∈ P} ‖D‖_{2/3})` quasi-norm bound stated in Theorem 1(1). In addition,
the ITCS 2018 conference version states Theorem 1 informally for constant proximity (the full ECCC
TR17-155 version was not consulted locally), whereas the Lean theorem establishes explicit
quantitative `ε`-dependent sample and proof-length bounds for every `ε > 0`.

## Main definitions

* `Cslib.DistributionTesting.Interactive.genericMAVerifier`: Chiesa-Gur generic MA distribution
  verifier testing membership via a prover-supplied `GridDist` and amplified identity testing.

## Main results

* `Cslib.DistributionTesting.Interactive.hasCommBound_gridDist`: proof-length bound
  `|α| * ⌈log₂(M + 1)⌉` for transmitting a `GridDist α M`.
* `Cslib.DistributionTesting.Interactive.isMADistTester_genericMAVerifier`: correctness of
  `genericMAVerifier` under explicit identity-testing and error-budget inequalities.
* `Cslib.DistributionTesting.Interactive.exists_maDistTester_any_property`: Chiesa-Gur Section 5.1
  generic MA upper bound (recovering the `O(√n)` worst-case bound of Theorem 1(1) without the
  `ℓ_{2/3}` quasi-norm refinement), giving an `O(√n / ε²)`-sample, `O(n log(n / ε))`-proof-bit
  MA distribution tester for every property `P` on a finite domain and every `ε > 0`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14, Theorem 1(1) (p. 53:3) and Section 5.1 (p. 53:7)][ChiesaGur2018].
* [O. Goldreich, *The uniform distribution is complete with respect to testing identity to a fixed
  distribution*][Goldreich2016UniformComplete].

Reuses `CslibFrontier.Probability.CorrelatedSampling.Grid` (authors: Matthew Doty,
Samuel Schlesinger), and
`CslibFrontier.Computability.PropertyTesting.Distribution.IdentityReduction`,
`CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic`,
`CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Amplification`,
`CslibFrontier.Probability.StatisticalDistance.Product`, and `CslibFrontier.Tactic.LinarithCast`
(author: Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF Cslib.Probability.CorrelatedSampling
open scoped Cslib.Probability.CorrelatedSampling.GridDist

universe u

variable {α : Type u}

/-! ### Grid distribution communication bound -/

/-- A single-message proof transmitting a `GridDist α M` has communication bound at most
`|α| * ⌈log₂(M + 1)⌉` bits. -/
theorem hasCommBound_gridDist {α : Type} [Fintype α] (M : ℕ) :
    HasCommBound [.prover (GridDist α M)] (Fintype.card α * Nat.clog 2 (M + 1)) := by
  classical
  have hpow : (M + 1) ^ Fintype.card α ≤ 2 ^ (Fintype.card α * Nat.clog 2 (M + 1)) := by
    calc (M + 1) ^ Fintype.card α
        ≤ (2 ^ Nat.clog 2 (M + 1)) ^ Fintype.card α :=
          Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (M + 1)) _
      _ = 2 ^ (Fintype.card α * Nat.clog 2 (M + 1)) := by
          rw [← pow_mul, mul_comm]
  have hcard : Nat.card (GridDist α M) ≤ 2 ^ (Fintype.card α * Nat.clog 2 (M + 1)) := by
    rw [Nat.card_eq_fintype_card]
    exact (card_gridDist_le M).trans hpow
  simpa only [add_zero] using
    hasCommBound_nil.cons (t := .prover (GridDist α M)) inferInstance hcard

/-! ### Chiesa-Gur generic MA distribution verifier -/

open Classical in
/-- **Chiesa-Gur generic MA distribution verifier** [ChiesaGur2018, Section 5.1, p. 53:7]: given a
prover-supplied `1 / M`-grid distribution `g : GridDist α M`, it checks without samples whether
`g.toPMF` is `(ε / 2)`-near to `P`, and if so runs `r`-fold majority-amplified identity testing
for `g.toPMF` at proximity `ε / 2` using `2 * r * k` samples. -/
@[expose] noncomputable def genericMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (P : Set (PMF α)) (ε : ℝ) (M : ℕ) [NeZero M] (k r : ℕ) :
    MADistVerifier α (GridDist α M) where
  samples := 2 * r * k
  verify g x :=
    if NearTo g.toPMF P (ε / 2) then
      majorityRule (Cslib.DistributionTesting.identityTester g.toPMF k (ε / 2)) r x
    else
      PMF.pure false

/-- Correctness of `genericMAVerifier` under explicit identity-testing and error-budget
inequalities. -/
theorem isMADistTester_genericMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (P : Set (PMF α)) {ε : ℝ} {M k r : ℕ} [NeZero M] (hε : 0 < ε)
    (hk : 2880 * Real.sqrt (Fintype.card α) ≤ ((k : ℝ) - 1) * ε ^ 2)
    (hM_err : (2 * r * k : ℝ) * ((Fintype.card α : ℝ) / (2 * M)) + (8 / 9 : ℝ) ^ r ≤ 1 / 3) :
    IsMADistTester (genericMAVerifier P ε M k r) P ε (2 / 3) (1 / 3) := by
  have hid (g : GridDist α M) :
      Cslib.DistributionTesting.IsTester
        (Cslib.DistributionTesting.identityTester g.toPMF k (ε / 2)) {g.toPMF} (ε / 2) :=
    Cslib.DistributionTesting.isTester_identityTester g.toPMF (half_pos hε) (by nlinarith)
  have hM_eps : (Fintype.card α : ℝ) / (2 * M) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hn
    · simp only [h0, Nat.cast_zero, zero_div]
      linarith
    · have hr : (1 : ℝ) ≤ r := by
        have hr0 : r ≠ 0 := by
          rintro rfl
          norm_num at hM_err
        exact_mod_cast Nat.pos_of_ne_zero hr0
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card α) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have hk1 : (1 : ℝ) ≤ k := by nlinarith [sq_pos_of_pos hε]
      have hrke : 1 / 3 ≤ (r : ℝ) * k * ε := by
        rcases le_or_gt 1 ε with h1 | h1
        · nlinarith
        · have hε2 : ε ^ 2 ≤ ε := by nlinarith
          have hkε : (2880 : ℝ) ≤ (k : ℝ) * ε := by nlinarith
          nlinarith
      have hpow : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ r := by positivity
      exact le_of_mul_le_mul_left (show (2 * r * k : ℝ) * ((Fintype.card α : ℝ) / (2 * M)) ≤
        (2 * r * k : ℝ) * (ε / 2) by linarith) (by positivity)
  refine ⟨fun p hp => ?_, fun p hfar g => ?_⟩
  · obtain ⟨g, hg⟩ := exists_gridDist_dist_le p M
    have hnear : NearTo g.toPMF P (ε / 2) :=
      ⟨p, hp, (dist_comm _ _).trans_le (hg.trans hM_eps)⟩
    refine ⟨g, ?_⟩
    rw [MADistVerifier.acceptProb_eq]
    simp only [genericMAVerifier, hnear, ↓reduceIte]
    have hamp := (IsTester.amplify (hid g) r).1 g.toPMF (Set.mem_singleton_self _)
    have hdp := (Cslib.DistributionTesting.abs_acceptProb_sub_le
      (majorityRule (Cslib.DistributionTesting.identityTester g.toPMF k (ε / 2)) r)
      p g.toPMF).trans (dist_iid_le p g.toPMF (2 * r * k))
    push_cast at hdp
    have hmul : (2 * r * k : ℝ) * dist p g.toPMF ≤
        (2 * r * k : ℝ) * ((Fintype.card α : ℝ) / (2 * M)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    linarith [(abs_le.mp hdp).1]
  · rw [MADistVerifier.acceptProb_eq]
    dsimp only [genericMAVerifier]
    split_ifs with hnear
    · obtain ⟨q, hq, hdist_gq⟩ := hnear
      have hfar_g : FarFrom p {g.toPMF} (ε / 2) := fun q' hq' => by
        rw [Set.mem_singleton_iff.mp hq']
        linarith [hfar q hq, dist_triangle p g.toPMF q]
      have hamp := (IsTester.amplify (hid g) r).2 p hfar_g
      have hnn : 0 ≤ (2 * r * k : ℝ) * ((Fintype.card α : ℝ) / (2 * M)) := by positivity
      linarith
    · rw [Cslib.DistributionTesting.acceptProb_eq, PMF.bind_const, PMF.pure_apply_of_ne _ _
        (by decide), ENNReal.toReal_zero]
      norm_num

/-- Nonempty-domain, `ε ≤ 1` specialization of the Chiesa-Gur Section 5.1 generic MA bound on
`Fin n`. -/
private theorem exists_maDistTester_fin_of_le_one {n : ℕ} (hn : 0 < n) (P : Set (PMF (Fin n)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (Proof : Type) (M : MADistVerifier (Fin n) Proof) (c : ℕ),
      HasCommBound [.prover Proof] c ∧
      IsMADistTester M P ε (2 / 3) (1 / 3) ∧
      (M.samples : ℝ) ≤ 69168 * Real.sqrt n / ε ^ 2 ∧
      c ≤ 2 * n * Nat.clog 2 ⌈645 * (n : ℝ) / ε⌉₊ := by
  let k : ℕ := ⌈2880 * Real.sqrt n / ε ^ 2⌉₊ + 1
  let M : ℕ := 144 * k * n
  have hk_pos : 0 < k := Nat.succ_pos _
  have : NeZero M := ⟨(Nat.mul_pos (Nat.mul_pos (by decide) hk_pos) hn).ne'⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt hn1
  have hsqrt_le : Real.sqrt n ≤ n :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_mul_self (by positivity))
  have hk_ge : 2880 * Real.sqrt n ≤ ((k : ℝ) - 1) * ε ^ 2 := by
    have hle := (div_le_iff₀ (sq_pos_of_pos hε)).mp (Nat.le_ceil (2880 * Real.sqrt n / ε ^ 2))
    have hk_eq : (k : ℝ) - 1 = ⌈2880 * Real.sqrt n / ε ^ 2⌉₊ := by simp [k]
    rwa [hk_eq]
  have hk_le : (k : ℝ) * ε ^ 2 ≤ 2882 * Real.sqrt n := by
    have hlt := (mul_lt_mul_iff_left₀ (sq_pos_of_pos hε)).mpr
      (Nat.ceil_lt_add_one (a := 2880 * Real.sqrt n / ε ^ 2) (by positivity))
    rw [add_mul, one_mul, div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at hlt
    have hk_eq : (k : ℝ) = (⌈2880 * Real.sqrt n / ε ^ 2⌉₊ : ℝ) + 1 := by simp [k]
    nlinarith
  have hMcast : (M : ℝ) = 144 * (k : ℝ) * (n : ℝ) := by simp [M]
  have hM_err : (2 * (12 : ℕ) * k : ℝ) * ((Fintype.card (Fin n) : ℝ) / (2 * M)) +
      (8 / 9 : ℝ) ^ 12 ≤ 1 / 3 := by
    rw [Fintype.card_fin, hMcast,
      show (2 * (12 : ℕ) * (k : ℝ)) * ((n : ℝ) / (2 * (144 * (k : ℝ) * (n : ℝ)))) = 1 / 12 by
        field_simp [Nat.cast_ne_zero.mpr hk_pos.ne', Nat.cast_ne_zero.mpr hn.ne']
        norm_num]
    norm_num
  have hclog : Nat.clog 2 (M + 1) ≤ 2 * Nat.clog 2 ⌈645 * (n : ℝ) / ε⌉₊ := by
    have hM_sq : M + 1 ≤ ⌈645 * (n : ℝ) / ε⌉₊ ^ 2 := by
      have hR : ((M + 1 : ℕ) : ℝ) ≤ (645 * (n : ℝ) / ε) ^ 2 := by
        rw [div_pow, le_div_iff₀ (sq_pos_of_pos hε), Nat.cast_add, Nat.cast_one, hMcast]
        nlinarith [mul_le_mul_of_nonneg_right hk_le (Nat.cast_nonneg n)]
      exact_mod_cast hR.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2)
    refine (Nat.clog_mono_right 2 hM_sq).trans (Nat.clog_le_of_le_pow ?_)
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) 2
  refine ⟨GridDist (Fin n) M, genericMAVerifier P ε M k 12,
    n * Nat.clog 2 (M + 1),
    by simpa only [Fintype.card_fin] using hasCommBound_gridDist (α := Fin n) M,
    isMADistTester_genericMAVerifier P hε (by simpa only [Fintype.card_fin] using hk_ge) hM_err,
    by
      dsimp only [genericMAVerifier]
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      cast_linarith,
    by linarith [Nat.mul_le_mul_left n hclog]⟩

/-- **Chiesa-Gur generic MA worst-case upper bound** [ChiesaGur2018, Section 5.1, p. 53:7]:
every property `P` of distributions on a finite domain `α` of size `n` admits, for every `ε > 0`,
an MA distribution tester with `O(√n / ε²)` samples and `O(n log(n / ε))` proof bits.

This formalizes the Section 5.1 worst-case special case (recovering the `O(√n)` worst-case sample
bound of [ChiesaGur2018, Theorem 1(1), p. 53:3] at constant `ε`) rather than the sharper
instance-optimal `O(max_{D ∈ P} ‖D‖_{2/3})` quasi-norm bound stated in Theorem 1(1), and gives
explicit quantitative `ε`-dependent constants. -/
theorem exists_maDistTester_any_property [Fintype α] (P : Set (PMF α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Proof : Type) (M : MADistVerifier α Proof) (c : ℕ),
      HasCommBound [.prover Proof] c ∧
      IsMADistTester M P ε (2 / 3) (1 / 3) ∧
      (M.samples : ℝ) ≤ 69168 * Real.sqrt (Fintype.card α) / ε ^ 2 ∧
      c ≤ 2 * Fintype.card α * Nat.clog 2 ⌈645 * (Fintype.card α : ℝ) / ε⌉₊ := by
  have hunit : HasCommBound [.prover Unit] 0 := by
    simpa only [add_zero] using hasCommBound_nil.cons (t := .prover Unit) inferInstance (by simp)
  have hzero_samp : ((0 : ℕ) : ℝ) ≤ 69168 * Real.sqrt (Fintype.card α) / ε ^ 2 := by
    simp only [Nat.cast_zero]
    positivity
  by_cases hcard : Fintype.card α = 0
  · have hno (p : PMF α) : False :=
      let ⟨a, _⟩ := p.support_nonempty
      (Fintype.card_pos_iff.mpr ⟨a⟩).ne' hcard
    exact ⟨Unit, ⟨0, fun _ _ => PMF.pure false⟩, 0, hunit,
      ⟨fun p _ => (hno p).elim, fun p _ _ => (hno p).elim⟩, hzero_samp, Nat.zero_le _⟩
  by_cases hε1 : ε ≤ 1
  · let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    obtain ⟨Proof, M, c, hcomm, hM, hsamp, hc⟩ :=
      exists_maDistTester_fin_of_le_one (Nat.pos_of_ne_zero hcard) ((PMF.map e) '' P) hε hε1
    let M' : MADistVerifier α Proof := ⟨M.samples, fun π x => M.verify π fun i => e (x i)⟩
    have hacc (p : PMF α) (π : Proof) : M'.acceptProb p π = M.acceptProb (p.map e) π := by
      rw [MADistVerifier.acceptProb_eq, MADistVerifier.acceptProb_eq]
      simpa only [e.symm_symm] using
        Cslib.DistributionTesting.acceptProb_comp_equiv e.symm (M.verify π) p
    refine ⟨Proof, M', c, hcomm, ⟨fun p hp => ?_, fun p hfar π => ?_⟩, hsamp, hc⟩
    · obtain ⟨π, hπ⟩ := hM.complete (p.map e) ⟨p, hp, rfl⟩
      exact ⟨π, by rwa [hacc]⟩
    · exact (hacc p π).trans_le (hM.sound (p.map e) ((farFrom_map_equiv_iff e p P ε).mpr hfar) π)
  · by_cases hP : P.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hP
      exact ⟨Unit, ⟨0, fun _ _ => PMF.pure true⟩, 0, hunit,
        ⟨fun _ _ => ⟨(), by
            rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq,
              PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]
            norm_num⟩,
          fun p hfar _ => by linarith [(hfar q₀ hq₀).trans (dist_le_one p q₀)]⟩,
        hzero_samp, Nat.zero_le _⟩
    · exact ⟨Unit, ⟨0, fun _ _ => PMF.pure false⟩, 0, hunit,
        ⟨fun p hp => (hP ⟨p, hp⟩).elim, fun _ _ _ => by
          rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq,
            PMF.bind_const, PMF.pure_apply_of_ne _ _ (by decide), ENNReal.toReal_zero]
          norm_num⟩,
        hzero_samp, Nat.zero_le _⟩

/-! ### Non-vacuity and concrete-parameter witnesses -/

/-- Concrete grid distribution witness on `Bool` at denominator `4`: `count = (1, 3)` has
pointwise probabilities `(1 / 4, 3 / 4)` and communication bound at most `6` bits. -/
private example :
    ∃ g : GridDist Bool 4,
      (g.toPMF true).toReal = 1 / 4 ∧
      (g.toPMF false).toReal = 3 / 4 ∧
      HasCommBound [.prover (GridDist Bool 4)] 6 := by
  let g : GridDist Bool 4 :=
    { count := fun b => if b then 1 else 3
      sum_count := by
        rw [Fintype.sum_bool]
        decide }
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [g.toPMF_apply_toReal true]
    norm_num [g]
  · rw [g.toPMF_apply_toReal false]
    norm_num [g]
  · have h := hasCommBound_gridDist (α := Bool) 4
    exact h.mono (by decide)

/-- Non-vacuity witness for `exists_maDistTester_any_property` on `Bool` at `ε = 1 / 2`. -/
private example :
    ∃ (Proof : Type) (M : MADistVerifier Bool Proof) (c : ℕ),
      HasCommBound [.prover Proof] c ∧
      IsMADistTester M {PMF.pure false} (1 / 2) (2 / 3) (1 / 3) := by
  obtain ⟨Proof, M, c, hcomm, hM, -, -⟩ :=
    exists_maDistTester_any_property (α := Bool) {PMF.pure false} (ε := 1 / 2) (by norm_num)
  exact ⟨Proof, M, c, hcomm, hM⟩

end Cslib.DistributionTesting.Interactive
