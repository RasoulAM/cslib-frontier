/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessCollision
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.LabelInvariant
public import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityCollision
public import CslibFrontier.Probability.Product.Estimator
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID.Block
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event -- shake: keep
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distribution proofs of proximity: support size, flat uniformity, and unseen-batch verification

This module formalizes four reusable verification constructions for label-invariant and general
distribution properties on top of `Cslib.DistributionTesting.Interactive`:

1. **Support-size MA verification (`supportSizeLe`, `supportSizeMAVerifier`)**: verifying
   `p.support.Finite ∧ p.support.ncard ≤ S` with `O(S log n)` proof bits (`hasCommBound_finFun`),
   `O(1 / ε)` samples, perfect completeness `1`, and soundness `≤ 1 / 3`
   (`isMADistTester_supportSizeMAVerifier`, `exists_supportSizeMAVerifier`).
2. **Flat-uniformity MA verification (`flatUniformProperty`, `flatUniformMAVerifier`)**: verifying
   that `p` is uniform on an unknown `S`-element subset using `O(S log n)` proof bits and
   `O(√S / ε²)` samples by combining support membership checking with
   `Cslib.DistributionTesting.collisionTester` (`isMADistTester_flatUniformMAVerifier`,
   `exists_flatUniformMAVerifier`), beating `O(√n / ε²)` whenever `S ≪ n`.
3. **Unseen-batch verification engine (`unseenBatchVerifier`, `unseenBatch_hoeffding_bound`) and
   heavy-core tolerant IP (`heavyCoreVerifier`, `isTolerantDistIP_heavyCoreVerifier`)**: in a
   2-message protocol where the verifier sends a visible sample batch `S₁` of `m₁` samples to an
   arbitrary adaptive randomized prover who replies with a message specifying a subset `A`, the
   empirical hit rate on an independent unseen batch `S₂` of `m₂` samples concentrates within `± δ`
   of the true mass `p(A)` with failure probability at most `2 exp (-2 m₂ δ²)`. Applying this engine
   yields an unconditionally sound tolerant distribution IP for `supportSizeLe α S` distinguishing
   residual mass `≤ ε₁` from `≥ ε₂` using `O(1 / (ε₂ - ε₁)²)` unseen samples and `O((m₁ + S) log n)`
   communication bits (`exists_heavyCoreVerifier_two_thirds`).
4. **Tolerant closeness-to-property wrapper (`tolerantClosenessMAVerifier`)**: combining a
   prover-supplied witness distribution from a net covering `P` with
   `Cslib.DistributionTesting.closenessTester` yields both an `ℓ₂`-tolerant MA verifier
   (`tolerantClosenessMAVerifier_complete`, `tolerantClosenessMAVerifier_sound`) and a total
   variation `IsTolerantDistIP` wrapper (`isTolerantDistIP_tolerantClosenessMAVerifier`).

All protocols in this module are independent, self-contained formalizations inspired by the
label-invariant and unseen-batch paradigm of [HermanRothblum2022] and the definitions in
[HermanRothblum2024, Section 3.1, Definitions 3.5-3.6] and [ChiesaGur2018, Section 2].

## Main definitions

* `Cslib.DistributionTesting.Interactive.supportSizeLe`, `supportSizeMAVerifier`: support-size
  property and deterministic MA verifier.
* `Cslib.DistributionTesting.Interactive.flatUniformProperty`, `flatUniformMAVerifier`:
  unknown-support flat-uniformity property and collision-based MA verifier.
* `Cslib.DistributionTesting.Interactive.unseenBatchSpec`,
  `unseenBatchProverMsg`, `unseenBatchVerifier`: reusable 2-message unseen-batch verifier builder.
* `Cslib.DistributionTesting.Interactive.heavyCoreVerifier`: 2-message tolerant heavy-core /
  residual-mass verifier.
* `Cslib.DistributionTesting.Interactive.tolerantClosenessMAVerifier`: tolerant MA closeness-to-
  property verifier reusing `Cslib.DistributionTesting.closenessTester`.

## Main results

* `Cslib.DistributionTesting.Interactive.hasCommBound_finFun`: `S * Nat.clog 2 |α|` communication
  bound for `S`-tuple domain proofs.
* `Cslib.DistributionTesting.Interactive.isMADistTester_supportSizeMAVerifier`,
  `exists_supportSizeMAVerifier`: `O(S log n)`-proof, `O(1 / ε)`-sample support-size MA tester.
* `Cslib.DistributionTesting.Interactive.le_acceptProb_flatUniformMAVerifier`,
  `acceptProb_flatUniformMAVerifier_le`, `isMADistTester_flatUniformMAVerifier`,
  `exists_flatUniformMAVerifier`: `O(S log n)`-proof, `O(√S / ε²)`-sample flat-uniformity MA
  tester.
* `Cslib.DistributionTesting.Interactive.unseenBatch_hoeffding_bound`: Hoeffding concentration of
  unseen-batch empirical hit rates against arbitrary adaptive provers.
* `Cslib.DistributionTesting.Interactive.le_acceptProb_heavyCoreVerifier`,
  `acceptProb_heavyCoreVerifier_le`, `isTolerantDistIP_heavyCoreVerifier`,
  `exists_heavyCoreVerifier_two_thirds`: 2-message unconditionally sound tolerant IP for heavy-core
  residual mass.
* `Cslib.DistributionTesting.Interactive.tolerantClosenessMAVerifier_complete`,
  `tolerantClosenessMAVerifier_sound`, `isTolerantDistIP_tolerantClosenessMAVerifier`: tolerant
  `ℓ₂` and total-variation closeness-to-property verification via `closenessTester`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].
* [T. Herman, G. N. Rothblum, *Verifying the Unseen: Interactive Proofs for Label-Invariant
  Distribution Properties*, STOC 2022, pp. 1208-1219][HermanRothblum2022].
* [T. Herman, G. N. Rothblum, *How to Verify Any (Reasonable) Distribution Property:
  Computationally Sound Argument Systems for Distributions*, arXiv:2409.06594][HermanRothblum2024].

Reuses `CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessCollision`,
`CslibFrontier.Computability.PropertyTesting.Distribution.UniformityCollision`,
`CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.IID.Block`,
`CslibFrontier.Probability.IID.Event`, `CslibFrontier.Probability.PMF.Bind`,
`CslibFrontier.Probability.PMF.Event`, `CslibFrontier.Probability.PMF.EventBind`,
`CslibFrontier.Probability.PMF.EventCalculus`, and `CslibFrontier.Probability.Product.Estimator`
(authors: Christian Reitwiessner, Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Renfei Zhou,
Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF
open scoped BigOperators

universe u

/-! ### Support-size MA verification -/

/-- Distributions on `α` with finite support of cardinality at most `S`. -/
@[expose] def supportSizeLe (α : Type u) (S : ℕ) : Set (PMF α) :=
  {p | p.support.Finite ∧ p.support.ncard ≤ S}

/-- Bounded support size is a label-invariant distribution property. -/
theorem isLabelInvariant_supportSizeLe (α : Type u) (S : ℕ) :
    IsLabelInvariant (supportSizeLe α S) :=
  fun p ⟨hfin, hcard⟩ σ =>
    ⟨PMF.support_map σ p ▸ hfin.image σ, isLabelInvariant_supportCard (· ≤ S) p hcard σ⟩

/-- Cardinality bound for `m`-tuples of elements in `α` in terms of `Nat.clog 2 |α|`. -/
private theorem card_finFun_le_pow_clog (α : Type) [Fintype α] (m : ℕ) :
    Nat.card (Fin m → α) ≤ 2 ^ (m * Nat.clog 2 (Fintype.card α)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | _
  · simp [h0]
  · exact Nat.le_pow_clog Nat.one_lt_two (Fintype.card α)

/-- Sending an `S`-tuple of domain elements in `α` uses at most `S * Nat.clog 2 |α|` bits. -/
theorem hasCommBound_finFun (α : Type) [Fintype α] (S : ℕ) :
    HasCommBound [.prover (Fin S → α)] (S * Nat.clog 2 (Fintype.card α)) :=
  (hasCommBound_nil.cons (t := .prover (Fin S → α)) (c₁ := S * Nat.clog 2 (Fintype.card α))
    inferInstance (card_finFun_le_pow_clog α S)).mono (by omega)

/-- Every nonempty finset `s` of size at most `S` is the exact image of some `π : Fin S → α`. -/
private theorem exists_image_eq_of_nonempty_card_le {α : Type*} [DecidableEq α]
    {s : Finset α} (hs : s.Nonempty) {S : ℕ} (hle : s.card ≤ S) :
    ∃ π : Fin S → α, Finset.univ.image π = s := by
  obtain ⟨a₀, ha₀⟩ := hs
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨fun i : Fin S => if h : i.val < s.card then (e ⟨i.val, h⟩).val else a₀, ?_⟩
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < s.card
    · simpa only [dite_eq_left h] using (e ⟨i.val, h⟩).property
    · simpa only [dite_eq_right h] using ha₀
  · intro ha
    let j : Fin s.card := e.symm ⟨a, ha⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_⟩
    simp [j]

/-- Deterministic MA verifier for `supportSizeLe α S`: receives `S` claimed support elements
`π : Fin S → α` and accepts iff all `k` samples fall inside `Finset.univ.image π`. -/
@[expose] noncomputable def supportSizeMAVerifier (α : Type) [DecidableEq α] (S k : ℕ) :
    MADistVerifier α (Fin S → α) :=
  MADistVerifier.ofDet fun π x => decide (∀ i : Fin k, x i ∈ Finset.univ.image π)

/-- Exact acceptance probability of `supportSizeMAVerifier`: the `k`-th power of the mass of the
claimed support `Finset.univ.image π`. -/
@[simp, scoped grind =] theorem supportSizeMAVerifier_acceptProb {α : Type}
    [DecidableEq α] (S k : ℕ) (p : PMF α) (π : Fin S → α) :
    (supportSizeMAVerifier α S k).acceptProb p π =
      ((p.toOuterMeasure ((Finset.univ.image π : Finset α) : Set α)).toReal) ^ k := by
  rw [MADistVerifier.acceptProb_eq, supportSizeMAVerifier, MADistVerifier.ofDet,
    Cslib.DistributionTesting.acceptProb_eq]
  change (((iid p k).map fun x => decide (∀ i : Fin k, x i ∈ Finset.univ.image π)) true).toReal = _
  rw [map_decide_apply_true]
  have hset : {x : Fin k → α | ∀ i : Fin k, x i ∈ Finset.univ.image π} =
      {x : Fin k → α | ∀ i : Fin k, x i ∈ ((Finset.univ.image π : Finset α) : Set α)} := rfl
  rw [hset, toOuterMeasure_iid_forall, ENNReal.toReal_pow]

/-- If `p` is `ε`-far from `supportSizeLe α S`, then any finset `A` of size at most `S` that
intersects `p.support` has total probability mass at most `1 - ε`. -/
private theorem toOuterMeasure_le_one_sub_of_farFrom_supportSizeLe {α : Type u} [Fintype α]
    {p : PMF α} {S : ℕ} {ε : ℝ} (hfar : FarFrom p (supportSizeLe α S) ε)
    {A : Finset α} (hA : A.card ≤ S) (hevent : ∃ a ∈ (A : Set α), a ∈ p.support) :
    (p.toOuterMeasure (A : Set α)).toReal ≤ 1 - ε := by
  have hsub : (p.filter (A : Set α) hevent).support ⊆ (A : Set α) :=
    fun a ha => ((PMF.mem_support_filter_iff hevent).mp ha).1
  have hq : p.filter (A : Set α) hevent ∈ supportSizeLe α S :=
    ⟨A.finite_toSet.subset hsub,
      ((Set.ncard_le_ncard hsub A.finite_toSet).trans_eq (Set.ncard_coe_finset A)).trans hA⟩
  have hdist : ε ≤ (p.toOuterMeasure (A : Set α)ᶜ).toReal := by
    simpa only [dist_filter p (A : Set α) hevent] using hfar _ hq
  linarith [toOuterMeasure_toReal_add_compl p (A : Set α)]

/-- **Support-size MA verifier correctness**: `supportSizeMAVerifier α S k` verifies
`supportSizeLe α S` with perfect completeness `1` and soundness `≤ 1 / 3` whenever `2 ≤ ε * k`. -/
theorem isMADistTester_supportSizeMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S : ℕ) {k : ℕ} {ε : ℝ} (hεk : 2 ≤ ε * k) :
    IsMADistTester (supportSizeMAVerifier α S k) (supportSizeLe α S) ε 1 (1 / 3) where
  complete p hp := by
    classical
    rcases hp with ⟨hfin, hcard⟩
    have hs : hfin.toFinset.card ≤ S :=
      (Set.ncard_eq_toFinset_card p.support hfin).symm.trans_le hcard
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    obtain ⟨π, hπ⟩ := exists_image_eq_of_nonempty_card_le ⟨a₀, hfin.mem_toFinset.mpr ha₀⟩ hs
    refine ⟨π, ?_⟩
    rw [supportSizeMAVerifier_acceptProb, hπ]
    have h1 : p.toOuterMeasure (hfin.toFinset : Set α) = 1 :=
      (p.toOuterMeasure_apply_eq_one_iff _).mpr fun a ha =>
        Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ha)
    simp only [h1, ENNReal.toReal_one, one_pow, le_refl]
  sound p hfar π := by
    rw [supportSizeMAVerifier_acceptProb]
    set A : Finset α := Finset.univ.image π
    have hA : A.card ≤ S := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_le (s := Finset.univ) (f := π)
    by_cases hevent : ∃ a ∈ (A : Set α), a ∈ p.support
    · exact Real.pow_le_one_third ENNReal.toReal_nonneg
        (toOuterMeasure_le_one_sub_of_farFrom_supportSizeLe hfar hA hevent) hεk
    · have h0 : (p.toOuterMeasure (A : Set α)).toReal = 0 :=
        le_antisymm (not_lt.mp (mt (toOuterMeasure_toReal_pos_iff p (A : Set α)).mp hevent))
          ENNReal.toReal_nonneg
      have hk : 0 < k := Nat.pos_of_ne_zero fun h => by norm_num [h] at hεk
      rw [h0, zero_pow hk.ne']
      norm_num

/-- **Support-size MA complexity bound**: for every `ε > 0`, `supportSizeLe α S` has a
deterministic MA distribution tester with `k = ⌈2 / ε⌉₊ < 2 / ε + 1` samples, at most
`S * Nat.clog 2 |α|` proof bits, completeness `1`, and soundness `1 / 3`. -/
theorem exists_supportSizeMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let k := ⌈2 / ε⌉₊
    (k : ℝ) < 2 / ε + 1 ∧
      HasCommBound [.prover (Fin S → α)] (S * Nat.clog 2 (Fintype.card α)) ∧
      IsMADistTester (supportSizeMAVerifier α S k) (supportSizeLe α S) ε 1 (1 / 3) := by
  intro k
  have hεk : 2 ≤ ε * k := by
    have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / ε)) hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  exact ⟨Nat.ceil_lt_add_one (div_nonneg zero_le_two hε.le), hasCommBound_finFun α S,
    isMADistTester_supportSizeMAVerifier S hεk⟩

/-! ### Flat-uniformity MA verification -/

/-- Distributions on `α` that are uniform over some unknown `S`-element subset of `α`. -/
@[expose] def flatUniformProperty (α : Type u) (S : ℕ) : Set (PMF α) :=
  {p | ∃ (s : Finset α) (hs : s.Nonempty), s.card = S ∧ p = uniformOfFinset s hs}

/-- Uniformity on an unknown `S`-element subset is a label-invariant property. -/
theorem isLabelInvariant_flatUniformProperty (α : Type u) (S : ℕ) :
    IsLabelInvariant (flatUniformProperty α S) := by
  classical
  rintro p ⟨s, hs, hcard, rfl⟩ σ
  refine ⟨s.image σ, hs.image σ, by rw [Finset.card_image_of_injective s σ.injective, hcard], ?_⟩
  ext b
  conv_lhs => rw [← σ.apply_symm_apply b, map_apply_of_injective _ σ.injective]
  rw [uniformOfFinset_apply, uniformOfFinset_apply, Finset.card_image_of_injective s σ.injective]
  have hmem : b ∈ s.image σ ↔ σ.symm b ∈ s := by
    constructor
    · rintro hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      simpa using ha
    · intro hb
      exact Finset.mem_image.mpr ⟨σ.symm b, hb, σ.apply_symm_apply b⟩
  simp [hmem]

/-- MA verifier for `flatUniformProperty α S`: receives `S` claimed support elements
`π : Fin S → α`, checks `0 < S`, injectivity of `π`, and that all `k` samples land in
`Finset.univ.image π`, and runs `Cslib.DistributionTesting.collisionTester` on the pulled-back
samples in `Fin S` at proximity `ε / 2`. -/
@[expose] noncomputable def flatUniformMAVerifier (α : Type) [DecidableEq α]
    (S k : ℕ) (ε : ℝ) : MADistVerifier α (Fin S → α) where
  samples := k
  verify π x :=
    letI := Classical.dec (Function.Injective π)
    if h : 0 < S ∧ Function.Injective π ∧ ∀ i : Fin k, x i ∈ Finset.univ.image π then
      Cslib.DistributionTesting.collisionTester (α := Fin S) k (ε / 2)
        (fun i => Classical.choose (Finset.mem_image.mp (h.2.2 i)))
    else
      PMF.pure false

/-- Pull a distribution conditioned on `Finset.univ.image π` back to `Fin S` along an injection `π`.
-/
private noncomputable def pullBackAlongInj {α : Type} [DecidableEq α] {S : ℕ} (hS : 0 < S)
    (π : Fin S → α) (q : PMF α) : PMF (Fin S) :=
  q.map fun a =>
    if ha : a ∈ Finset.univ.image π then Classical.choose (Finset.mem_image.mp ha)
    else ⟨0, hS⟩

/-- Pushing `pullBackAlongInj hS π q` forward along `π` recovers `q` whenever `q.support` lies in
`Finset.univ.image π`. -/
private theorem pullBackAlongInj_map {α : Type} [DecidableEq α] {S : ℕ} (hS : 0 < S)
    {π : Fin S → α} {q : PMF α} (hsupp : ∀ a ∈ q.support, a ∈ Finset.univ.image π) :
    (pullBackAlongInj hS π q).map π = q := by
  rw [pullBackAlongInj, PMF.map_comp]
  have hcongr : ∀ a ∈ q.support,
      (π ∘ fun a => if ha : a ∈ Finset.univ.image π then
        Classical.choose (Finset.mem_image.mp ha) else ⟨0, hS⟩) a = id a := by
    intro a ha
    have hmem := hsupp a ha
    simp only [Function.comp_apply, dite_eq_left hmem, id_eq]
    exact (Classical.choose_spec (Finset.mem_image.mp hmem)).2
  rw [map_congr_on_support q _ id hcongr, PMF.map_id]

/-- Pushing `uniformOfFintype (Fin S)` forward along an injection `π : Fin S → α` yields
`uniformOfFinset (Finset.univ.image π) _`. -/
private theorem uniformOfFintype_map_inj {α : Type} [DecidableEq α] {S : ℕ} (hS : 0 < S)
    {π : Fin S → α} (hπ : Function.Injective π)
    (hAne : (Finset.univ.image π).Nonempty) :
    letI : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
    (uniformOfFintype (Fin S)).map π = uniformOfFinset (Finset.univ.image π) hAne := by
  have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  ext a
  rw [uniformOfFinset_apply, Finset.card_image_of_injective _ hπ, Finset.card_univ,
    Fintype.card_fin]
  by_cases ha : a ∈ Finset.univ.image π
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    rw [map_apply_of_injective _ hπ, uniformOfFintype_apply, Fintype.card_fin, ite_eq_left ha]
  · rw [ite_eq_right ha, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun i => ite_eq_right fun h => ha ?_
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩

/-- Exact factorization of `flatUniformMAVerifier.acceptProb` on a valid injective proof `π` whose
image intersects `p.support`: `m ^ k` times the collision-tester acceptance probability on the
conditioned pullback distribution `q' : PMF (Fin S)`. -/
private theorem flatUniformMAVerifier_acceptProb_eq {α : Type} [DecidableEq α]
    {S k : ℕ} (hS : 0 < S) (ε : ℝ) (p : PMF α) {π : Fin S → α} (hπ : Function.Injective π)
    (hevent : ∃ a ∈ ((Finset.univ.image π : Finset α) : Set α), a ∈ p.support) :
    let A : Finset α := Finset.univ.image π
    let q : PMF α := p.filter (A : Set α) hevent
    (flatUniformMAVerifier α S k ε).acceptProb p π =
      ((p.toOuterMeasure (A : Set α)).toReal) ^ k *
        Cslib.DistributionTesting.acceptProb
          (Cslib.DistributionTesting.collisionTester (α := Fin S) k (ε / 2))
          (pullBackAlongInj hS π q) := by
  intro A q
  set m : ℝ := (p.toOuterMeasure (A : Set α)).toReal
  have hmpos : 0 < m := (toOuterMeasure_toReal_pos_iff p (A : Set α)).mpr hevent
  have hmap : (pullBackAlongInj hS π q).map π = q := pullBackAlongInj_map hS fun a ha =>
    Finset.mem_coe.mp ((PMF.mem_support_filter_iff hevent).mp ha).1
  rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq,
    Cslib.DistributionTesting.acceptProb_eq]
  dsimp only [flatUniformMAVerifier]
  rw [bind_apply_toReal_tsum, bind_apply_toReal, Finset.mul_sum]
  have hf_inj : Function.Injective (fun x' : Fin k → Fin S => fun i => π (x' i)) :=
    fun _ _ h => funext fun i => hπ (congrFun h i)
  rw [tsum_eq_sum (s := Finset.univ.image (fun x' : Fin k → Fin S => fun i => π (x' i)))
    fun x hx => ?_, Finset.sum_image fun _ _ _ _ h => hf_inj h]
  · refine Finset.sum_congr rfl fun x' _ => ?_
    have hall : ∀ i : Fin k, π (x' i) ∈ A := fun i =>
      Finset.mem_image.mpr ⟨x' i, Finset.mem_univ _, rfl⟩
    have hprob : (iid p k (fun i => π (x' i))).toReal =
        m ^ k * (iid (pullBackAlongInj hS π q) k x').toReal := by
      simp only [iid_apply, ENNReal.toReal_prod]
      have hcoord (i : Fin k) : (p (π (x' i))).toReal =
          m * (pullBackAlongInj hS π q (x' i)).toReal := by
        have hpull : pullBackAlongInj hS π q (x' i) = q (π (x' i)) := by
          conv_rhs => rw [← hmap]
          rw [map_apply_of_injective _ hπ]
        rw [hpull, filter_apply_toReal, ite_eq_left (Finset.mem_coe.mpr (hall i)),
          mul_div_cancel₀ _ hmpos.ne']
      simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    split_ifs with hc
    · have hlift : (fun i : Fin k => Classical.choose (Finset.mem_image.mp (hc.2.2 i))) = x' :=
        funext fun i => hπ (Classical.choose_spec (Finset.mem_image.mp (hc.2.2 i))).2
      rw [hlift, hprob, mul_assoc]
    · exact absurd ⟨hS, hπ, hall⟩ hc
  · have hnot : ¬ ∀ i : Fin k, x i ∈ A := fun hall =>
      hx (Finset.mem_image.mpr ⟨fun i => Classical.choose (Finset.mem_image.mp (hall i)),
        Finset.mem_univ _,
        funext fun i => (Classical.choose_spec (Finset.mem_image.mp (hall i))).2⟩)
    split_ifs with hc
    · exact absurd hc.2.2 hnot
    · simp

/-- Completeness of `flatUniformMAVerifier`: every `p ∈ flatUniformProperty α S` has an honest
support enumeration accepted with probability at least `2 / 3`. -/
theorem le_acceptProb_flatUniformMAVerifier {α : Type} [DecidableEq α]
    {S k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : 160 * Real.sqrt (S : ℝ) ≤ ((k : ℝ) - 1) * ε ^ 2)
    {p : PMF α} (hp : p ∈ flatUniformProperty α S) :
    ∃ π : Fin S → α, 2 / 3 ≤ (flatUniformMAVerifier α S k ε).acceptProb p π := by
  rcases hp with ⟨s, hs, hcard, rfl⟩
  have hS : 0 < S := hcard ▸ hs.card_pos
  have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
  let e : Fin S ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let π : Fin S → α := fun i => (e i).val
  have hπ : Function.Injective π := Subtype.val_injective.comp e.injective
  have hA : Finset.univ.image π = s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, π]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property, fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  have ⟨a₀, ha₀⟩ := hs
  have hevent : ∃ a ∈ ((Finset.univ.image π : Finset α) : Set α),
      a ∈ (uniformOfFinset s hs).support :=
    ⟨a₀, Finset.mem_coe.mpr (hA.symm ▸ ha₀), (mem_support_uniformOfFinset_iff hs a₀).mpr ha₀⟩
  refine ⟨π, ?_⟩
  rw [flatUniformMAVerifier_acceptProb_eq hS ε _ hπ hevent]
  have hm1 : (uniformOfFinset s hs).toOuterMeasure
      ((Finset.univ.image π : Finset α) : Set α) = 1 :=
    ((uniformOfFinset s hs).toOuterMeasure_apply_eq_one_iff _).mpr fun a ha => by
      simpa only [hA, Finset.mem_coe] using (mem_support_uniformOfFinset_iff hs a).mp ha
  have hfilt : (uniformOfFinset s hs).filter _ hevent = uniformOfFinset s hs := by
    ext a
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, hm1, inv_one, mul_one]
    by_cases ha : a ∈ s <;> simp [hA, ha, uniformOfFinset_apply]
  have hpull : pullBackAlongInj hS π ((uniformOfFinset s hs).filter _ hevent) =
      uniformOfFintype (Fin S) := by
    have hmap_u := uniformOfFintype_map_inj hS hπ (hA.symm ▸ hs)
    have hmap_q : (pullBackAlongInj hS π ((uniformOfFinset s hs).filter _ hevent)).map π =
        uniformOfFinset s hs := by
      rw [hfilt]
      exact pullBackAlongInj_map hS fun a ha => by
        simpa only [hA] using (mem_support_uniformOfFinset_iff hs a).mp ha
    have hmap_u' : (uniformOfFintype (Fin S)).map π = uniformOfFinset s hs := by
      ext a
      rw [hmap_u]
      simp [hA, uniformOfFinset_apply]
    ext i
    rw [← map_apply_of_injective _ hπ, hmap_q, ← hmap_u', map_apply_of_injective _ hπ]
  rw [hm1, ENNReal.toReal_one, one_pow, one_mul, hpull]
  have hcol := Cslib.DistributionTesting.isTester_collisionTester (α := Fin S) (k := k)
    (ε := ε / 2) (by positivity) (by
      rw [Fintype.card_fin]
      linarith [show ((k : ℝ) - 1) * (ε / 2) ^ 2 = ((k : ℝ) - 1) * ε ^ 2 / 4 by ring])
  exact hcol.accept _ rfl

/-- Soundness of `flatUniformMAVerifier`: every distribution `ε`-far from `flatUniformProperty α S`
is accepted with probability at most `1 / 3` for every proof string `π`. -/
theorem acceptProb_flatUniformMAVerifier_le {α : Type} [Fintype α] [DecidableEq α]
    {S k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : 160 * Real.sqrt (S : ℝ) ≤ ((k : ℝ) - 1) * ε ^ 2)
    {p : PMF α} (hfar : FarFrom p (flatUniformProperty α S) ε) (π : Fin S → α) :
    (flatUniformMAVerifier α S k ε).acceptProb p π ≤ 1 / 3 := by
  have hzero (hfail : ∀ x ∈ (iid p k).support,
      ¬ (0 < S ∧ Function.Injective π ∧ ∀ i : Fin k, x i ∈ Finset.univ.image π)) :
      (flatUniformMAVerifier α S k ε).acceptProb p π ≤ 1 / 3 := by
    rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
    dsimp only [flatUniformMAVerifier]
    rw [bind_apply_toReal]
    refine (Finset.sum_eq_zero fun x _ => ?_).trans_le (by norm_num)
    by_cases hx : x ∈ (iid p k).support
    · split_ifs with hc
      · exact absurd hc (hfail x hx)
      · simp
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  by_cases hvalid : 0 < S ∧ Function.Injective π
  · obtain ⟨hS, hπ⟩ := hvalid
    have : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp hS
    set A : Finset α := Finset.univ.image π
    have hAcard : A.card = S := by
      rw [Finset.card_image_of_injective _ hπ, Finset.card_univ, Fintype.card_fin]
    have hAne : A.Nonempty := Finset.card_pos.mp (hAcard.symm ▸ hS)
    have hε_le : ε ≤ dist p (uniformOfFinset A hAne) := hfar _ ⟨A, hAne, hAcard, rfl⟩
    have hS1 : (1 : ℝ) ≤ Real.sqrt (S : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hS)
    by_cases hevent : ∃ a ∈ (A : Set α), a ∈ p.support
    · rw [flatUniformMAVerifier_acceptProb_eq hS ε p hπ hevent]
      set m : ℝ := (p.toOuterMeasure (A : Set α)).toReal
      have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
      by_cases hsmall : m ≤ 1 - ε / 2
      · have hε1 : ε ≤ 1 := hε_le.trans (dist_le_one _ _)
        have hkm : 0 ≤ (k : ℝ) - 1 := by nlinarith [sq_nonneg ε]
        have hk_eps : 2 ≤ (ε / 2) * (k : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left (show ε ^ 2 ≤ ε by nlinarith) hkm]
        exact (mul_le_of_le_one_right (pow_nonneg hm0 k)
          ((Cslib.DistributionTesting.acceptProb_eq _ _).symm ▸ toReal_apply_le_one _ true)).trans
            (Real.pow_le_one_third hm0 hsmall hk_eps)
      · set q := p.filter (A : Set α) hevent
        have hdist_pq : dist p q < ε / 2 := by
          rw [dist_filter p (A : Set α) hevent]
          linarith [not_le.mp hsmall, toOuterMeasure_toReal_add_compl p (A : Set α)]
        have hmap_q : (pullBackAlongInj hS π q).map π = q := pullBackAlongInj_map hS fun a ha =>
          Finset.mem_coe.mp ((PMF.mem_support_filter_iff hevent).mp ha).1
        have hdist_pull :
            ε / 2 ≤ dist (pullBackAlongInj hS π q) (uniformOfFintype (Fin S)) := by
          rw [← dist_map_of_injective _ _ hπ, hmap_q, uniformOfFintype_map_inj hS hπ hAne]
          linarith [dist_triangle p q (uniformOfFinset A hAne)]
        have hcol := Cslib.DistributionTesting.isTester_collisionTester (α := Fin S) (k := k)
          (ε := ε / 2) (by positivity) (by
            rw [Fintype.card_fin]
            nlinarith)
        have hrej := hcol.reject (pullBackAlongInj hS π q) fun _ hm =>
          Set.mem_singleton_iff.mp hm ▸ hdist_pull
        exact (mul_le_of_le_one_left
          ((Cslib.DistributionTesting.acceptProb_eq _ _).symm ▸ ENNReal.toReal_nonneg)
          (pow_le_one₀ hm0 (toOuterMeasure_toReal_le_one p (A : Set α)))).trans hrej
    · have hkpos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by nlinarith [sq_nonneg ε])
      exact hzero fun x hx hc => hevent ⟨x ⟨0, hkpos⟩, Finset.mem_coe.mpr (hc.2.2 ⟨0, hkpos⟩),
        (mem_support_iid_iff p x).mp hx ⟨0, hkpos⟩⟩
  · exact hzero fun _ _ hc => hvalid ⟨hc.1, hc.2.1⟩

/-- **Flat-uniformity MA verifier correctness**: `flatUniformMAVerifier α S k ε` verifies
`flatUniformProperty α S` with completeness `2 / 3` and soundness `1 / 3` whenever `0 < ε` and
`160 * √S ≤ (k - 1) * ε²`. -/
theorem isMADistTester_flatUniformMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S : ℕ) {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : 160 * Real.sqrt (S : ℝ) ≤ ((k : ℝ) - 1) * ε ^ 2) :
    IsMADistTester (flatUniformMAVerifier α S k ε) (flatUniformProperty α S) ε (2 / 3) (1 / 3) where
  complete _ hp := le_acceptProb_flatUniformMAVerifier hε hk hp
  sound _ hfar π := acceptProb_flatUniformMAVerifier_le hε hk hfar π

/-- **Flat-uniformity MA complexity bound**: for every `S : ℕ` and `ε > 0`,
`flatUniformProperty α S` admits an MA distribution tester with `k = ⌈160 * √S / ε²⌉₊ + 1` samples
(`O(√S / ε²)`, sublinear in `√|α|` when `S ≪ |α|`) and at most `S * Nat.clog 2 |α|` proof bits. -/
theorem exists_flatUniformMAVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let k := ⌈160 * Real.sqrt (S : ℝ) / ε ^ 2⌉₊ + 1
    (k : ℝ) < 160 * Real.sqrt (S : ℝ) / ε ^ 2 + 2 ∧
      HasCommBound [.prover (Fin S → α)] (S * Nat.clog 2 (Fintype.card α)) ∧
      IsMADistTester (flatUniformMAVerifier α S k ε)
        (flatUniformProperty α S) ε (2 / 3) (1 / 3) := by
  intro k
  have hk : 160 * Real.sqrt (S : ℝ) ≤ ((k : ℝ) - 1) * ε ^ 2 := by
    have hsub : ((k : ℝ) - 1) = (⌈160 * Real.sqrt (S : ℝ) / ε ^ 2⌉₊ : ℝ) := by simp [k]
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_right
      (Nat.le_ceil (160 * Real.sqrt (S : ℝ) / ε ^ 2)) (sq_nonneg ε)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hε).ne'] at hmul
  have hlt : (k : ℝ) < 160 * Real.sqrt (S : ℝ) / ε ^ 2 + 2 := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 160 * Real.sqrt (S : ℝ) / ε ^ 2 by positivity)
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  exact ⟨hlt, hasCommBound_finFun α S, isMADistTester_flatUniformMAVerifier S hε hk⟩

/-! ### Unseen-batch verification engine and 2-message heavy-core protocol -/

/-- Round specification for a 2-message unseen-batch protocol: the verifier sends `m₁` visible
samples to the prover, and the prover replies with a message of type `M`. -/
@[expose] def unseenBatchSpec (α M : Type) (m₁ : ℕ) : RoundSpec :=
  [.verifier (Fin m₁ → α), .prover M]

/-- Extract the prover's response message from an unseen-batch transcript without positional
projection chains. -/
@[expose] def unseenBatchProverMsg {α M : Type} {m₁ : ℕ} :
    Transcript (unseenBatchSpec α M m₁) → M
  | (_, msg, ()) => msg

/-- Reusable 2-message unseen-batch verifier: draws `m₁ + m₂` i.i.d. samples, sends the first `m₁`
samples to the prover, keeps the remaining `m₂` samples unseen, and applies `accept` to the
visible batch, the unseen batch, and the prover's response. -/
@[expose] noncomputable def unseenBatchVerifier (α M : Type) (m₁ m₂ : ℕ)
    (accept : (Fin m₁ → α) → (Fin m₂ → α) → M → Bool) :
    DistVerifier.{0, 0} α (unseenBatchSpec α M m₁) where
  samples := m₁ + m₂
  Coins := Unit
  coins := PMF.pure ()
  strategy x _ := (fun i => x (Fin.castAdd m₂ i), fun _ => ())
  decide x _ τ :=
    accept (fun i => x (Fin.castAdd m₂ i)) (fun j => x (Fin.natAdd m₁ j))
      (unseenBatchProverMsg τ)

/-- Fixed-event two-sided Hoeffding bound on `empiricalFrequency` over `m₂` i.i.d. draws. -/
private theorem iid_empiricalFrequency_far_le {α : Type}
    (p : PMF α) (m₂ : ℕ) (A : Set α) [DecidablePred (· ∈ A)] {δ : ℝ} (hδ : 0 ≤ δ) :
    ((iid p m₂).toOuterMeasure
      {x₂ | δ ≤ |empiricalFrequency A x₂ - (p.toOuterMeasure A).toReal|}).toReal ≤
      2 * Real.exp (-2 * (m₂ : ℝ) * δ ^ 2) := by
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · exact (toOuterMeasure_toReal_le_one _ _).trans (by simp)
  let μ : PMF Bool := p.map fun a => decide (a ∈ A)
  have hμ : (μ true).toReal = (p.toOuterMeasure A).toReal :=
    congrArg ENNReal.toReal ((map_decide_apply_true p (· ∈ A)).trans
      (congrArg p.toOuterMeasure (Set.ext fun _ => Iff.rfl)))
  have h := iid_bool_count_far_le hm₂ μ (by positivity : 0 ≤ (m₂ : ℝ) * δ)
  rw [← iid_eq_pi, iid_map, PMF.toOuterMeasure_map_apply] at h
  have hmR : (0 : ℝ) < m₂ := Nat.cast_pos.mpr hm₂
  have hpre : (fun x₂ : Fin m₂ → α => fun j => decide (x₂ j ∈ A)) ⁻¹'
      {v | (m₂ : ℝ) * δ ≤ |((Finset.univ.filter fun t => v t = true).card : ℝ) -
        (m₂ : ℝ) * (μ true).toReal|} =
      {x₂ | δ ≤ |empiricalFrequency A x₂ - (p.toOuterMeasure A).toReal|} := by
    ext x₂
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, decide_eq_true_eq, hμ, empiricalFrequency_eq,
      Finset.sum_boole]
    rw [show ((Finset.univ.filter fun t => x₂ t ∈ A).card : ℝ) -
        (m₂ : ℝ) * (p.toOuterMeasure A).toReal =
        (m₂ : ℝ) * (((Finset.univ.filter fun t => x₂ t ∈ A).card : ℝ) / (m₂ : ℝ) -
          (p.toOuterMeasure A).toReal) by field_simp [hmR.ne'],
      abs_mul, abs_of_pos hmR, mul_le_mul_iff_right₀ hmR]
  rw [hpre] at h
  exact h.trans_eq (congrArg (2 * Real.exp ·) (by field_simp [hmR.ne']))

/-- **Unseen-batch Hoeffding verification engine**: in any 2-message unseen-batch verifier
`unseenBatchVerifier α M m₁ m₂ accept` interacting with an arbitrary adaptive randomized prover
`P`, the empirical frequency of the unseen `m₂`-sample batch in
`subsetOf (unseenBatchProverMsg τ)` deviates from the true mass
`p(subsetOf (unseenBatchProverMsg τ))` by at least `δ ≥ 0` with probability at most
`2 exp (-2 m₂ δ²)`. -/
theorem unseenBatch_hoeffding_bound {α M : Type}
    (m₁ m₂ : ℕ)
    (accept : (Fin m₁ → α) → (Fin m₂ → α) → M → Bool) (subsetOf : M → Set α)
    [∀ m, DecidablePred (· ∈ subsetOf m)]
    (p : PMF α) (P : ProverStrategy (unseenBatchSpec α M m₁)) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((unseenBatchVerifier α M m₁ m₂ accept).view p P).toOuterMeasure
      {v | δ ≤ |empiricalFrequency (subsetOf (unseenBatchProverMsg v.transcript))
          (fun j => v.samples (Fin.natAdd m₁ j)) -
        (p.toOuterMeasure (subsetOf (unseenBatchProverMsg v.transcript))).toReal|}).toReal ≤
      2 * Real.exp (-2 * (m₂ : ℝ) * δ ^ 2) := by
  let E : Set (DistView α (unseenBatchSpec α M m₁) Unit (m₁ + m₂)) :=
    {v | δ ≤ |empiricalFrequency (subsetOf (unseenBatchProverMsg v.transcript))
        (fun j => v.samples (Fin.natAdd m₁ j)) -
      (p.toOuterMeasure (subsetOf (unseenBatchProverMsg v.transcript))).toReal|}
  let d : PMF (DistView α (unseenBatchSpec α M m₁) Unit (m₁ + m₂)) :=
    (iid p m₁).bind fun x₁ =>
      (runInteraction (unseenBatchSpec α M m₁) P (x₁, fun _ => ())).bind fun τ =>
        (iid p m₂).map fun x₂ => ⟨Fin.append x₁ x₂, (), τ⟩
  have hview : (unseenBatchVerifier α M m₁ m₂ accept).view p P = d := by
    dsimp only [DistVerifier.view, unseenBatchVerifier, d]
    simp only [PMF.pure_bind, Cslib.Probability.PMF.iid_add_eq_bind_append, PMF.bind_bind,
      Function.comp_def, Fin.append_left, PMF.map]
    exact congrArg (iid p m₁).bind (funext fun x₁ =>
      PMF.bind_comm (iid p m₂) (runInteraction (unseenBatchSpec α M m₁) P (x₁, fun _ => ())) _)
  change (((unseenBatchVerifier α M m₁ m₂ accept).view p P :
    PMF (DistView α (unseenBatchSpec α M m₁) Unit (m₁ + m₂))).toOuterMeasure E).toReal ≤ _
  rw [hview]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (toOuterMeasure_bind_le _ _ E fun x₁ => toOuterMeasure_bind_le _ _ E fun τ => ?_)
  rw [PMF.toOuterMeasure_map_apply,
    show (fun x₂ : Fin m₂ → α =>
      (⟨Fin.append x₁ x₂, (), τ⟩ : DistView α (unseenBatchSpec α M m₁) Unit (m₁ + m₂))) ⁻¹' E =
      {x₂ | δ ≤ |empiricalFrequency (subsetOf (unseenBatchProverMsg τ)) x₂ -
        (p.toOuterMeasure (subsetOf (unseenBatchProverMsg τ))).toReal|} by
      ext x₂
      simp [E]]
  exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)).mpr
    (iid_empiricalFrequency_far_le p m₂ (subsetOf (unseenBatchProverMsg τ)) hδ)

/-- 2-message unseen-batch verifier for tolerant heavy-core / residual-mass verification of
`supportSizeLe α S`: sends `m₁` visible samples to the prover, receives `S` claimed heavy-core
elements `π : Fin S → α`, and accepts iff `0 < S` and the unseen `m₂`-sample empirical frequency
in `Finset.univ.image π` is at least `1 - (ε₁ + ε₂) / 2`. -/
@[expose] noncomputable def heavyCoreVerifier (α : Type) [DecidableEq α]
    (S m₁ m₂ : ℕ) (ε₁ ε₂ : ℝ) :
    DistVerifier.{0, 0} α (unseenBatchSpec α (Fin S → α) m₁) :=
  unseenBatchVerifier α (Fin S → α) m₁ m₂ fun _ x₂ π =>
    decide (0 < S ∧ 1 - (ε₁ + ε₂) / 2 ≤
      empiricalFrequency ((Finset.univ.image π : Finset α) : Set α) x₂)

/-- Communication bound for `heavyCoreVerifier`: `(m₁ + S) * Nat.clog 2 |α|` bits. -/
theorem hasCommBound_heavyCoreVerifier (α : Type) [Fintype α] (S m₁ : ℕ) :
    HasCommBound (unseenBatchSpec α (Fin S → α) m₁)
      ((m₁ + S) * Nat.clog 2 (Fintype.card α)) := by
  have h := (hasCommBound_finFun α S).cons (t := .verifier (Fin m₁ → α)) inferInstance
    (card_finFun_le_pow_clog α m₁)
  simpa only [unseenBatchSpec, add_mul] using h

/-- Hoeffding deviation bound specialized to `heavyCoreVerifier` at half-gap `(ε₂ - ε₁) / 2`. -/
private theorem heavyCoreVerifier_hoeffding_bound {α : Type} [DecidableEq α]
    (S m₁ m₂ : ℕ) {ε₁ ε₂ : ℝ} (hgap : ε₁ ≤ ε₂) (p : PMF α)
    (P : ProverStrategy (unseenBatchSpec α (Fin S → α) m₁)) :
    (((heavyCoreVerifier α S m₁ m₂ ε₁ ε₂).view p P).toOuterMeasure
      {v | (ε₂ - ε₁) / 2 ≤
        |empiricalFrequency ((Finset.univ.image (unseenBatchProverMsg v.transcript) :
            Finset α) : Set α) (fun j => v.samples (Fin.natAdd m₁ j)) -
          (p.toOuterMeasure ((Finset.univ.image (unseenBatchProverMsg v.transcript) :
            Finset α) : Set α)).toReal|}).toReal ≤
      2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)) := by
  have h := unseenBatch_hoeffding_bound m₁ m₂
    (fun _ x₂ f => decide (0 < S ∧ 1 - (ε₁ + ε₂) / 2 ≤
      empiricalFrequency ((Finset.univ.image f : Finset α) : Set α) x₂))
    (fun f => ((Finset.univ.image f : Finset α) : Set α)) p P (δ := (ε₂ - ε₁) / 2) (by linarith)
  rwa [show -2 * (m₂ : ℝ) * ((ε₂ - ε₁) / 2) ^ 2 = -((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2) by ring] at h

/-- Tolerant completeness of `heavyCoreVerifier`: every distribution `ε₁`-near to
`supportSizeLe α S` has an honest prover accepted with probability at least
`1 - 2 exp (-m₂ (ε₂ - ε₁)² / 2)`. -/
theorem le_acceptProb_heavyCoreVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S m₁ m₂ : ℕ) {ε₁ ε₂ : ℝ} (hgap : ε₁ ≤ ε₂)
    {p : PMF α} (hnear : NearTo p (supportSizeLe α S) ε₁) :
    ∃ P_hon : ProverStrategy (unseenBatchSpec α (Fin S → α) m₁),
      1 - 2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)) ≤
        (heavyCoreVerifier α S m₁ m₂ ε₁ ε₂).acceptProb p P_hon := by
  rcases hnear with ⟨q, ⟨hfin, hcard⟩, hdist⟩
  have hs : hfin.toFinset.card ≤ S :=
    (Set.ncard_eq_toFinset_card q.support hfin).symm.trans_le hcard
  obtain ⟨a₀, ha₀⟩ := q.support_nonempty
  have hS : 0 < S := lt_of_lt_of_le (Finset.card_pos.mpr ⟨a₀, hfin.mem_toFinset.mpr ha₀⟩) hs
  obtain ⟨π, hπ⟩ := exists_image_eq_of_nonempty_card_le ⟨a₀, hfin.mem_toFinset.mpr ha₀⟩ hs
  let P_hon : ProverStrategy (unseenBatchSpec α (Fin S → α) m₁) :=
    fun _ => PMF.pure (PMF.pure (π, ()))
  refine ⟨P_hon, ?_⟩
  let V := heavyCoreVerifier α S m₁ m₂ ε₁ ε₂
  let subsetOf : (Fin S → α) → Set α := fun f => ((Finset.univ.image f : Finset α) : Set α)
  let Acc : Set (DistView α (unseenBatchSpec α (Fin S → α) m₁) V.Coins V.samples) :=
    {v | 0 < S ∧ 1 - (ε₁ + ε₂) / 2 ≤
      empiricalFrequency (subsetOf (unseenBatchProverMsg v.transcript))
        (fun j => v.samples (Fin.natAdd m₁ j))}
  have hmass : 1 - ε₁ ≤ (p.toOuterMeasure (subsetOf π)).toReal := by
    have hq1 : (q.toOuterMeasure (hfin.toFinset : Set α)).toReal = 1 := by
      rw [(q.toOuterMeasure_apply_eq_one_iff _).mpr fun a ha =>
        Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ha), ENNReal.toReal_one]
    have hsub_eq : subsetOf π = (hfin.toFinset : Set α) := by
      simpa only [subsetOf] using congrArg (fun s : Finset α => (s : Set α)) hπ
    rw [hsub_eq]
    linarith [(abs_le.mp (abs_toOuterMeasure_toReal_sub_le_dist p q (hfin.toFinset : Set α))).1,
      hq1, hdist]
  have hbad := heavyCoreVerifier_hoeffding_bound S m₁ m₂ hgap p P_hon
  have hacc_eq : V.acceptProb p P_hon = ((V.view p P_hon).toOuterMeasure Acc).toReal := by
    rw [DistVerifier.acceptProb_eq_view]
    exact congrArg ENNReal.toReal (map_decide_apply_true (V.view p P_hon) _)
  have hfail : ((V.view p P_hon).toOuterMeasure Accᶜ).toReal ≤
      2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)) := by
    refine (toOuterMeasure_toReal_mono_on_support (V.view p P_hon) fun v hsupp hv => ?_).trans hbad
    have hview_eq : V.view p P_hon = (iid p (m₁ + m₂)).bind fun x =>
        PMF.pure (⟨x, (), (fun i => x (Fin.castAdd m₂ i), (π, ()))⟩ :
          DistView α (unseenBatchSpec α (Fin S → α) m₁) V.Coins V.samples) := by
      simp only [V, heavyCoreVerifier, unseenBatchVerifier, DistVerifier.view, PMF.pure_bind,
        PMF.map, Function.comp_def]
      refine congrArg (iid p (m₁ + m₂)).bind (funext fun x => ?_)
      have hrun : runInteraction (unseenBatchSpec α (Fin S → α) m₁) P_hon
          (fun i => x (Fin.castAdd m₂ i), fun _ => ()) =
          PMF.pure ((fun i => x (Fin.castAdd m₂ i), (π, ())) :
            Transcript (unseenBatchSpec α (Fin S → α) m₁)) := by
        change runInteraction [.verifier (Fin m₁ → α), .prover (Fin S → α)] P_hon _ = _
        rw [runInteraction_cons_verifier]
        simp only [PMF.pure_bind, runInteraction_cons_prover, runInteraction_nil,
          PMF.map, Function.comp_def]
      rw [hrun]
      exact PMF.pure_bind _ _
    rcases (PMF.mem_support_bind_iff _ _ _).mp (hview_eq ▸ hsupp) with ⟨x, _, hx⟩
    have hπv : unseenBatchProverMsg v.transcript = π :=
      (PMF.mem_support_pure_iff _ _).mp hx ▸ rfl
    have hlt : empiricalFrequency (subsetOf π) (fun j => v.samples (Fin.natAdd m₁ j)) <
        1 - (ε₁ + ε₂) / 2 :=
      not_le.mp fun hle =>
        (by simpa only [Acc, Set.mem_compl_iff, Set.mem_ofPred_eq, hπv] using hv :
          ¬ (0 < S ∧ _)) ⟨hS, hle⟩
    change (ε₂ - ε₁) / 2 ≤ |empiricalFrequency _ _ - (p.toOuterMeasure _).toReal|
    rw [hπv]
    exact le_abs.mpr (.inr (by linarith))
  linarith [hacc_eq, toOuterMeasure_toReal_add_compl (V.view p P_hon) Acc]

/-- Adaptive soundness of `heavyCoreVerifier`: every distribution `ε₂`-far from `supportSizeLe α S`
is accepted with probability at most `2 exp (-m₂ (ε₂ - ε₁)² / 2)` against every adaptive cheating
prover strategy. -/
theorem acceptProb_heavyCoreVerifier_le {α : Type} [Fintype α] [DecidableEq α]
    (S m₁ m₂ : ℕ) {ε₁ ε₂ : ℝ} (hgap : ε₁ ≤ ε₂)
    {p : PMF α} (hfar : FarFrom p (supportSizeLe α S) ε₂)
    (P_adv : ProverStrategy (unseenBatchSpec α (Fin S → α) m₁)) :
    (heavyCoreVerifier α S m₁ m₂ ε₁ ε₂).acceptProb p P_adv ≤
      2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)) := by
  let V := heavyCoreVerifier α S m₁ m₂ ε₁ ε₂
  let subsetOf : (Fin S → α) → Set α := fun f => ((Finset.univ.image f : Finset α) : Set α)
  have hbad := heavyCoreVerifier_hoeffding_bound S m₁ m₂ hgap p P_adv
  have hacc_eq : V.acceptProb p P_adv =
      ((V.view p P_adv).toOuterMeasure
        {v | 0 < S ∧ 1 - (ε₁ + ε₂) / 2 ≤
          empiricalFrequency (subsetOf (unseenBatchProverMsg v.transcript))
            (fun j => v.samples (Fin.natAdd m₁ j))}).toReal := by
    rw [DistVerifier.acceptProb_eq_view]
    exact congrArg ENNReal.toReal (map_decide_apply_true (V.view p P_adv) _)
  rw [hacc_eq]
  refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun v hv => ?_)).trans hbad
  obtain ⟨hS, hrate⟩ := hv
  have hε₂_le : ε₂ ≤ 1 := by
    obtain ⟨a₀, _⟩ := p.support_nonempty
    have hpure : PMF.pure a₀ ∈ supportSizeLe α S :=
      ⟨by simp, by simpa using Nat.succ_le_of_lt hS⟩
    exact (hfar _ hpure).trans (dist_le_one _ _)
  set A : Finset α := Finset.univ.image (unseenBatchProverMsg v.transcript)
  have hAcard : A.card ≤ S := by
    simpa only [A, Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_le (s := Finset.univ) (f := unseenBatchProverMsg v.transcript)
  have hmass : (p.toOuterMeasure (A : Set α)).toReal ≤ 1 - ε₂ := by
    by_cases hevent : ∃ a ∈ (A : Set α), a ∈ p.support
    · exact toOuterMeasure_le_one_sub_of_farFrom_supportSizeLe hfar hAcard hevent
    · have h0 : (p.toOuterMeasure (A : Set α)).toReal = 0 :=
        le_antisymm (not_lt.mp (mt (toOuterMeasure_toReal_pos_iff p _).mp hevent))
          ENNReal.toReal_nonneg
      linarith
  change (ε₂ - ε₁) / 2 ≤ |empiricalFrequency (A : Set α) (fun j => v.samples (Fin.natAdd m₁ j)) -
    (p.toOuterMeasure (A : Set α)).toReal|
  exact le_abs.mpr (.inl (by linarith))

/-- **Tolerant heavy-core / residual-mass verification theorem**: for any `ε₁ ≤ ε₂`,
`heavyCoreVerifier α S m₁ m₂ ε₁ ε₂` is an unconditionally sound tolerant distribution IP for
`supportSizeLe α S` with exponential error `2 exp (-m₂ (ε₂ - ε₁)² / 2)` against arbitrary
adaptive cheating provers. -/
theorem isTolerantDistIP_heavyCoreVerifier {α : Type} [Fintype α] [DecidableEq α]
    (S m₁ m₂ : ℕ) {ε₁ ε₂ : ℝ} (hgap : ε₁ ≤ ε₂) :
    IsTolerantDistIP (heavyCoreVerifier α S m₁ m₂ ε₁ ε₂) (supportSizeLe α S) ε₁ ε₂
      (1 - 2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)))
      (2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2))) where
  complete _ hnear := le_acceptProb_heavyCoreVerifier S m₁ m₂ hgap hnear
  sound _ hfar P_adv := acceptProb_heavyCoreVerifier_le S m₁ m₂ hgap hfar P_adv

/-- **`(2 / 3, 1 / 3)` tolerant heavy-core / residual-mass protocol**: choosing
`m₂ = ⌈2 * Real.log 6 / (ε₂ - ε₁)²⌉₊` unseen samples yields an unconditionally sound tolerant
distribution IP for `supportSizeLe α S` with completeness `2 / 3`, soundness `1 / 3`, and at most
`(m₁ + S) * Nat.clog 2 |α|` communication bits. -/
theorem exists_heavyCoreVerifier_two_thirds {α : Type} [Fintype α] [DecidableEq α]
    (S m₁ : ℕ) {ε₁ ε₂ : ℝ} (hgap : ε₁ < ε₂) :
    let m₂ := ⌈2 * Real.log 6 / (ε₂ - ε₁) ^ 2⌉₊
    (m₂ : ℝ) < 2 * Real.log 6 / (ε₂ - ε₁) ^ 2 + 1 ∧
      HasCommBound (unseenBatchSpec α (Fin S → α) m₁)
        ((m₁ + S) * Nat.clog 2 (Fintype.card α)) ∧
      IsTolerantDistIP (heavyCoreVerifier α S m₁ m₂ ε₁ ε₂) (supportSizeLe α S) ε₁ ε₂
        (2 / 3) (1 / 3) := by
  intro m₂
  have hd : 0 < ε₂ - ε₁ := sub_pos.mpr hgap
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have htail : 2 * Real.exp (-((m₂ : ℝ) * (ε₂ - ε₁) ^ 2 / 2)) ≤ 1 / 3 := by
    have hmul : 2 * Real.exp (-(((ε₂ - ε₁) ^ 2 / 2) * (m₂ : ℝ))) ≤ 1 / 3 :=
      Real.mul_exp_neg_le_of_log (K := 2) le_rfl two_pos (by positivity) (by norm_num) (by
        have h6 : (2 : ℝ) / (1 / 3) = 6 := by norm_num
        rw [h6, div_div_eq_mul_div, mul_comm (Real.log 6) 2]
        exact Nat.le_ceil _)
    simpa only [mul_comm ((ε₂ - ε₁) ^ 2 / 2) (m₂ : ℝ), mul_div_assoc] using hmul
  have hIP := isTolerantDistIP_heavyCoreVerifier (α := α) S m₁ m₂ hgap.le
  refine ⟨Nat.ceil_lt_add_one (by positivity), hasCommBound_heavyCoreVerifier α S m₁,
    fun p hp => ?_, fun p hfar P_adv => (hIP.sound p hfar P_adv).trans htail⟩
  obtain ⟨P_hon, hP⟩ := hIP.complete p hp
  exact ⟨P_hon, by linarith⟩

/-! ### Tolerant closeness-to-property wrapper via `ClosenessCollision` -/

/-- Tolerant MA verifier for a distribution property `P` backed by a witness family
`claim : Proof → PMF α`: verifies `claim π ∈ P`, draws `k` internal samples from `claim π`, and
runs `Cslib.DistributionTesting.closenessTester k γ` against the `k` samples from `p`. -/
@[expose] noncomputable def tolerantClosenessMAVerifier {α : Type u} [DecidableEq α]
    {Proof : Type} (P : Set (PMF α)) (claim : Proof → PMF α) (k : ℕ) (γ : ℝ) :
    MADistVerifier α Proof where
  samples := k
  verify π x :=
    letI := Classical.dec (claim π ∈ P)
    if claim π ∈ P then
      (iid (claim π) k).bind fun y => Cslib.DistributionTesting.closenessTester k γ x y
    else
      PMF.pure false

/-- Exact acceptance probability of `tolerantClosenessMAVerifier`. -/
@[simp, scoped grind =] theorem tolerantClosenessMAVerifier_acceptProb {α : Type u}
    [DecidableEq α] {Proof : Type} (P : Set (PMF α)) (claim : Proof → PMF α)
    (k : ℕ) (γ : ℝ) (p : PMF α) (π : Proof) :
    (tolerantClosenessMAVerifier P claim k γ).acceptProb p π =
      letI := Classical.dec (claim π ∈ P)
      if claim π ∈ P then
        Cslib.DistributionTesting.acceptProb₂
          (Cslib.DistributionTesting.closenessTester k γ) p (claim π)
      else 0 := by
  classical
  rw [MADistVerifier.acceptProb_eq, tolerantClosenessMAVerifier,
    Cslib.DistributionTesting.acceptProb_eq]
  by_cases hmem : claim π ∈ P
  · simp [ite_eq_left hmem, Cslib.DistributionTesting.acceptProb₂_eq]
  · simp [ite_eq_right hmem]

/-- **`ℓ₂`-tolerant completeness of `tolerantClosenessMAVerifier`**: if `p` is `(γ / 2)`-close in
`ℓ₂` to some witness `claim π ∈ P` and both collision probabilities are at most `b`, then
`tolerantClosenessMAVerifier` accepts with probability at least `1 - δ` once
`36 √b ≤ (k - 1) γ² δ`. -/
theorem tolerantClosenessMAVerifier_complete {α : Type u} [Fintype α] [DecidableEq α]
    {Proof : Type} {P : Set (PMF α)} {claim : Proof → PMF α} {k : ℕ} {γ δ b : ℝ}
    {p : PMF α} {π : Proof} (hmem : claim π ∈ P) (hδ : 0 < δ)
    (hp : collisionProbability p ≤ b) (hq : collisionProbability (claim π) ≤ b)
    (hk : 36 * Real.sqrt b ≤ ((k : ℝ) - 1) * γ ^ 2 * δ)
    (hl2 : ∑ a, ((p a).toReal - (claim π a).toReal) ^ 2 ≤ γ ^ 2 / 4) :
    1 - δ ≤ (tolerantClosenessMAVerifier P claim k γ).acceptProb p π := by
  classical
  rw [tolerantClosenessMAVerifier_acceptProb, ite_eq_left hmem]
  exact Cslib.DistributionTesting.le_acceptProb₂_closenessTester hδ hp hq hk hl2

/-- **`ℓ₂`-tolerant soundness of `tolerantClosenessMAVerifier`**: if `p` is at `ℓ₂` distance at
least `γ` from every `q ∈ P` (with collision probabilities at most `b`), then every proof `π` is
accepted with probability at most `δ` once `36 √b ≤ (k - 1) γ² δ`. -/
theorem tolerantClosenessMAVerifier_sound {α : Type u} [Fintype α] [DecidableEq α]
    {Proof : Type} {P : Set (PMF α)} {claim : Proof → PMF α} {k : ℕ} {γ δ b : ℝ}
    {p : PMF α} (hδ : 0 < δ) (hp : collisionProbability p ≤ b)
    (hb : ∀ q ∈ P, collisionProbability q ≤ b)
    (hk : 36 * Real.sqrt b ≤ ((k : ℝ) - 1) * γ ^ 2 * δ)
    (hfar : ∀ q ∈ P, γ ^ 2 ≤ ∑ a, ((p a).toReal - (q a).toReal) ^ 2) (π : Proof) :
    (tolerantClosenessMAVerifier P claim k γ).acceptProb p π ≤ δ := by
  classical
  rw [tolerantClosenessMAVerifier_acceptProb]
  by_cases hmem : claim π ∈ P
  · rw [ite_eq_left hmem]
    exact Cslib.DistributionTesting.acceptProb₂_closenessTester_le hδ hp (hb _ hmem) hk
      (hfar _ hmem)
  · rw [ite_eq_right hmem]
    exact hδ.le

/-- **Total-variation tolerant closeness-to-property IP wrapper**: given a finite `ε₀`-net
`claim : Proof → PMF α` inside `P`, `tolerantClosenessMAVerifier` at `γ = 2 * ε₂ / √|α|` yields an
unconditionally sound `IsTolerantDistIP` distinguishing `NearTo p P ε₁` from `FarFrom p P ε₂`
whenever `2 * (ε₁ + ε₀) * √|α| ≤ ε₂` and `27 * |α| ≤ (k - 1) * ε₂²` (this unflattened TV
specialization takes `O(|α| / ε₂²)` samples, whereas sublinear `O(√b / γ²)` sample complexity
comes from the `b`-bounded `ℓ₂` theorems `tolerantClosenessMAVerifier_complete` and
`tolerantClosenessMAVerifier_sound`). -/
theorem isTolerantDistIP_tolerantClosenessMAVerifier {α : Type u} [Fintype α] [DecidableEq α]
    {Proof : Type} [Fintype Proof] (P : Set (PMF α)) (claim : Proof → PMF α)
    {ε₀ ε₁ ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hcover : ∀ q ∈ P, ∃ π : Proof, claim π ∈ P ∧ dist q (claim π) ≤ ε₀)
    (hnear : 2 * (ε₁ + ε₀) * Real.sqrt (Fintype.card α : ℝ) ≤ ε₂)
    {k : ℕ} (hk : 27 * (Fintype.card α : ℝ) ≤ ((k : ℝ) - 1) * ε₂ ^ 2) :
    IsTolerantDistIP
      (tolerantClosenessMAVerifier P claim k
        (2 * ε₂ / Real.sqrt (Fintype.card α : ℝ))).toDistVerifier
      P ε₁ ε₂ (2 / 3) (1 / 3) := by
  set n : ℝ := (Fintype.card α : ℝ)
  set γ : ℝ := 2 * ε₂ / Real.sqrt n
  set M := tolerantClosenessMAVerifier P claim k γ
  have hγsq (hn : 0 < n) : γ ^ 2 = 4 * ε₂ ^ 2 / n := by
    rw [show γ = 2 * ε₂ / Real.sqrt n from rfl, div_pow, Real.sq_sqrt hn.le]
    ring
  have hkey (hn : 0 < n) : 36 * Real.sqrt 1 ≤ ((k : ℝ) - 1) * γ ^ 2 * (1 / 3) := by
    rw [Real.sqrt_one, hγsq hn]
    have hdiv : ((k : ℝ) - 1) * (4 * ε₂ ^ 2 / n) * (1 / 3) =
        4 * (((k : ℝ) - 1) * ε₂ ^ 2) / (3 * n) := by ring
    rw [hdiv, le_div_iff₀ (mul_pos zero_lt_three hn)]
    linarith
  constructor
  · rintro p ⟨q, hq, hpq⟩
    have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩)
    obtain ⟨π, hmem, hqπ⟩ := hcover q hq
    refine ⟨PMF.pure (π, ()), ?_⟩
    rw [DistVerifier.acceptProb_prover_pure, M.toMADistVerifier_toDistVerifier]
    have hdpπ : dist p (claim π) ≤ ε₁ + ε₀ := (dist_triangle p q (claim π)).trans (by linarith)
    have hsum_l2 : ∑ a, ((p a).toReal - (claim π a).toReal) ^ 2 ≤ (2 * dist p (claim π)) ^ 2 := by
      have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun a => |(p a).toReal - (claim π a).toReal|) fun _ _ => abs_nonneg _
      have h2 : ∑ a, |(p a).toReal - (claim π a).toReal| = 2 * dist p (claim π) := by
        rw [dist_eq]
        ring
      simpa only [sq_abs, h2] using h1
    have hl2 : ∑ a, ((p a).toReal - (claim π a).toReal) ^ 2 ≤ γ ^ 2 / 4 := by
      have hsq : (2 * dist p (claim π)) ^ 2 ≤ ε₂ ^ 2 / n := by
        rw [le_div_iff₀ hn, ← Real.sq_sqrt hn.le, ← mul_pow]
        exact pow_le_pow_left₀
          (mul_nonneg (mul_nonneg zero_le_two dist_nonneg) (Real.sqrt_nonneg n))
          (by nlinarith [Real.sqrt_nonneg n]) 2
      have hγ4 : γ ^ 2 / 4 = ε₂ ^ 2 / n := by
        rw [hγsq hn]
        ring
      linarith [hsum_l2, hsq, hγ4]
    linarith [tolerantClosenessMAVerifier_complete (b := 1) (δ := 1 / 3) hmem
      (by norm_num) (collisionProbability_le_one p) (collisionProbability_le_one _) (hkey hn) hl2]
  · intro p hfar P_adv
    have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p.support_nonempty.choose⟩)
    rw [DistVerifier.acceptProb_prover_eq_bind]
    have hbound (π : Proof) :
        (((iid p M.toDistVerifier.samples).bind
          (M.toDistVerifier.toMADistVerifier.verify π)) true).toReal ≤ 1 / 3 := by
      have hs : M.toDistVerifier.toMADistVerifier.acceptProb p π ≤ 1 / 3 := by
        rw [M.toMADistVerifier_toDistVerifier]
        exact tolerantClosenessMAVerifier_sound (P := P) (claim := claim) (k := k) (γ := γ)
          (b := 1) (δ := 1 / 3) (p := p) (by norm_num) (collisionProbability_le_one p)
          (fun q _ => collisionProbability_le_one q) (hkey hn) (fun q hq => by
            have hcs := four_mul_dist_sq_le_card_mul_sum_sq p q
            have hεq : ε₂ ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ hε₂.le (hfar q hq) 2
            rw [hγsq hn, div_le_iff₀ hn]
            nlinarith) π
      rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq] at hs
      exact hs
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (bind_apply_le_on_support P_adv fun ⟨π, _⟩ _ =>
        (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by norm_num)).mpr (hbound π))

/-! ### Non-vacuity and boundary witnesses -/

/-- The uniform distribution on a nonempty finite type `α` is `(1 - S / |α|)`-far from every
distribution of support size at most `S`. -/
private theorem farFrom_uniformOfFintype_supportSizeLe {α : Type} [Fintype α] [Nonempty α] (S : ℕ) :
    FarFrom (uniformOfFintype α) (supportSizeLe α S) (1 - (S : ℝ) / Fintype.card α) := by
  classical
  rintro q ⟨hfin, hcard⟩
  have hs : hfin.toFinset.card ≤ S :=
    (Set.ncard_eq_toFinset_card q.support hfin).symm.trans_le hcard
  have hq1 : (q.toOuterMeasure (hfin.toFinset : Set α)).toReal = 1 := by
    rw [(q.toOuterMeasure_apply_eq_one_iff _).mpr fun a ha =>
      Finset.mem_coe.mpr (hfin.mem_toFinset.mpr ha), ENNReal.toReal_one]
  have hu : ((uniformOfFintype α).toOuterMeasure (hfin.toFinset : Set α)).toReal =
      (hfin.toFinset.card : ℝ) / Fintype.card α := by
    simp only [toOuterMeasure_apply_toReal, Finset.mem_coe, uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hle : (hfin.toFinset.card : ℝ) / Fintype.card α ≤ (S : ℝ) / Fintype.card α :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (Nat.cast_nonneg _)
  have hdist := (abs_le.mp (abs_toOuterMeasure_toReal_sub_le_dist (uniformOfFintype α) q
    (hfin.toFinset : Set α))).1
  linarith

/-- `flatUniformMAVerifier` rejects with probability `1` whenever `0 < S ∧ Function.Injective π`
fails. -/
private theorem flatUniformMAVerifier_acceptProb_eq_zero_of_not_valid {α : Type} [DecidableEq α]
    {S k : ℕ} {ε : ℝ} (p : PMF α) {π : Fin S → α} (h : ¬ (0 < S ∧ Function.Injective π)) :
    (flatUniformMAVerifier α S k ε).acceptProb p π = 0 := by
  rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
  have hfun : (flatUniformMAVerifier α S k ε).verify π = fun _ => PMF.pure false := by
    funext x
    dsimp only [flatUniformMAVerifier]
    exact dite_eq_right fun hc => h ⟨hc.1, hc.2.1⟩
  simp [hfun]

/-- Non-vacuity witness for `supportSizeMAVerifier` on `Bool`: `PMF.pure false` lies in
`supportSizeLe Bool 1`, `uniformOfFintype Bool` is `1 / 2`-far from `supportSizeLe Bool 1`, and
`supportSizeMAVerifier Bool 1 4` achieves completeness `1` and soundness `≤ 1 / 3` at
`ε = 1 / 2`. -/
private example :
    PMF.pure false ∈ supportSizeLe Bool 1 ∧
      FarFrom (uniformOfFintype Bool) (supportSizeLe Bool 1) (1 / 2) ∧
      IsMADistTester (supportSizeMAVerifier Bool 1 4) (supportSizeLe Bool 1) (1 / 2) 1 (1 / 3) := by
  refine ⟨by simp [supportSizeLe], ?_, isMADistTester_supportSizeMAVerifier 1 (by norm_num)⟩
  simpa only [Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    farFrom_uniformOfFintype_supportSizeLe (α := Bool) 1

/-- Non-vacuity witness for `heavyCoreVerifier` on `Fin 4` with nonzero visible batch `m₁ = 2`:
a `(3 / 4, 1 / 4)` two-point distribution lies outside `supportSizeLe (Fin 4) 1` yet satisfies
`NearTo · (supportSizeLe (Fin 4) 1) (1 / 4)`, `uniformOfFintype (Fin 4)` satisfies
`FarFrom · (supportSizeLe (Fin 4) 1) (3 / 4)`, and `heavyCoreVerifier (Fin 4) 1 2 16` at
`(ε₁, ε₂) = (1 / 4, 3 / 4)` achieves non-vacuous tolerant completeness and adaptive soundness
with communication bound `6`. -/
private example :
    let pNear : PMF (Fin 4) :=
      (uniformOfFintype (Fin 4)).map fun i => if i = 0 then (1 : Fin 4) else 0
    pNear ∉ supportSizeLe (Fin 4) 1 ∧
      NearTo pNear (supportSizeLe (Fin 4) 1) (1 / 4) ∧
      FarFrom (uniformOfFintype (Fin 4)) (supportSizeLe (Fin 4) 1) (3 / 4) ∧
      HasCommBound (unseenBatchSpec (Fin 4) (Fin 1 → Fin 4) 2) 6 ∧
      IsTolerantDistIP (heavyCoreVerifier (Fin 4) 1 2 16 (1 / 4) (3 / 4))
        (supportSizeLe (Fin 4) 1) (1 / 4) (3 / 4)
        (1 - 2 * Real.exp (-2)) (2 * Real.exp (-2)) := by
  intro pNear
  have hnot : pNear ∉ supportSizeLe (Fin 4) 1 := by
    rintro ⟨hfin, hcard⟩
    have h0 : (0 : Fin 4) ∈ pNear.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨1, by simp, by decide⟩
    have h1 : (1 : Fin 4) ∈ pNear.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨0, by simp, by decide⟩
    exact (by decide : (0 : Fin 4) ≠ 1) ((Set.ncard_le_one_iff hfin).mp hcard h0 h1)
  have hnear : NearTo pNear (supportSizeLe (Fin 4) 1) (1 / 4) := by
    refine ⟨PMF.pure 0, by simp [supportSizeLe], ?_⟩
    rw [dist_comm, dist_eq_sum_max_sub_zero, Fin.sum_univ_four]
    have hp0 : (pNear 0).toReal = 3 / 4 := by
      have h0 : pNear 0 = (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ := by
        simp only [pNear, PMF.map_apply, tsum_fintype, Fin.sum_univ_four, uniformOfFintype_apply,
          Fintype.card_fin]
        norm_num
      rw [h0, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
      norm_num
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, hp0,
      show ((1 : Fin 4) = 0) ↔ False by decide, show ((2 : Fin 4) = 0) ↔ False by decide,
      show ((3 : Fin 4) = 0) ↔ False by decide, ENNReal.toReal_zero, zero_sub,
      max_eq_right (neg_nonpos.mpr ENNReal.toReal_nonneg)]
    norm_num
  have hfar : FarFrom (uniformOfFintype (Fin 4)) (supportSizeLe (Fin 4) 1) (3 / 4) := by
    simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
      farFrom_uniformOfFintype_supportSizeLe (α := Fin 4) 1
  have hcomm : HasCommBound (unseenBatchSpec (Fin 4) (Fin 1 → Fin 4) 2) 6 := by
    simpa only [Fintype.card_fin, show (2 + 1) * Nat.clog 2 4 = 6 by decide] using
      hasCommBound_heavyCoreVerifier (Fin 4) 1 2
  have hip := isTolerantDistIP_heavyCoreVerifier (α := Fin 4) 1 2 16
    (ε₁ := 1 / 4) (ε₂ := 3 / 4) (by norm_num)
  exact ⟨hnot, hnear, hfar, hcomm, by
    simpa only [show ((16 : ℕ) : ℝ) * ((3 / 4 : ℝ) - 1 / 4) ^ 2 / 2 = 2 by norm_num] using hip⟩

/-- Non-vacuity and boundary-guard witness for `flatUniformMAVerifier` on `Fin 4`:
`uniformOfFinset {0, 1}` belongs to `flatUniformProperty (Fin 4) 2`, `uniformOfFintype (Fin 4)` is
`1 / 2`-far from it, `flatUniformMAVerifier (Fin 4) 2 961 (1 / 2)` is a `(2 / 3, 1 / 3)` MA
tester, and both the `0 < S` and injectivity guards reject invalid proofs with acceptance
probability `0`. -/
private example :
    uniformOfFinset ({0, 1} : Finset (Fin 4)) (by simp) ∈ flatUniformProperty (Fin 4) 2 ∧
      FarFrom (uniformOfFintype (Fin 4)) (flatUniformProperty (Fin 4) 2) (1 / 2) ∧
      IsMADistTester (flatUniformMAVerifier (Fin 4) 2 961 (1 / 2))
        (flatUniformProperty (Fin 4) 2) (1 / 2) (2 / 3) (1 / 3) ∧
      (flatUniformMAVerifier (Fin 4) 0 1 (1 / 2)).acceptProb
        (uniformOfFintype (Fin 4)) Fin.elim0 = 0 ∧
      (flatUniformMAVerifier (Fin 4) 2 961 (1 / 2)).acceptProb
        (PMF.pure 0) (fun _ => 0) = 0 := by
  have hfar : FarFrom (uniformOfFintype (Fin 4)) (flatUniformProperty (Fin 4) 2) (1 / 2) := by
    rintro q ⟨s, hs, hcard, rfl⟩
    have hmem : uniformOfFinset s hs ∈ supportSizeLe (Fin 4) 2 := by
      have hsupp : (uniformOfFinset s hs).support = (s : Set (Fin 4)) :=
        Set.ext fun a => mem_support_uniformOfFinset_iff hs a
      exact ⟨hsupp ▸ s.finite_toSet, by rw [hsupp, Set.ncard_coe_finset, hcard]⟩
    have hf := farFrom_uniformOfFintype_supportSizeLe (α := Fin 4) 2 _ hmem
    simpa only [Fintype.card_fin, Nat.cast_ofNat,
      show (1 : ℝ) - 2 / 4 = 1 / 2 by norm_num] using hf
  have hsqrt2 : Real.sqrt (2 : ℝ) ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htester := isMADistTester_flatUniformMAVerifier (α := Fin 4) 2 (k := 961) (ε := 1 / 2)
    (by norm_num) (by
      push_cast
      linarith)
  exact ⟨⟨{0, 1}, by simp, by decide, rfl⟩, hfar, htester,
    flatUniformMAVerifier_acceptProb_eq_zero_of_not_valid _ (by simp),
    flatUniformMAVerifier_acceptProb_eq_zero_of_not_valid _ fun h =>
      (by decide : (0 : Fin 2) ≠ 1) (h.2 rfl)⟩

/-- Non-vacuity and boundary witness for `isTolerantDistIP_tolerantClosenessMAVerifier` on `Fin 4`:
for the `(1 / 16)`-neighborhood `P` of `supportSizeLe (Fin 4) 1` covered by the 4-point net
`PMF.pure`, `hcover` (`ε₀ = 1 / 16`), the gap `2 * (ε₁ + ε₀) * √|α| ≤ ε₂`
(`ε₁ = 1 / 16`, `ε₂ = 1 / 2`), the sample bound `27 * 4 ≤ (433 - 1) * (1 / 2)²`, `NearTo`,
`FarFrom`, and the `claim π ∉ P` rejection guard hold simultaneously. -/
private example :
    let P : Set (PMF (Fin 4)) := {q | NearTo q (supportSizeLe (Fin 4) 1) (1 / 16)}
    NearTo (PMF.pure (0 : Fin 4)) P (1 / 16) ∧
      FarFrom (uniformOfFintype (Fin 4)) P (1 / 2) ∧
      IsTolerantDistIP
        (tolerantClosenessMAVerifier P PMF.pure 433
          (2 * (1 / 2 : ℝ) / Real.sqrt (Fintype.card (Fin 4) : ℝ))).toDistVerifier
        P (1 / 16) (1 / 2) (2 / 3) (1 / 3) ∧
      (tolerantClosenessMAVerifier {PMF.pure (0 : Fin 4)} PMF.pure 433 (1 / 2)).acceptProb
        (PMF.pure 1) 1 = 0 := by
  intro P
  have hpure_mem (a : Fin 4) : PMF.pure a ∈ P :=
    nearTo_of_mem (by simp [supportSizeLe]) (by norm_num)
  have hcover : ∀ q ∈ P, ∃ π : Fin 4, PMF.pure π ∈ P ∧ dist q (PMF.pure π) ≤ 1 / 16 := by
    rintro q ⟨r, ⟨hfin, hcard⟩, hqr⟩
    obtain ⟨a₀, ha₀⟩ := r.support_nonempty
    have hsingle : ∀ a ∈ r.support, a = a₀ := fun a ha =>
      (Set.ncard_le_one_iff hfin).mp hcard ha ha₀
    have hr_pure : r = PMF.pure a₀ := by
      ext a
      by_cases ha : a = a₀
      · rw [ha]
        have hsum := r.tsum_coe
        rw [tsum_eq_single a₀ fun b hb =>
          (PMF.apply_eq_zero_iff r b).mpr fun h => hb (hsingle b h)] at hsum
        simp [hsum]
      · simp [ha, (PMF.apply_eq_zero_iff r a).mpr fun h => ha (hsingle a h)]
    exact ⟨a₀, hpure_mem a₀, hr_pure ▸ hqr⟩
  have hfar : FarFrom (uniformOfFintype (Fin 4)) P (1 / 2) := by
    rintro q ⟨r, hr, hqr⟩
    have hu := farFrom_uniformOfFintype_supportSizeLe (α := Fin 4) 1 r hr
    have hu' : (3 / 4 : ℝ) ≤ dist (uniformOfFintype (Fin 4)) r := by
      simpa only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat,
        show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using hu
    linarith [dist_triangle (uniformOfFintype (Fin 4)) q r, dist_comm q r]
  have hsqrt4 : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hip := isTolerantDistIP_tolerantClosenessMAVerifier P PMF.pure
    (ε₀ := 1 / 16) (ε₁ := 1 / 16) (ε₂ := 1 / 2) (k := 433) (by norm_num) hcover
    (by
      rw [hsqrt4]
      norm_num)
    (by
      rw [Fintype.card_fin]
      norm_num)
  have hguard :
      (tolerantClosenessMAVerifier {PMF.pure (0 : Fin 4)} PMF.pure 433 (1 / 2)).acceptProb
        (PMF.pure 1) 1 = 0 := by
    have hne : PMF.pure (1 : Fin 4) ∉ ({PMF.pure (0 : Fin 4)} : Set (PMF (Fin 4))) := by
      intro h
      have h10 : PMF.pure (1 : Fin 4) 1 = PMF.pure (0 : Fin 4) 1 :=
        congrArg (fun μ : PMF (Fin 4) => μ 1) (Set.mem_singleton_iff.mp h)
      simp at h10
    rw [tolerantClosenessMAVerifier_acceptProb, ite_eq_right hne]
  exact ⟨nearTo_of_mem (hpure_mem 0) (by norm_num), hfar, hip, hguard⟩

end Cslib.DistributionTesting.Interactive
