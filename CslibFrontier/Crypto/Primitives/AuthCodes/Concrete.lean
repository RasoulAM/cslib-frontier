/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AuthCodes
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import CslibFrontier.Tactic.PRHL

/-!
# Concrete Game-Based Security for Unconditional Authentication Codes

Game-based concrete impersonation (`impersonationGame`) and adaptive substitution
(`substitutionGame`) experiments for the uniform-key unconditional authentication codes in
`CslibFrontier/Crypto/Primitives/AuthCodes.lean`, phrased directly in terms of `Game.SuccWithin`.

## Main definitions

* `Cslib.Crypto.Primitives.AuthCodes.impersonationGame`: concrete impersonation experiment
  sampling a uniform key and an adversarial message forgery.
* `Cslib.Crypto.Primitives.AuthCodes.substitutionGame`: concrete adaptive substitution experiment
  sampling a source message and uniform key, giving the adversary `(s, tag k s)`, and accepting on
  valid distinct-message forgeries.

## Main results

* `Cslib.Crypto.Primitives.AuthCodes.succProbability_impersonationGame_le_of_impProb_le`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_impersonationGame_of_impProb_le`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_impersonationGame_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_impersonationGame_affineAuthCode`: concrete
  `Game.SuccWithin` impersonation upper bounds for arbitrary randomized adversaries against
  general, pairwise-independent Cartesian, and affine authentication codes (`|T n|⁻¹`).
* `Cslib.Crypto.Primitives.AuthCodes.not_succWithin_impersonationGame_of_exists_ge`,
  `Cslib.Crypto.Primitives.AuthCodes.not_succWithin_impersonationGame_cartesian`: point-mass
  refutations proving that no general authentication code beats `|S n| / |M n|` and no Cartesian
  code beats `|T n|⁻¹`.
* `Cslib.Crypto.Primitives.AuthCodes.succProbability_substitutionGame_le_of_subJointProb_le`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_substitutionGame_of_subJointProb_le`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_substitutionGame_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.succWithin_substitutionGame_affineAuthCode`: concrete
  `Game.SuccWithin` adaptive substitution bounds (`|T n|⁻¹`) for arbitrary source distributions and
  randomized tag-observing adversaries without finiteness assumptions on the source space `S n`.
* `Cslib.Crypto.Primitives.AuthCodes.not_succWithin_substitutionGame_cartesian`: deterministic
  adaptive refutation proving that no Cartesian code with `[Nontrivial (S n)]` beats
  substitution error `|T n|⁻¹`.
-/

public section

namespace Cslib.Crypto.Primitives.AuthCodes

open Cslib.Probability
open scoped BigOperators ENNReal NNReal

section Impersonation

/-- Concrete impersonation experiment against a family of authentication codes `c`: draw a uniform
key `k ← K n`, sample the adversary's forged message `m ← adv n`, and output whether `m` is valid
under `k`. -/
@[expose] noncomputable def impersonationGame {S M K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n)) (adv : ∀ n, PMF (M n)) (n : ℕ) : Game :=
  letI := Classical.propDecidable
  (PMF.uniformOfFintype (K n)).bind fun k =>
    (adv n).bind fun m => PMF.pure (decide ((c n).valid k m))

private theorem impersonationGame_apply_true {S M K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n)) (adv : ∀ n, PMF (M n)) (n : ℕ) :
    (impersonationGame c adv n) true = ∑' m : M n, (adv n) m * impProb (c n) m := by
  unfold impersonationGame
  rhl_swap left m to_front
  rw [PMF.bind_apply]
  refine tsum_congr fun m => ?_
  congr 1
  exact @Cslib.Probability.PMF.bind_pure_decide_apply_true _ (PMF.uniformOfFintype (K n))
    (fun k => (c n).valid k m) (fun k => Classical.propDecidable _)

/-- Pointwise impersonation success bound at parameter `n` for arbitrary randomized adversaries. -/
theorem succProbability_impersonationGame_le_of_impProb_le {S M K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {c : ∀ n, AuthCode (S n) (M n) (K n)} {adv : ∀ n, PMF (M n)} {n : ℕ} {p : ℝ≥0}
    (hp : ∀ m : M n, impProb (c n) m ≤ p) :
    Game.succProbability (impersonationGame c adv n) ≤ p := by
  rw [Game.succProbability_le_iff_apply_true_le, impersonationGame_apply_true]
  exact Cslib.Probability.PMF.tsum_mul_le_of_forall_le (adv n) fun m => hp m

/-- Concrete `Game.SuccWithin` impersonation bound for an authentication code family whenever every
message has impersonation probability at most `ε n r`. -/
theorem succWithin_impersonationGame_of_impProb_le {Resource : Type*} {S M K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (M n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (hp : ∀ n r adv, Within n r adv → ∀ m : M n, impProb (c n) m ≤ ε n r) :
    Game.SuccWithin (impersonationGame c) Within ε :=
  fun n r adv hadv => succProbability_impersonationGame_le_of_impProb_le (hp n r adv hadv)

/-- Any Cartesian code with a pairwise-independent tag family satisfies `Game.SuccWithin`
impersonation security with concrete error `(Fintype.card (T n) : ℝ≥0)⁻¹`. -/
theorem succWithin_impersonationGame_of_isPairwiseIndependentHash {Resource : Type*}
    {S T K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (hhash : ∀ n, IsPairwiseIndependentHash (c n).tag)
    (Within : ℕ → Resource → (∀ n, PMF (S n × T n)) → Prop) :
    Game.SuccWithin (impersonationGame fun n => (c n).toAuthCode) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  refine succWithin_impersonationGame_of_impProb_le (fun n => (c n).toAuthCode) Within _ ?_
  intro n _ _ _ ⟨s, t⟩
  have : Nonempty (T n) := ⟨t⟩
  rw [impProb_of_isPairwiseIndependentHash (c n) (hhash n) s t,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

/-- Concrete `Game.SuccWithin` impersonation bound `(Fintype.card (F n) : ℝ≥0)⁻¹` for
`affineAuthCode`. -/
theorem succWithin_impersonationGame_affineAuthCode {Resource : Type*} (F : ℕ → Type*)
    [∀ n, AddGroup (F n)] [∀ n, Mul (F n)] [∀ n, Fintype (F n)]
    (Within : ℕ → Resource → (∀ n, PMF (F n × F n)) → Prop) :
    Game.SuccWithin (impersonationGame fun n => (affineAuthCode (F n)).toAuthCode) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  classical
  refine succWithin_impersonationGame_of_impProb_le
    (fun n => (affineAuthCode (F n)).toAuthCode) Within _ ?_
  intro n _ _ _ ⟨s, t⟩
  have hset : Finset.univ.filter (fun k : F n × F n =>
        k ∈ {k | (affineAuthCode (F n)).toAuthCode.valid k (s, t)}) =
      Finset.univ.image (fun a : F n => (a, -(a * s) + t)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, CartesianAuthCode.valid_iff,
      affineAuthCode, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a, rfl, by rw [← h, neg_add_cancel_left]⟩
    · rintro ⟨a', rfl, rfl⟩
      rw [add_neg_cancel_left]
  rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, hset,
    Finset.card_image_of_injective _ (fun a₁ a₂ h => (Prod.ext_iff.mp h).1),
    Finset.card_univ, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    one_mul, ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]

private theorem not_succWithin_impersonationGame_of_witness {Resource : Type*}
    {S M K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Nonempty (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (M n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource} {mBad : M n} {p : ℝ≥0}
    (hmBad : (p : ℝ≥0∞) ≤ impProb (c n) mBad)
    (hWithin : ∀ f : ∀ m, M m, Within n r₀ (fun m => PMF.pure (f m)))
    (hε : ε n r₀ < p) :
    ¬ Game.SuccWithin (impersonationGame c) Within ε := by
  classical
  let adv : ∀ m, PMF (M m) := fun m =>
    PMF.pure (if hm : m = n then hm ▸ mBad else Classical.arbitrary (M m))
  refine Game.SuccWithin.not_of_lt n r₀ adv (hWithin _)
    (hε.trans_le <| Game.le_succProbability_iff_le_apply_true.mpr ?_)
  rw [impersonationGame_apply_true, tsum_eq_single mBad]
  · simpa only [adv, dite_true, PMF.pure_apply, ite_true, one_mul] using hmBad
  · intro m hm
    simp only [adv, dite_true, PMF.pure_apply, hm, ↓reduceIte, zero_mul]

/-- General impersonation refutation: if `Within` permits point-mass forgeries at `(n, r₀)` and
`ε n r₀ < |S n| / |M n|`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_impersonationGame_of_exists_ge {Resource : Type*} {S M K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Nonempty (M n)]
    (c : ∀ n, AuthCode (S n) (M n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (M n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} [Fintype (S n)] [Fintype (M n)] {r₀ : Resource}
    (hWithin : ∀ f : ∀ m, M m, Within n r₀ (fun m => PMF.pure (f m)))
    (hε : ε n r₀ < (Fintype.card (S n) : ℝ≥0) / (Fintype.card (M n) : ℝ≥0)) :
    ¬ Game.SuccWithin (impersonationGame c) Within ε := by
  obtain ⟨mBad, hmBad⟩ := exists_impProb_ge (c n)
  have hcoe : (((Fintype.card (S n) : ℝ≥0) / (Fintype.card (M n) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤
      impProb (c n) mBad := by
    simpa only [div_eq_mul_inv, ENNReal.coe_mul,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast] using
      hmBad
  exact not_succWithin_impersonationGame_of_witness c Within ε hcoe hWithin hε

/-- Cartesian impersonation refutation: if `Within` permits point-mass forgeries at `(n, r₀)` and
`ε n r₀ < |T n|⁻¹`, then no Cartesian authentication code achieves `Game.SuccWithin`. -/
theorem not_succWithin_impersonationGame_cartesian {Resource : Type*} {S T K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Nonempty (S n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (Within : ℕ → Resource → (∀ n, PMF (S n × T n)) → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} [Fintype (T n)] {r₀ : Resource}
    (hWithin : ∀ f : ∀ m, S m × T m, Within n r₀ (fun m => PMF.pure (f m)))
    (hε : ε n r₀ < (Fintype.card (T n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (impersonationGame fun n => (c n).toAuthCode) Within ε := by
  let s₀ : S n := Classical.arbitrary (S n)
  have : ∀ m, Nonempty (S m × T m) := fun m =>
    ⟨(Classical.arbitrary (S m), (c m).tag (Classical.arbitrary (K m)) (Classical.arbitrary (S m)))⟩
  have : Nonempty (T n) := ⟨(c n).tag (Classical.arbitrary (K n)) s₀⟩
  obtain ⟨tBad, htBad⟩ := (c n).exists_impProb_ge s₀
  have hcoe : (((Fintype.card (T n) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      impProb (c n).toAuthCode (s₀, tBad) := by
    simpa only [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      ENNReal.coe_natCast] using htBad
  exact not_succWithin_impersonationGame_of_witness (fun n => (c n).toAuthCode) Within ε
    hcoe hWithin hε

end Impersonation

section Substitution

/-- Concrete adaptive substitution experiment against a Cartesian authentication code family `c`:
sample a source message `s ← msgDist n` and a uniform key `k ← K n`, show `(s, (c n).tag k s)`
to the adversary `adv n`, and accept if `adv n` outputs `(s', t')` with `s' ≠ s` and
`(c n).tag k s' = t'`. -/
@[expose] noncomputable def substitutionGame {S T K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (adv : ∀ n, S n × T n → PMF (S n × T n)) (n : ℕ) : Game :=
  (msgDist n).bind fun s =>
    (PMF.uniformOfFintype (K n)).bind fun k =>
      (adv n (s, (c n).tag k s)).bind fun forgery =>
        PMF.pure (@decide (forgery.1 ≠ s ∧ (c n).tag k forgery.1 = forgery.2)
          (Classical.propDecidable _))

open Classical in
private theorem subJointProb_cartesian_eq {S T K : Type*}
    [Fintype K] [Nonempty K]
    (c : CartesianAuthCode S T K) (s : S) (t : T) (forgery : S × T) :
    subJointProb c.toAuthCode (s, t) forgery =
      ((Finset.univ.filter fun k : K => c.tag k s = t ∧ c.tag k forgery.1 = forgery.2).card :
          ℝ≥0∞) *
        (Fintype.card K : ℝ≥0∞)⁻¹ := by
  have hfilt : Finset.univ.filter (fun k : K => c.toAuthCode.valid k (s, t) ∧
      c.toAuthCode.valid k forgery) =
      Finset.univ.filter fun k : K => c.tag k s = t ∧ c.tag k forgery.1 = forgery.2 := by
    ext k
    rcases forgery with ⟨s', t'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c.valid_iff]
  rw [subJointProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp only [Set.mem_ofPred_eq, hfilt]

open Classical in
private theorem substitutionGiven_apply_true {S T K : Type*}
    [Fintype K] [Nonempty K] [Fintype T]
    (c : CartesianAuthCode S T K) (adv : S × T → PMF (S × T)) (s : S) :
    ((PMF.uniformOfFintype K).bind fun k =>
        (adv (s, c.tag k s)).bind fun forgery =>
          PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
            (Classical.propDecidable _))) true =
      ∑ t : T, ∑' forgery : S × T, adv (s, t) forgery *
        (if forgery.1 ≠ s then subJointProb c.toAuthCode (s, t) forgery else 0) := by
  rw [PMF.bind_apply, tsum_fintype]
  have hfiber :
      ∑ k : K, (PMF.uniformOfFintype K) k *
          ((adv (s, c.tag k s)).bind fun forgery =>
            PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
              (Classical.propDecidable _))) true =
        ∑ t : T, ∑ k ∈ Finset.univ.filter (fun k : K => c.tag k s = t),
          (PMF.uniformOfFintype K) k *
            ((adv (s, t)).bind fun forgery =>
              PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
                (Classical.propDecidable _))) true := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset T))
      (fun _ _ => Finset.mem_univ _) (g := fun k => c.tag k s)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [hfiber]
  refine Finset.sum_congr rfl fun t _ => ?_
  let sK := Finset.univ.filter fun k : K => c.tag k s = t
  have hinner :
      ∑ k ∈ sK, (PMF.uniformOfFintype K) k *
            ((adv (s, t)).bind fun forgery =>
              PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
                (Classical.propDecidable _))) true =
        ∑ k ∈ sK, ∑' forgery : S × T,
          adv (s, t) forgery * ((PMF.uniformOfFintype K) k *
            (PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
              (Classical.propDecidable _))) true) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun forgery => mul_left_comm _ _ _
  have hswap :
      (∑ k ∈ sK, ∑' forgery : S × T,
          adv (s, t) forgery * ((PMF.uniformOfFintype K) k *
            (PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
              (Classical.propDecidable _))) true)) =
        ∑' forgery : S × T, ∑ k ∈ sK,
          adv (s, t) forgery * ((PMF.uniformOfFintype K) k *
            (PMF.pure (@decide (forgery.1 ≠ s ∧ c.tag k forgery.1 = forgery.2)
              (Classical.propDecidable _))) true) :=
    (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  rw [hinner, hswap]
  refine tsum_congr fun forgery => ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hs : forgery.1 = s
  · simp only [hs, ne_eq, not_true_eq_false, false_and, PMF.pure_apply, decide_false,
      reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [ne_eq, hs, not_false_eq_true, true_and, ↓reduceIte, subJointProb_cartesian_eq,
      PMF.uniformOfFintype_apply, PMF.pure_apply, @eq_comm Bool true, decide_eq_true_eq,
      mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]

/-- Pointwise adaptive substitution bound at parameter `n` from a uniform `subJointProb` bound on
distinct source pairs `s' ≠ s`. -/
theorem succProbability_substitutionGame_le_of_subJointProb_le {S T K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {c : ∀ n, CartesianAuthCode (S n) (T n) (K n)} {msgDist : ∀ n, PMF (S n)}
    {adv : ∀ n, S n × T n → PMF (S n × T n)} {n : ℕ} [Fintype (T n)] {p : ℝ≥0}
    (hp : ∀ s : S n, ∀ t : T n, ∀ s' t', s' ≠ s →
      subJointProb (c n).toAuthCode (s, t) (s', t') ≤ p) :
    Game.succProbability (substitutionGame c msgDist adv n) ≤ Fintype.card (T n) * p := by
  classical
  rw [Game.succProbability_le_iff_apply_true_le, ENNReal.coe_mul, ENNReal.coe_natCast,
    substitutionGame, PMF.bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le (msgDist n) fun s => ?_
  rw [substitutionGiven_apply_true (c n) (adv n) s]
  calc ∑ t : T n, ∑' forgery : S n × T n, adv n (s, t) forgery *
        (if forgery.1 ≠ s then subJointProb (c n).toAuthCode (s, t) forgery else 0)
      ≤ ∑ _t : T n, (p : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun t _ =>
          Cslib.Probability.PMF.tsum_mul_le_of_forall_le (adv n (s, t)) fun forgery => ?_
        split_ifs with hs
        · exact hp s t forgery.1 forgery.2 hs
        · exact zero_le
    _ = (Fintype.card (T n) : ℝ≥0∞) * p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Concrete `Game.SuccWithin` adaptive substitution bound from a `subJointProb` upper bound. -/
theorem succWithin_substitutionGame_of_subJointProb_le {Resource : Type*} {S T K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop)
    (p : ℕ → Resource → ℝ≥0)
    (hp : ∀ n r adv, Within n r adv →
      ∀ s : S n, ∀ t : T n, ∀ s' t', s' ≠ s →
        subJointProb (c n).toAuthCode (s, t) (s', t') ≤ p n r) :
    Game.SuccWithin (substitutionGame c msgDist) Within (fun n r => Fintype.card (T n) * p n r) :=
  fun n r adv hadv => succProbability_substitutionGame_le_of_subJointProb_le (hp n r adv hadv)

/-- Any Cartesian code with a pairwise-independent tag family satisfies `Game.SuccWithin`
adaptive substitution security with error `(Fintype.card (T n) : ℝ≥0)⁻¹` for every `msgDist`. -/
theorem succWithin_substitutionGame_of_isPairwiseIndependentHash {Resource : Type*}
    {S T K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n))
    (hhash : ∀ n, IsPairwiseIndependentHash (c n).tag)
    (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop) :
    Game.SuccWithin (substitutionGame c msgDist) Within
      (fun n _ => (Fintype.card (T n) : ℝ≥0)⁻¹) := by
  have hsub : Game.SuccWithin (substitutionGame c msgDist) Within
      (fun n _ => Fintype.card (T n) *
        ((Fintype.card (T n) : ℝ≥0)⁻¹ * (Fintype.card (T n) : ℝ≥0)⁻¹)) := by
    refine succWithin_substitutionGame_of_subJointProb_le c msgDist Within _ ?_
    intro n _ _ _ s t s' t' hne
    have hpre : {k : K n | (c n).toAuthCode.valid k (s, t) ∧
          (c n).toAuthCode.valid k (s', t')} =
        (fun k => ((c n).tag k s, (c n).tag k s')) ⁻¹' {(t, t')} := by
      ext k
      simp [(c n).valid_iff]
    have : Nonempty (T n) := ⟨t⟩
    rw [subJointProb, hpre, ← PMF.toOuterMeasure_map_apply,
      (hhash n).map_pair_eq_uniform hne.symm, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, Fintype.card_prod]
    have hcard : (Fintype.card (T n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.cast_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
      ← ENNReal.coe_inv (mul_ne_zero hcard hcard), mul_inv, ENNReal.coe_mul]
  intro n r adv hadv
  have hle := hsub n r adv hadv
  by_cases hT : Fintype.card (T n) = 0
  · simpa [hT] using hle
  · have hcard : (Fintype.card (T n) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hT
    simpa only [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] using hle

/-- Concrete `Game.SuccWithin` adaptive substitution bound `(Fintype.card (F n) : ℝ≥0)⁻¹` for
`affineAuthCode` and any message distribution `msgDist`. -/
theorem succWithin_substitutionGame_affineAuthCode {Resource : Type*} (F : ℕ → Type*)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    (msgDist : ∀ n, PMF (F n))
    (Within : ℕ → Resource → (∀ n, F n × F n → PMF (F n × F n)) → Prop) :
    Game.SuccWithin (substitutionGame (fun n => affineAuthCode (F n)) msgDist) Within
      (fun n _ => (Fintype.card (F n) : ℝ≥0)⁻¹) := by
  classical
  exact succWithin_substitutionGame_of_isPairwiseIndependentHash
    (fun n => affineAuthCode (F n)) (fun n => isPairwiseIndependentHash_affineAuthCode (F n))
    msgDist Within

private theorem cartesian_subJointProb_ge_of_exists {S T K : Type*}
    [Fintype K] [Nonempty K] [Nontrivial S] [Fintype T]
    (c : CartesianAuthCode S T K) (s : S) (t : T) :
    ∃ f : S × T, f.1 ≠ s ∧
      (Fintype.card T : ℝ≥0∞)⁻¹ * impProb c.toAuthCode (s, t) ≤
        subJointProb c.toAuthCode (s, t) f := by
  classical
  have : Nonempty T := ⟨c.tag (Classical.arbitrary K) s⟩
  obtain ⟨s', hs'⟩ := exists_ne s
  let A : Finset K := Finset.univ.filter fun k => c.tag k s = t
  have hsum : ∑ t' : T, (A.filter fun k => c.tag k s' = t').card = A.card :=
    (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  have hle_sum : ∑ _t' : T, A.card ≤
      ∑ t' : T, Fintype.card T * (A.filter fun k => c.tag k s' = t').card := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Finset.mul_sum, hsum]
  obtain ⟨t', _, ht'⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle_sum
  refine ⟨(s', t'), hs', ?_⟩
  have hset1 : Finset.univ.filter (fun k : K => k ∈ {k | c.toAuthCode.valid k (s, t)}) = A := by
    ext k
    simp [A, c.valid_iff]
  have hset2 : Finset.univ.filter (fun k : K => c.tag k s = t ∧ c.tag k s' = t') =
      A.filter fun k => c.tag k s' = t' := by
    ext k
    simp [A]
  have hA : impProb c.toAuthCode (s, t) =
      (A.card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    rw [impProb, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, hset1]
  have hsub : subJointProb c.toAuthCode (s, t) (s', t') =
      ((A.filter fun k => c.tag k s' = t').card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    rw [subJointProb_cartesian_eq]
    dsimp only
    rw [hset2]
  rw [hA, hsub, ← mul_assoc]
  gcongr
  have hT0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.inv_mul_le_iff hT0 (ENNReal.natCast_ne_top _)]
  exact_mod_cast ht'

/-- Adaptive substitution refutation: for any Cartesian code with `[Nontrivial (S n)]` and any
source distribution `msgDist`, if `Within` admits deterministic strategies at `(n, r₀)` and
`ε n r₀ < |T n|⁻¹`, then `Game.SuccWithin` fails. -/
theorem not_succWithin_substitutionGame_cartesian {Resource : Type*} {S T K : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (c : ∀ n, CartesianAuthCode (S n) (T n) (K n)) (msgDist : ∀ n, PMF (S n))
    (Within : ℕ → Resource → (∀ n, S n × T n → PMF (S n × T n)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} [Nontrivial (S n)] [Fintype (T n)]
    {r₀ : Resource}
    (hWithin : ∀ f : ∀ m, S m × T m → S m × T m, Within n r₀ (fun m p => PMF.pure (f m p)))
    (hε : ε n r₀ < (Fintype.card (T n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (substitutionGame c msgDist) Within ε := by
  classical
  let s₀ : S n := Classical.arbitrary (S n)
  have : Nonempty (T n) := ⟨(c n).tag (Classical.arbitrary (K n)) s₀⟩
  let fAtk : ∀ m, S m × T m → S m × T m := fun m p =>
    if hm : m = n then
      hm.symm ▸ Classical.choose
        (cartesian_subJointProb_ge_of_exists (c n) (hm ▸ p).1 (hm ▸ p).2)
    else p
  let adv : ∀ m, S m × T m → PMF (S m × T m) := fun m p => PMF.pure (fAtk m p)
  intro hsucc
  have hbound : Game.succProbability (substitutionGame c msgDist adv n) ≤ ε n r₀ :=
    hsucc n r₀ adv (hWithin fAtk)
  have hsuccGe : (Fintype.card (T n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (substitutionGame c msgDist adv n) := by
    rw [Game.le_succProbability_iff_le_apply_true,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
      substitutionGame, PMF.bind_apply]
    calc (Fintype.card (T n) : ℝ≥0∞)⁻¹
        = (∑' s : S n, (msgDist n) s) * (Fintype.card (T n) : ℝ≥0∞)⁻¹ := by
          rw [PMF.tsum_coe, one_mul]
      _ = ∑' s : S n, (msgDist n) s *
            ∑ t : T n, (Fintype.card (T n) : ℝ≥0∞)⁻¹ * impProb (c n).toAuthCode (s, t) := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun s => ?_
          rw [← Finset.mul_sum, (c n).sum_impProb s, mul_one]
      _ ≤ ∑' s : S n, (msgDist n) s *
            ((PMF.uniformOfFintype (K n)).bind fun k =>
              (adv n (s, (c n).tag k s)).bind fun forgery =>
                PMF.pure (@decide (forgery.1 ≠ s ∧ (c n).tag k forgery.1 = forgery.2)
                  (Classical.propDecidable _))) true := by
          refine tsum_le_tsum fun s => mul_le_mul_right ?_ _
          rw [substitutionGiven_apply_true (c n) (adv n) s]
          refine Finset.sum_le_sum fun t _ => ?_
          have hspec := Classical.choose_spec (cartesian_subJointProb_ge_of_exists (c n) s t)
          rw [tsum_eq_single (Classical.choose (cartesian_subJointProb_ge_of_exists (c n) s t))]
          · simpa only [adv, fAtk, dite_true, PMF.pure_apply, ite_true, one_mul, eq_true hspec.1,
              ↓reduceIte] using hspec.2
          · intro forgery hne
            simp only [adv, fAtk, dite_true, PMF.pure_apply, hne, ↓reduceIte, zero_mul]
  exact not_lt_of_ge (hsuccGe.trans hbound) hε

end Substitution

end Cslib.Crypto.Primitives.AuthCodes
