/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isolated-elements property and Chiesa-Gur 1-round private-coin distribution IP

This module formalizes the **isolated-elements property** `isolatedProperty n` on `Fin n` and the
1-round private-coin sample-access interactive proof `isolatedIP` of Chiesa and Gur
[ChiesaGur2018, Theorem 4 and Section 5.1, pp. 53:5, 53:8].

A distribution `p : PMF (Fin n)` belongs to `isolatedProperty n` when no two consecutive indices
lie in its support. Deleting the lighter element of each adjacent pair `(i, i + 1)` and moving the
removed probability mass onto an undeleted maximizer produces a distribution in
`isolatedProperty n` at total variation distance at most the adjacent overlap
`conflictMass p = ∑ i : Fin (n - 1), min (p i).toReal (p (i + 1)).toReal`
(`exists_mem_isolatedProperty_dist_le`, `farFrom_isolatedProperty_le_sum_min`).

In the 1-round private-coin protocol `isolatedIP n k`, the verifier draws `k` independent samples
`x : Fin k → Fin n` from `p` and `k` independent fair private coins `b : Fin k → Bool`, sends the
shifted tuple `y i = x i + b i` in `Fin (n + 1)` to the prover, and accepts iff the prover
recovers `b`:

* **Completeness (`isolatedIP_complete`)**: when `p ∈ isolatedProperty n`, the shifted coordinate
  `y i` uniquely identifies `b i`, so `isolatedHonestProver p k` is accepted with probability `1`.
* **Soundness (`isolatedIP_sound_conflictMass`, `isolatedIP_sound`)**: against every adaptive
  randomized prover strategy, acceptance probability is at most
  `(1 - conflictMass p / 2) ^ k ≤ (1 - ε / 2) ^ k`, yielding soundness at most `1 / 3` at sample
  complexity `k = ⌈3 / ε⌉₊` (`isolatedIP_isDistIP_one_third`).
* **Communication (`hasCommBound_isolatedRoundSpec`)**: the 1-round (`roundCount = 1`) transcript
  takes at most `k * (Nat.clog 2 (n + 1) + 1)` bits (`O((1 / ε) log (n + 1))`).

## Main definitions

* `Cslib.DistributionTesting.Interactive.isolatedProperty`: distributions on `Fin n` with no two
  consecutive support elements.
* `Cslib.DistributionTesting.Interactive.conflictMass`: adjacent-pair overlap mass
  `∑ i : Fin (n - 1), min (p i).toReal (p (i + 1)).toReal`.
* `Cslib.DistributionTesting.Interactive.shiftIndex`: random `{0, 1}` shift `Fin n → Bool →
  Fin (n + 1)`.
* `Cslib.DistributionTesting.Interactive.isolatedRoundSpec`, `isolatedIP`, `isolatedHonestBit`,
  `isolatedHonestProver`: the 1-round private-coin Chiesa-Gur protocol and its honest prover.

## Main results

* `Cslib.DistributionTesting.Interactive.conflictMass_eq_zero_iff`: `conflictMass p = 0` iff
  `p ∈ isolatedProperty n`.
* `Cslib.DistributionTesting.Interactive.exists_mem_isolatedProperty_dist_le`,
  `Cslib.DistributionTesting.Interactive.farFrom_isolatedProperty_le_sum_min`: sharp conflict-mass
  total variation bound from `isolatedProperty n`.
* `Cslib.DistributionTesting.Interactive.hasCommBound_isolatedRoundSpec`: explicit
  `k * (Nat.clog 2 (n + 1) + 1)`-bit communication bound.
* `Cslib.DistributionTesting.Interactive.isolatedIP_complete`: perfect completeness `1` for
  `isolatedHonestProver`.
* `Cslib.DistributionTesting.Interactive.isolatedIP_sound_conflictMass`,
  `Cslib.DistributionTesting.Interactive.isolatedIP_sound`: adaptive soundness
  `≤ (1 - conflictMass p / 2) ^ k ≤ (1 - ε / 2) ^ k` against all prover strategies.
* `Cslib.DistributionTesting.Interactive.isolatedIP_isDistIP`,
  `Cslib.DistributionTesting.Interactive.isolatedIP_isDistIP_one_third`: Chiesa-Gur Theorem 4
  item 1 (`O(1 / ε)` samples, `O((1 / ε) log (n + 1))` communication, completeness `1`,
  soundness `1 / 3`).

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Probability.PMF.Bind` (authors: Josha Dekker, Devon Tuma, Kexing Ying,
Karn Seth, Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ### The isolated-elements property and conflict-mass TV bound -/

/-- The **isolated-elements property** on `Fin n` [ChiesaGur2018, Section 5.1]: a distribution
`p : PMF (Fin n)` lies in `isolatedProperty n` iff no two consecutive indices are both in its
support. -/
@[expose] def isolatedProperty (n : ℕ) : Set (PMF (Fin n)) :=
  {p | ∀ (i : Fin n) (h : i.val + 1 < n), p i = 0 ∨ p ⟨i.val + 1, h⟩ = 0}

/-- Every point mass on `Fin n` is isolated. -/
theorem isolatedProperty_pure {n : ℕ} (a : Fin n) : PMF.pure a ∈ isolatedProperty n := by
  intro i h
  by_cases hi : i = a
  · right
    refine PMF.pure_apply_of_ne a _ fun heq => ?_
    have := congrArg Fin.val (heq.trans hi.symm)
    simp at this
  · left
    exact PMF.pure_apply_of_ne a i hi

/-- The total adjacent-pair overlap mass `∑ i : Fin (n - 1), min (p i).toReal (p (i + 1)).toReal`
measuring how far `p : PMF (Fin n)` can be from `isolatedProperty n`. -/
@[expose] noncomputable def conflictMass {n : ℕ} (p : PMF (Fin n)) : ℝ :=
  ∑ i : Fin (n - 1), min (p ⟨i.val, by omega⟩).toReal (p ⟨i.val + 1, by omega⟩).toReal

/-- `conflictMass p` is nonnegative. -/
theorem conflictMass_nonneg {n : ℕ} (p : PMF (Fin n)) : 0 ≤ conflictMass p :=
  Finset.sum_nonneg fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `conflictMass p` is at most `1`. -/
theorem conflictMass_le_one {n : ℕ} (p : PMF (Fin n)) : conflictMass p ≤ 1 := by
  let f : Fin (n - 1) ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  calc conflictMass p
      ≤ ∑ i : Fin (n - 1), (p (f i)).toReal :=
        Finset.sum_le_sum fun _ _ => min_le_left _ _
    _ = ∑ x ∈ Finset.univ.map f, (p x).toReal :=
        (Finset.sum_map Finset.univ f fun x => (p x).toReal).symm
    _ ≤ ∑ x : Fin n, (p x).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
    _ = 1 := sum_toReal p

scoped grind_pattern conflictMass_nonneg => conflictMass p
scoped grind_pattern conflictMass_le_one => conflictMass p

/-- A distribution has zero conflict mass iff it belongs to `isolatedProperty n`. -/
@[simp] theorem conflictMass_eq_zero_iff {n : ℕ} (p : PMF (Fin n)) :
    conflictMass p = 0 ↔ p ∈ isolatedProperty n := by
  rw [conflictMass, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  constructor
  · intro h i hi
    have h0 := h ⟨i.val, by omega⟩ (Finset.mem_univ _)
    simp only [min_eq_iff, ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top, or_false] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · intro hp i _
    have hi : i.val + 1 < n := by omega
    rcases hp ⟨i.val, by omega⟩ hi with h | h <;> simp [h]

/-- Select the lighter endpoint of adjacent pair `(i, i + 1)` (breaking ties toward `i`). -/
private noncomputable def lighterEndpoint {n : ℕ} (p : PMF (Fin n)) (i : Fin (n - 1)) : Fin n :=
  if p ⟨i.val, by omega⟩ ≤ p ⟨i.val + 1, by omega⟩ then ⟨i.val, by omega⟩
  else ⟨i.val + 1, by omega⟩

/-- The largest index maximizing `p` is never chosen by `lighterEndpoint`. -/
private theorem exists_notMem_image_lighterEndpoint {n : ℕ} (p : PMF (Fin n)) :
    ∃ m : Fin n, m ∉ Finset.univ.image (lighterEndpoint p) := by
  obtain ⟨x₀, _⟩ := p.support_nonempty
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_max_image Finset.univ (fun x : Fin n => p x) ⟨x₀, mem_univ _⟩
  let S : Finset (Fin n) := Finset.univ.filter fun x => p x = p a₀
  have hS : S.Nonempty := ⟨a₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let m : Fin n := S.max' hS
  have hm_eq : p m = p a₀ := (mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨m, fun hmem => ?_⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp hmem
  by_cases hle : p ⟨i.val, by omega⟩ ≤ p ⟨i.val + 1, by omega⟩
  · have hmi : m = ⟨i.val, by omega⟩ := by simpa [lighterEndpoint, hle] using hi.symm
    have heq : p ⟨i.val + 1, by omega⟩ = p a₀ :=
      le_antisymm (ha₀ _ (mem_univ _)) (hm_eq ▸ hmi ▸ hle)
    have hle' : (⟨i.val + 1, by omega⟩ : Fin n) ≤ m :=
      Finset.le_max' S _ (mem_filter.mpr ⟨mem_univ _, heq⟩)
    exact absurd (hmi ▸ hle') (by simp [Fin.le_def])
  · have hmi : m = ⟨i.val + 1, by omega⟩ := by simpa [lighterEndpoint, hle] using hi.symm
    exact hle (hmi ▸ hm_eq.symm ▸ ha₀ _ (mem_univ _))

/-- Zero out a subset `D : Finset (Fin n)` of masses and transfer its total mass to `m ∉ D`. -/
private noncomputable def redirectMass {n : ℕ} (p : PMF (Fin n)) (D : Finset (Fin n))
    (m : Fin n) (hm : m ∉ D) : PMF (Fin n) :=
  PMF.ofFintype (fun x => if x ∈ D then 0 else if x = m then p m + ∑ y ∈ D, p y else p x) <| by
    have hm_compl : m ∈ Dᶜ := mem_compl.mpr hm
    rw [← Finset.sum_add_sum_compl D, Finset.sum_eq_zero (fun x hx => ite_eq_left hx), zero_add,
      ← Finset.add_sum_erase _ _ hm_compl, ite_eq_right hm, ite_eq_left rfl]
    have hrest : ∑ x ∈ Dᶜ.erase m,
        (if x ∈ D then 0 else if x = m then p m + ∑ y ∈ D, p y else p x) =
        ∑ x ∈ Dᶜ.erase m, p x :=
      Finset.sum_congr rfl fun x hx => by
        rw [ite_eq_right (mem_compl.mp (mem_erase.mp hx).2), ite_eq_right (mem_erase.mp hx).1]
    rw [hrest, add_right_comm, Finset.add_sum_erase _ _ hm_compl, add_comm,
      Finset.sum_add_sum_compl]
    simpa only [tsum_fintype] using p.tsum_coe

/-- Moving the mass of `D` onto `m ∉ D` changes `p` by total variation distance `p(D)`. -/
private theorem dist_redirectMass {n : ℕ} (p : PMF (Fin n)) (D : Finset (Fin n))
    (m : Fin n) (hm : m ∉ D) :
    dist p (redirectMass p D m hm) = ∑ y ∈ D, (p y).toReal := by
  have hm_compl : m ∈ Dᶜ := mem_compl.mpr hm
  rw [dist_eq, ← Finset.sum_add_sum_compl D]
  have hD : ∑ x ∈ D, |(p x).toReal - (redirectMass p D m hm x).toReal| =
      ∑ y ∈ D, (p y).toReal :=
    Finset.sum_congr rfl fun x hx => by
      simp [redirectMass, hx, abs_of_nonneg ENNReal.toReal_nonneg]
  have hDc : ∑ x ∈ Dᶜ, |(p x).toReal - (redirectMass p D m hm x).toReal| =
      ∑ y ∈ D, (p y).toReal := by
    rw [← Finset.add_sum_erase _ _ hm_compl]
    have hqm : (redirectMass p D m hm m).toReal = (p m).toReal + ∑ y ∈ D, (p y).toReal := by
      simp only [redirectMass, PMF.ofFintype_apply, ite_eq_right hm, ↓reduceIte]
      ennreal_to_real
    have hrest : ∑ x ∈ Dᶜ.erase m, |(p x).toReal - (redirectMass p D m hm x).toReal| = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp [redirectMass, (mem_erase.mp hx).1, mem_compl.mp (mem_erase.mp hx).2]
    rw [hqm, hrest, add_zero, sub_add_cancel_left, abs_neg,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)]
  rw [hD, hDc]
  ring

/-- **Sharp conflict-mass approximation**: every distribution `p : PMF (Fin n)` lies within total
variation distance `conflictMass p` of an isolated distribution in `isolatedProperty n`. -/
theorem exists_mem_isolatedProperty_dist_le {n : ℕ} (p : PMF (Fin n)) :
    ∃ q ∈ isolatedProperty n, dist p q ≤ conflictMass p := by
  let D : Finset (Fin n) := Finset.univ.image (lighterEndpoint p)
  obtain ⟨m, hm⟩ := exists_notMem_image_lighterEndpoint p
  have hmD : m ∉ D := hm
  refine ⟨redirectMass p D m hmD, ?_, (dist_redirectMass p D m hmD).le.trans ?_⟩
  · intro i hi
    let j : Fin (n - 1) := ⟨i.val, by omega⟩
    have hjD : lighterEndpoint p j ∈ D := mem_image_of_mem _ (mem_univ j)
    by_cases hle : p ⟨j.val, by omega⟩ ≤ p ⟨j.val + 1, by omega⟩
    · left
      have heq : lighterEndpoint p j = i := Fin.ext (by simp [lighterEndpoint, hle, j])
      simp [redirectMass, heq ▸ hjD]
    · right
      have heq : lighterEndpoint p j = ⟨i.val + 1, hi⟩ :=
        Fin.ext (by simp [lighterEndpoint, hle, j])
      simp [redirectMass, heq ▸ hjD]
  · calc ∑ a ∈ D, (p a).toReal
        ≤ ∑ a ∈ D, ∑ i ∈ Finset.univ.filter (lighterEndpoint p · = a),
            (p (lighterEndpoint p i)).toReal := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp ha
          exact Finset.single_le_sum (f := fun i => (p (lighterEndpoint p i)).toReal)
            (fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩)
      _ = ∑ i : Fin (n - 1), (p (lighterEndpoint p i)).toReal :=
          Finset.sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem _ (mem_univ i)) _
      _ = conflictMass p := Finset.sum_congr rfl fun i _ => by
          by_cases hle : p ⟨i.val, by omega⟩ ≤ p ⟨i.val + 1, by omega⟩
          · simp only [lighterEndpoint, hle, ↓reduceIte]
            exact (min_eq_left (ENNReal.toReal_mono (p.apply_ne_top _) hle)).symm
          · simp only [lighterEndpoint, hle, ↓reduceIte]
            exact (min_eq_right (ENNReal.toReal_mono (p.apply_ne_top _) (le_of_not_ge hle))).symm

/-- **Conflict-mass TV lower bound**: if `p : PMF (Fin n)` is `ε`-far from `isolatedProperty n`,
then `ε ≤ conflictMass p = ∑ i : Fin (n - 1), min (p i).toReal (p (i + 1)).toReal`. -/
theorem farFrom_isolatedProperty_le_sum_min {n : ℕ} {p : PMF (Fin n)} {ε : ℝ}
    (hfar : FarFrom p (isolatedProperty n) ε) : ε ≤ conflictMass p := by
  obtain ⟨q, hq, hdist⟩ := exists_mem_isolatedProperty_dist_le p
  exact (hfar q hq).trans hdist

/-! ### The Chiesa-Gur 1-round private-coin protocol -/

/-- Shift a domain index `x : Fin n` by a Boolean offset `b : Bool` into `Fin (n + 1)`. -/
@[expose] def shiftIndex {n : ℕ} (x : Fin n) (b : Bool) : Fin (n + 1) :=
  ⟨x.val + b.toNat, by cases b <;> simp⟩

/-- The underlying value of `shiftIndex x b` is `x.val + b.toNat`. -/
@[simp, scoped grind =] theorem shiftIndex_val {n : ℕ} (x : Fin n) (b : Bool) :
    (shiftIndex x b).val = x.val + b.toNat := rfl

/-- Shifting by `false` embeds `x : Fin n` via `Fin.castSucc`. -/
@[simp, scoped grind =] theorem shiftIndex_false {n : ℕ} (x : Fin n) :
    shiftIndex x false = x.castSucc :=
  Fin.ext (by simp)

/-- Shifting by `true` shifts `x : Fin n` up via `Fin.succ`. -/
@[simp, scoped grind =] theorem shiftIndex_true {n : ℕ} (x : Fin n) :
    shiftIndex x true = x.succ :=
  Fin.ext (by simp)

/-- The 1-round (2-message) round specification of the Chiesa-Gur isolated-elements protocol:
the verifier sends `k` shifted indices in `Fin (n + 1)` and the prover replies with `k` bits. -/
abbrev isolatedRoundSpec (n k : ℕ) : RoundSpec :=
  [.verifier (Fin k → Fin (n + 1)), .prover (Fin k → Bool)]

/-- Explicit communication bound for `isolatedRoundSpec n k`: at most
`k * (Nat.clog 2 (n + 1) + 1)` bits. -/
theorem hasCommBound_isolatedRoundSpec (n k : ℕ) :
    HasCommBound (isolatedRoundSpec n k) (k * (Nat.clog 2 (n + 1) + 1)) := by
  have h1 : Nat.card (Fin k → Fin (n + 1)) ≤ 2 ^ (k * Nat.clog 2 (n + 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two (n + 1)) k
  have h2 : Nat.card (Fin k → Bool) ≤ 2 ^ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcomb := (hasCommBound_nil.cons (t := .prover (Fin k → Bool)) inferInstance h2).cons
    (t := .verifier (Fin k → Fin (n + 1))) inferInstance h1
  simpa only [Nat.add_zero, Nat.mul_add, Nat.mul_one] using hcomb

/-- **Chiesa-Gur 1-round private-coin distribution IP for `isolatedProperty n`**
[ChiesaGur2018, Section 5.1, p. 53:8]: draw `k` i.i.d. samples `x` from `p` and `k` independent
fair private coins `b`, send the shifted tuple `i ↦ shiftIndex (x i) (b i)`, and accept iff the
prover recovers `b`. -/
@[expose] noncomputable def isolatedIP (n k : ℕ) :
    DistVerifier.{0, 0} (Fin n) (isolatedRoundSpec n k) where
  samples := k
  Coins := Fin k → Bool
  coins := uniformOfFintype (Fin k → Bool)
  strategy x b := (fun i => shiftIndex (x i) (b i), fun _ => ())
  decide _ b τ := match τ with | (_, (reply, ())) => Decidable.decide (reply = b)

/-- Honest single-coordinate bit recovery for `isolatedIP`: return `false` when `y` lies in the
support of `p`, and `true` otherwise. -/
@[expose] noncomputable def isolatedHonestBit {n : ℕ} (p : PMF (Fin n)) (y : Fin (n + 1)) :
    Bool :=
  if h : y.val < n then Decidable.decide (p ⟨y.val, h⟩ = 0) else true

/-- On any isolated distribution `p ∈ isolatedProperty n`, `isolatedHonestBit p` recovers the exact
private shift bit `b` for every support element `x ∈ p.support`. -/
@[scoped grind =] theorem isolatedHonestBit_shiftIndex {n : ℕ} {p : PMF (Fin n)}
    (hp : p ∈ isolatedProperty n) {x : Fin n} (hx : x ∈ p.support) (b : Bool) :
    isolatedHonestBit p (shiftIndex x b) = b := by
  have hx0 : p x ≠ 0 := (PMF.mem_support_iff p x).mp hx
  cases b with
  | false =>
    simp only [isolatedHonestBit, shiftIndex_val, Bool.toNat_false, add_zero, x.isLt, ↓reduceDIte,
      Fin.eta, decide_eq_false_iff_not]
    exact hx0
  | true =>
    by_cases hlt : x.val + 1 < n
    · have h0 : p ⟨x.val + 1, hlt⟩ = 0 := (hp x hlt).resolve_left hx0
      simp [isolatedHonestBit, hlt, h0]
    · simp [isolatedHonestBit, hlt]

/-- Honest deterministic prover strategy for `isolatedIP` on distribution `p`. -/
@[expose] noncomputable def isolatedHonestProver {n : ℕ} (p : PMF (Fin n)) (k : ℕ) :
    ProverStrategy (isolatedRoundSpec n k) :=
  fun y => PMF.pure (PMF.pure (fun i => isolatedHonestBit p (y i), ()))

/-- Collapse any randomized strategy on `isolatedRoundSpec n k` to its per-message reply law. -/
private noncomputable def proverReply {n k : ℕ} (P : ProverStrategy (isolatedRoundSpec n k))
    (y : Fin k → Fin (n + 1)) : PMF (Fin k → Bool) :=
  (P y).bind fun P' => P'.map Prod.fst

/-- On a fixed shifted query `y`, the acceptance probability of `isolatedIP` equals the reply
probability `proverReply P y b`. -/
private theorem isolatedIP_runInteraction_reply {n k : ℕ}
    (P : ProverStrategy (isolatedRoundSpec n k)) (y : Fin k → Fin (n + 1)) (b : Fin k → Bool) :
    ((runInteraction (isolatedRoundSpec n k) P (y, fun _ => ())).map
      (fun τ => match τ with | (_, (reply, ())) => Decidable.decide (reply = b)) true) =
      proverReply P y b := by
  dsimp only [isolatedRoundSpec, proverReply]
  rw [runInteraction_cons_verifier, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun P' => congrArg (P y P' * ·) ?_
  rw [PMF.map_comp, runInteraction_cons_prover, PMF.map_bind, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun q => ?_
  rcases q with ⟨m, u⟩
  dsimp only
  rw [runInteraction_nil, PMF.pure_map, PMF.pure_map, PMF.pure_apply]
  by_cases h : m = b
  · rw [ite_eq_left h.symm, ite_eq_left (by simp [h]), mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right (by simp [h]), mul_zero]

/-- **Perfect completeness of `isolatedIP`**: for every `p ∈ isolatedProperty n`, the honest
prover `isolatedHonestProver p k` is accepted with probability `1`. -/
theorem isolatedIP_complete {n k : ℕ} {p : PMF (Fin n)} (hp : p ∈ isolatedProperty n) :
    (isolatedIP n k).acceptProb p (isolatedHonestProver p k) = 1 := by
  rw [DistVerifier.acceptProb_eq_bind]
  dsimp only [isolatedIP]
  have h1 : (iid p k).bind (fun x => (uniformOfFintype (Fin k → Bool)).bind fun b =>
      (runInteraction (isolatedRoundSpec n k) (isolatedHonestProver p k)
        (fun i => shiftIndex (x i) (b i), fun _ => ())).map
        fun τ => match τ with | (_, (reply, ())) => Decidable.decide (reply = b)) true = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    refine le_bind_apply_on_support (iid p k) fun x hx => ?_
    have hxi : ∀ i, x i ∈ p.support := (mem_support_iid_iff p x).mp hx
    refine le_bind_apply_on_support (uniformOfFintype (Fin k → Bool)) fun b _ => ?_
    rw [isolatedIP_runInteraction_reply]
    have hrec : (fun i => isolatedHonestBit p (shiftIndex (x i) (b i))) = b :=
      funext fun i => isolatedHonestBit_shiftIndex hp (hxi i) (b i)
    simp [proverReply, isolatedHonestProver, hrec]
  rw [h1, ENNReal.toReal_one]

/-! ### Exact single-coordinate posterior analysis and adaptive soundness -/

/-- Joint probability mass of observing shifted index `z : Fin (n + 1)` with private bit `b`. -/
private noncomputable def preShiftProb {n : ℕ} (p : PMF (Fin n)) (z : Fin (n + 1)) (b : Bool) :
    ℝ :=
  ∑ x : Fin n, if shiftIndex x b = z then (p x).toReal / 2 else 0

private theorem preShiftProb_nonneg {n : ℕ} (p : PMF (Fin n)) (z : Fin (n + 1)) (b : Bool) :
    0 ≤ preShiftProb p z b :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

private theorem preShiftProb_false_castSucc {n : ℕ} (p : PMF (Fin n)) (a : Fin n) :
    preShiftProb p a.castSucc false = (p a).toReal / 2 := by
  simp only [preShiftProb, shiftIndex_false, Fin.castSucc_inj]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

private theorem preShiftProb_false_last {n : ℕ} (p : PMF (Fin n)) :
    preShiftProb p (Fin.last n) false = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [shiftIndex_false, ite_eq_right (Fin.castSucc_lt_last x).ne]

private theorem preShiftProb_true_zero {n : ℕ} (p : PMF (Fin n)) :
    preShiftProb p 0 true = 0 :=
  Finset.sum_eq_zero fun x _ => by rw [shiftIndex_true, ite_eq_right (Fin.succ_ne_zero x)]

private theorem preShiftProb_true_succ {n : ℕ} (p : PMF (Fin n)) (a : Fin n) :
    preShiftProb p a.succ true = (p a).toReal / 2 := by
  simp only [preShiftProb, shiftIndex_true, Fin.succ_inj]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

private theorem sum_preShiftProb {n : ℕ} (p : PMF (Fin n)) (b : Bool) :
    ∑ z : Fin (n + 1), preShiftProb p z b = 1 / 2 := by
  unfold preShiftProb
  rw [Finset.sum_comm]
  calc ∑ x : Fin n, ∑ z : Fin (n + 1), (if shiftIndex x b = z then (p x).toReal / 2 else 0)
      = ∑ x : Fin n, (p x).toReal / 2 := Finset.sum_congr rfl fun _ _ => by simp
    _ = (∑ x : Fin n, (p x).toReal) / 2 := (Finset.sum_div _ _ _).symm
    _ = 1 / 2 := by rw [sum_toReal]

private theorem sum_min_preShiftProb {n : ℕ} (p : PMF (Fin n)) :
    ∑ z : Fin (n + 1), min (preShiftProb p z false) (preShiftProb p z true) =
      conflictMass p / 2 := by
  cases n with
  | zero =>
    obtain ⟨a, _⟩ := p.support_nonempty
    exact a.elim0
  | succ m =>
    rw [Fin.sum_univ_succ, preShiftProb_true_zero,
      min_eq_right (preShiftProb_nonneg p 0 false), zero_add, Fin.sum_univ_castSucc,
      Fin.succ_last, preShiftProb_false_last,
      min_eq_left (preShiftProb_nonneg p (Fin.last (m + 1)) true), add_zero, conflictMass,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [hcast, preShiftProb_false_castSucc, ← hcast, preShiftProb_true_succ, min_comm,
      min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    rfl

private theorem sum_max_preShiftProb {n : ℕ} (p : PMF (Fin n)) :
    ∑ z : Fin (n + 1), max (preShiftProb p z false) (preShiftProb p z true) =
      1 - conflictMass p / 2 := by
  have hpoint (z : Fin (n + 1)) :
      max (preShiftProb p z false) (preShiftProb p z true) =
        preShiftProb p z false + preShiftProb p z true -
          min (preShiftProb p z false) (preShiftProb p z true) := by
    linarith [max_add_min (preShiftProb p z false) (preShiftProb p z true)]
  simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_preShiftProb,
    sum_min_preShiftProb]
  ring

/-- Acceptance probability of `isolatedIP n k` against any prover strategy `P`, grouped by
verifier message `y` and private coin vector `b`. -/
private theorem isolatedIP_acceptProb_eq_sum {n k : ℕ} (p : PMF (Fin n))
    (P : ProverStrategy (isolatedRoundSpec n k)) :
    (isolatedIP n k).acceptProb p P =
      ∑ y : Fin k → Fin (n + 1), ∑ b : Fin k → Bool,
        (∏ i : Fin k, preShiftProb p (y i) (b i)) * (proverReply P y b).toReal := by
  have hexp :
      (isolatedIP n k).acceptProb p P =
        ∑ b : Fin k → Bool, ∑ x : Fin k → Fin n,
          (∏ i : Fin k, (p (x i)).toReal / 2) *
            (proverReply P (fun i => shiftIndex (x i) (b i)) b).toReal := by
    rw [DistVerifier.acceptProb_eq_bind]
    dsimp only [isolatedIP]
    rw [bind_apply_toReal]
    simp_rw [bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
    rw [isolatedIP_runInteraction_reply, iid_apply, uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    ennreal_to_real
    rw [← mul_assoc, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, div_eq_mul_inv]
  rw [hexp]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib (y : Fin k → Fin (n + 1)) :
      (∏ i : Fin k, preShiftProb p (y i) (b i)) =
        ∑ x : Fin k → Fin n, if (fun i => shiftIndex (x i) (b i)) = y then
          ∏ i : Fin k, (p (x i)).toReal / 2 else 0 := by
    rw [show (∏ i : Fin k, preShiftProb p (y i) (b i)) = ∑ x : Fin k → Fin n,
        ∏ i : Fin k, (if shiftIndex (x i) (b i) = y i then (p (x i)).toReal / 2 else 0) from
      Fintype.prod_sum _]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : (fun i => shiftIndex (x i) (b i)) = y
    · rw [ite_eq_left hxy]
      exact Finset.prod_congr rfl fun i _ => ite_eq_left (congrFun hxy i)
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
      rw [ite_eq_right hxy]
      exact Finset.prod_eq_zero
        (f := fun i => if shiftIndex (x i) (b i) = y i then (p (x i)).toReal / 2 else 0)
        (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hfib, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Sharp adaptive soundness of `isolatedIP`**: against every adaptive randomized prover strategy,
`isolatedIP n k` accepts `p` with probability at most `(1 - conflictMass p / 2) ^ k`. -/
theorem isolatedIP_sound_conflictMass {n k : ℕ} (p : PMF (Fin n))
    (P_adv : ProverStrategy (isolatedRoundSpec n k)) :
    (isolatedIP n k).acceptProb p P_adv ≤ (1 - conflictMass p / 2) ^ k := by
  let m : Fin (n + 1) → ℝ := fun z => max (preShiftProb p z false) (preShiftProb p z true)
  have hm_ge (z : Fin (n + 1)) (b : Bool) : preShiftProb p z b ≤ m z := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [isolatedIP_acceptProb_eq_sum]
  calc ∑ y : Fin k → Fin (n + 1), ∑ b : Fin k → Bool,
          (∏ i : Fin k, preShiftProb p (y i) (b i)) * (proverReply P_adv y b).toReal
      ≤ ∑ y : Fin k → Fin (n + 1), ∑ b : Fin k → Bool,
          (∏ i : Fin k, m (y i)) * (proverReply P_adv y b).toReal := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
        exact Finset.prod_le_prod₀ (fun i _ => preShiftProb_nonneg p (y i) (b i))
          (fun i _ => hm_ge (y i) (b i))
    _ = ∑ y : Fin k → Fin (n + 1), ∏ i : Fin k, m (y i) :=
        Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, sum_toReal, mul_one]
    _ = ∏ _ : Fin k, ∑ z : Fin (n + 1), m z := (Fintype.prod_sum fun _ z => m z).symm
    _ = (1 - conflictMass p / 2) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_max_preShiftProb]

/-- **Adaptive soundness of `isolatedIP` under `FarFrom`**: every distribution `ε`-far from
`isolatedProperty n` is accepted with probability at most `(1 - ε / 2) ^ k` against every prover
strategy. -/
theorem isolatedIP_sound {n k : ℕ} {p : PMF (Fin n)} {ε : ℝ}
    (hfar : FarFrom p (isolatedProperty n) ε) (P_adv : ProverStrategy (isolatedRoundSpec n k)) :
    (isolatedIP n k).acceptProb p P_adv ≤ (1 - ε / 2) ^ k := by
  have hcm := farFrom_isolatedProperty_le_sum_min hfar
  have hnonneg : 0 ≤ 1 - conflictMass p / 2 := by linarith [conflictMass_le_one p]
  exact (isolatedIP_sound_conflictMass p P_adv).trans
    (pow_le_pow_left₀ hnonneg (by linarith) k)

/-- `isolatedIP n k` is a distribution IP for `isolatedProperty n` with completeness `1` and
adaptive soundness `(1 - ε / 2) ^ k`. -/
theorem isolatedIP_isDistIP (n k : ℕ) (ε : ℝ) :
    IsDistIP (isolatedIP n k) (isolatedProperty n) ε 1 ((1 - ε / 2) ^ k) where
  complete p hp := ⟨isolatedHonestProver p k, (isolatedIP_complete hp).ge⟩
  sound _ hfar P_adv := isolatedIP_sound hfar P_adv

private theorem exp_neg_three_halves_le_one_third : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 3 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have hsq : (3 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
    have hpow : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      norm_num
    rw [hpow]
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    linarith [show (3 : ℝ) ^ 2 ≤ (2.7 : ℝ) ^ 3 by norm_num]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

/-- **Chiesa-Gur Theorem 4, item 1** [ChiesaGur2018, p. 53:5 and Section 5.1, p. 53:8]: for every
`n` and `ε > 0`, `isolatedIP n ⌈3 / ε⌉₊` is a 1-round private-coin distribution IP for
`isolatedProperty n` with `⌈3 / ε⌉₊` samples, at most `⌈3 / ε⌉₊ * (Nat.clog 2 (n + 1) + 1)` bits
of communication (`hasCommBound_isolatedRoundSpec`), perfect completeness `1`, and adaptive
soundness at most `1 / 3`. -/
theorem isolatedIP_isDistIP_one_third (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsDistIP (isolatedIP n ⌈3 / ε⌉₊) (isolatedProperty n) ε 1 (1 / 3) where
  complete p hp := ⟨isolatedHonestProver p ⌈3 / ε⌉₊, (isolatedIP_complete hp).ge⟩
  sound p hfar P_adv := by
    have hcm := farFrom_isolatedProperty_le_sum_min hfar
    have hε1 : ε ≤ 1 := hcm.trans (conflictMass_le_one p)
    have hceil : 3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil (3 / ε)
    have hmul : (3 / 2 : ℝ) ≤ (⌈3 / ε⌉₊ : ℝ) * (ε / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hceil (by positivity : (0 : ℝ) ≤ ε / 2)
      have h2 : (3 / ε) * (ε / 2) = 3 / 2 := by field_simp [hε.ne']
      linarith
    exact (isolatedIP_sound hfar P_adv).trans
      ((Real.one_sub_pow_le_exp (by linarith) hmul).trans exp_neg_three_halves_le_one_third)

/-! ### Concrete witnesses on `Fin 4` -/

/-- Concrete witness on `Fin 4`: the uniform distribution on `{0, 2}` is isolated with zero
conflict mass and acceptance probability `1`, whereas the uniform distribution on `{0, 1}` is
`(1 / 2)`-far from `isolatedProperty 4`, has conflict mass `1 / 2`, and is accepted by
`isolatedIP 4 1` with probability at most `3 / 4` against every cheating prover. -/
private example :
    ∃ p_iso p_bad : PMF (Fin 4),
      p_iso ∈ isolatedProperty 4 ∧
      conflictMass p_iso = 0 ∧
      FarFrom p_bad (isolatedProperty 4) (1 / 2) ∧
      conflictMass p_bad = 1 / 2 ∧
      (isolatedIP 4 1).acceptProb p_iso (isolatedHonestProver p_iso 1) = 1 ∧
      ∀ P_adv : ProverStrategy (isolatedRoundSpec 4 1),
        (isolatedIP 4 1).acceptProb p_bad P_adv ≤ 3 / 4 := by
  let p_iso : PMF (Fin 4) := PMF.ofFintype
    (fun i : Fin 4 => if i.val = 0 ∨ i.val = 2 then (2 : ℝ≥0∞)⁻¹ else 0) (by
      rw [Fin.sum_univ_four]
      simp [ENNReal.inv_two_add_inv_two])
  let p_bad : PMF (Fin 4) := PMF.ofFintype
    (fun i : Fin 4 => if i.val = 0 ∨ i.val = 1 then (2 : ℝ≥0∞)⁻¹ else 0) (by
      rw [Fin.sum_univ_four]
      simp [ENNReal.inv_two_add_inv_two])
  have hiso : p_iso ∈ isolatedProperty 4 := by
    intro i hi
    fin_cases i <;> simp [p_iso] at hi ⊢
  have hbad_far : FarFrom p_bad (isolatedProperty 4) (1 / 2) := by
    intro q hq
    have hpt (a : Fin 4) (hp : (p_bad a).toReal = 1 / 2) (hq0 : q a = 0) :
        1 / 2 ≤ dist p_bad q := by
      have h := abs_sum_sub_le_dist_finset p_bad q {a}
      rw [Finset.sum_singleton, hp, hq0, ENNReal.toReal_zero, sub_zero,
        abs_of_nonneg (by norm_num)] at h
      exact h
    rcases hq 0 (by decide) with h0 | h1
    · exact hpt 0 (by simp [p_bad]) h0
    · exact hpt 1 (by simp [p_bad]) h1
  have hcm_bad : conflictMass p_bad = 1 / 2 := by
    simp [conflictMass, Fin.sum_univ_three, p_bad]
  refine ⟨p_iso, p_bad, hiso, (conflictMass_eq_zero_iff p_iso).mpr hiso, hbad_far, hcm_bad,
    isolatedIP_complete hiso, fun P_adv => ?_⟩
  simpa only [pow_one, show (1 - (1 / 2 : ℝ) / 2) = 3 / 4 by norm_num] using
    isolatedIP_sound hbad_far P_adv

/-- Concrete round-count and communication evaluation on `Fin 4` with `6` samples. -/
private example :
    roundCount (isolatedRoundSpec 4 6) = 1 ∧
      HasCommBound (isolatedRoundSpec 4 6) 24 := by
  refine ⟨by simp [isolatedRoundSpec], ?_⟩
  have hc : Nat.clog 2 5 = 3 := by decide
  simpa only [hc] using hasCommBound_isolatedRoundSpec 4 6

end Cslib.DistributionTesting.Interactive
