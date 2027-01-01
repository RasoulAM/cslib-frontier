/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.IsolatedElements
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.ZK
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Mix
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete zero-knowledge protocols and HVZK-vs-malicious-ZK separations over samplers

This module instantiates the zero-knowledge-over-samplers framework of `ZK.lean` with four
concrete non-trivial protocol theorems:

1. **Perfect HVZK of the Chiesa-Gur isolated-elements IP (`isolatedIP_isPerfectHVZK`)**: the
   1-round private-coin protocol `isolatedIP n k` of [ChiesaGur2018, Section 5.1] is perfectly
   honest-verifier zero knowledge on `isolatedProperty n` with simulator sample budget `qSim = k`
   (zero extra samples beyond the verifier's own draws; `k = ⌈3 / ε⌉₊ = O(1 / ε)` at soundness
   `1 / 3`).
2. **Unconditional Perfect HVZK vs. Malicious-Verifier Statistical ZK separation
   (`isolatedIP_not_maliciousZK_of_small_qSim`, `isolatedIP_not_maliciousZK`,
   `isolatedIP_hvzk_not_maliciousZK`)**: for `3 ≤ n` and `0 < k`, a 0-sample malicious verifier
   `isolatedProbeVerifier` probing a fixed domain point `j` distinguishes two isolated
   distributions (`pure 0` vs. a small mixture on `{0, 2}`) whose `qSim`-sample laws are
   statistically close. On the `η`-mass-floored sub-property `isolatedPropertyWithFloor n η`,
   malicious statistical ZK fails whenever `(qSim 0 : ℝ) * η + 2 * δ < 1`; on the full
   `isolatedProperty n`, it fails for every sample budget `qSim : ℕ → ℕ` and every `δ < 1 / 2`.
3. **Non-singleton sample-based protocol realizing `IsPerfectMaliciousZK`
   (`heavyAtomVerifier_complete`, `heavyAtomVerifier_sound`, `heavyAtomVerifier_isDistIPWith`,
   `heavyAtomIP_two_thirds_and_maliciousZK`)**: for
   the non-singleton heavy-atom property `heavyAtomProperty α τ`, a genuine `2 * rP`-sample prover
   `heavyAtomSampleProver` (selecting the strict majority atom from its draws) paired with
   `heavyAtomVerifier` achieves prover-pinned completeness and soundness while realizing
   `IsPerfectMaliciousZK` with `qSim qV = qV + 2 * rP`.
4. **Non-zero-error statistical HVZK distinct from perfect HVZK
   (`rareLeakVerifier_isDistIPWith`, `rareLeakVerifier_isStatisticalHVZK`,
   `rareLeakVerifier_not_perfectHVZK`)**: `rareLeakVerifier r m` is a prover-pinned distribution IP
   for `lowTrueProperty (1 / 4)` whose honest prover reveals whether `p = PMF.pure false` only on
   the all-`true` `m`-bit challenge. Applying `Cslib.Probability.CloseTo.of_le_off_event`
   establishes statistical HVZK with explicit exponentially small error `(2 : ℝ≥0∞)⁻¹ ^ m > 0` at
   `qSim = 2 * r`, whereas exact (`IsPerfectHVZK`) simulation is impossible at every sample budget
   `qSim`.

## Main definitions

* `Cslib.DistributionTesting.Interactive.isolatedHVZKSim`: exact `k`-sample honest-verifier
  simulator for `isolatedIP n k`.
* `Cslib.DistributionTesting.Interactive.isolatedProbeVerifier`: 0-sample malicious verifier
  probing a fixed domain index `j : Fin n` against `isolatedHonestProver`.
* `Cslib.DistributionTesting.Interactive.isolatedPropertyWithFloor`: isolated distributions whose
  nonzero point masses are at least `η`.
* `Cslib.DistributionTesting.Interactive.heavyAtomProperty`, `strictMajorityAtom`,
  `heavyAtomSampleProver`, `heavyAtomVerifier`: non-singleton heavy-atom property and
  sample-based interactive proof.
* `Cslib.DistributionTesting.Interactive.lowTrueProperty`, `rareLeakRoundSpec`,
  `rareLeakVerifier`, `rareLeakBit`, `rareLeakHonestProver`, `rareLeakSim`: protocol exhibiting
  exponentially small non-zero statistical HVZK error without perfect HVZK.

## Main results

* `Cslib.DistributionTesting.Interactive.isolatedIP_isPerfectHVZK`,
  `isolatedIP_isDistIP_and_isPerfectHVZK`: Chiesa-Gur `isolatedIP` is Perfect HVZK with `qSim = k`
  (`O(1 / ε)`).
* `Cslib.DistributionTesting.Interactive.isolatedIP_not_maliciousZK_of_small_qSim`,
  `isolatedIP_not_maliciousZK`, `isolatedIP_hvzk_not_maliciousZK`: unconditional separation
  between Perfect HVZK and Malicious-Verifier Statistical ZK.
* `Cslib.DistributionTesting.Interactive.heavyAtomProperty_nontrivial`,
  `farFrom_heavyAtomProperty_le`, `heavyAtomVerifier_complete`, `heavyAtomVerifier_sound`,
  `heavyAtomVerifier_isDistIPWith`, `heavyAtomIP_two_thirds_and_maliciousZK`: non-singleton
  prover-pinned interactive proof with genuine `SampleBasedProver` realizing `IsPerfectMaliciousZK`
  at budget `qV + qP`.
* `Cslib.DistributionTesting.Interactive.rareLeakVerifier_complete`,
  `rareLeakVerifier_sound`, `rareLeakVerifier_isDistIPWith`, `rareLeakVerifier_isStatisticalHVZK`,
  `rareLeakVerifier_not_perfectHVZK`: statistical HVZK with explicit exponentially small error
  `(2 : ℝ≥0∞)⁻¹ ^ m > 0` via `CloseTo.of_le_off_event`, strictly separated from `IsPerfectHVZK`.

## References

* [I. Berman, R. D. Rothblum, V. Vaikuntanathan, *Zero-Knowledge Proofs of Proximity*, ITCS 2018,
  LIPIcs Vol. 94, Art. 19, pp. 19:1-19:20][BermanRothblumVaikuntanathan2018].
* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14][ChiesaGur2018].

Reuses `CslibFrontier.Probability.PMF.Bind` and `CslibFrontier.Probability.PMF.Mix` (authors:
Josha Dekker, Devon Tuma, Kexing Ying, Karn Seth, Matthew Doty, Vinicius de Padua,
Pierre Tholoniat, Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal NNReal unitInterval

universe v w

/-! ### 1. Perfect HVZK of the Chiesa-Gur isolated-elements IP -/

/-- Exact `k`-sample honest-verifier simulator for `isolatedIP n k`: draws `k` fair private coins
`b`, computes the shifted tuple `i ↦ shiftIndex (x i) (b i)`, and outputs the view with reply
`b`. -/
@[expose] noncomputable def isolatedHVZKSim (n k : ℕ) :
    SampleSimulator (Fin n) (DistView (Fin n) (isolatedRoundSpec n k) (Fin k → Bool) k) where
  qSim := k
  sim x := (uniformOfFintype (Fin k → Bool)).map fun b =>
    ⟨x, b, (fun i => shiftIndex (x i) (b i), (b, ()))⟩

/-- `isolatedHVZKSim n k` uses exactly `k` samples (zero extra samples beyond `isolatedIP n k`). -/
@[simp, scoped grind =] theorem qSim_isolatedHVZKSim (n k : ℕ) :
    (isolatedHVZKSim n k).qSim = k := rfl

/-- On any `p ∈ isolatedProperty n`, `isolatedHVZKSim n k` reproduces the honest view of
`isolatedIP n k` identically. -/
theorem isolatedIP_view_eq_sim {n k : ℕ} {p : PMF (Fin n)} (hp : p ∈ isolatedProperty n) :
    (isolatedIP n k).view p (isolatedHonestProver p k) = (isolatedHVZKSim n k).run p := by
  dsimp only [DistVerifier.view, isolatedIP, SampleSimulator.run, isolatedHVZKSim]
  refine bind_congr_on_support (iid p k) _ _ fun x hx => ?_
  have hxi : ∀ i, x i ∈ p.support := (mem_support_iid_iff p x).mp hx
  have hinner (b : Fin k → Bool) :
      (runInteraction (isolatedRoundSpec n k) (isolatedHonestProver p k)
        (fun i => shiftIndex (x i) (b i), fun _ => ())).map
        (fun τ => DistView.mk x b τ) =
        PMF.pure (DistView.mk x b (fun i => shiftIndex (x i) (b i), (b, ()))) := by
    have hrec : (fun i => isolatedHonestBit p (shiftIndex (x i) (b i))) = b :=
      funext fun i => isolatedHonestBit_shiftIndex hp (hxi i) (b i)
    rw [runInteraction_cons_verifier, isolatedHonestProver, PMF.pure_bind, PMF.map_comp,
      runInteraction_cons_prover, PMF.pure_bind, PMF.map_comp, runInteraction_nil]
    simp [hrec]
  simp_rw [hinner]
  rfl

/-- **Perfect HVZK of `isolatedIP`**: the 1-round Chiesa-Gur protocol `isolatedIP n k` is
perfectly honest-verifier zero knowledge on `isolatedProperty n` with simulator sample budget
`qSim = k` (zero extra samples beyond the verifier's own draws). -/
theorem isolatedIP_isPerfectHVZK (n k : ℕ) :
    IsPerfectHVZK (isolatedIP n k) (fun p => isolatedHonestProver p k) (isolatedProperty n) k :=
  ⟨isolatedHVZKSim n k, le_rfl, fun _ hp => isolatedIP_view_eq_sim hp⟩

/-- At `k = ⌈3 / ε⌉₊` (`ε > 0`), `isolatedIP` with `isolatedHonestProver` simultaneously
satisfies Chiesa-Gur Theorem 4 item 1 (`(1, 1 / 3)` prover-pinned distribution IP) and Perfect
HVZK with `qSim = ⌈3 / ε⌉₊`. -/
theorem isolatedIP_isDistIP_and_isPerfectHVZK (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsDistIPWith (isolatedIP n ⌈3 / ε⌉₊) (fun p => isolatedHonestProver p ⌈3 / ε⌉₊)
      (isolatedProperty n) ε 1 (1 / 3) ∧
      IsPerfectHVZK (isolatedIP n ⌈3 / ε⌉₊) (fun p => isolatedHonestProver p ⌈3 / ε⌉₊)
        (isolatedProperty n) ⌈3 / ε⌉₊ :=
  ⟨⟨fun _ hp => (isolatedIP_complete hp).ge, (isolatedIP_isDistIP_one_third n hε).sound⟩,
    isolatedIP_isPerfectHVZK n ⌈3 / ε⌉₊⟩

/-! ### 2. Unconditional separation: Perfect HVZK vs. Malicious-Verifier Statistical ZK -/

/-- A 0-sample malicious verifier for `isolatedRoundSpec n k` (`0 < k`) that ignores samples and
auxiliary input, queries the constant shifted tuple `j.castSucc`, and outputs the prover's first
reply bit. -/
@[expose] noncomputable def isolatedProbeVerifier (n k : ℕ) (hk : 0 < k) (j : Fin n)
    (Aux : Type v) : MaliciousDistVerifier.{0, v, 0} (Fin n) (isolatedRoundSpec n k) Aux Bool where
  qV := 0
  Coins := Unit
  coins := PMF.pure ()
  strategy _ _ _ :=
    PMF.pure (fun _ => j.castSucc, fun reply => PMF.pure (PMF.pure (reply ⟨0, hk⟩)))

/-- `isolatedProbeVerifier` draws `0` samples from `p`. -/
@[simp, scoped grind =] theorem qV_isolatedProbeVerifier (n k : ℕ) (hk : 0 < k) (j : Fin n)
    (Aux : Type v) : (isolatedProbeVerifier n k hk j Aux).qV = 0 := rfl

/-- Against `isolatedHonestProver p k`, `isolatedProbeVerifier` deterministically outputs
`isolatedHonestBit p j.castSucc` (which equals `decide (p j = 0)`). -/
@[simp, scoped grind =] theorem view_isolatedProbeVerifier_honest {n k : ℕ} (hk : 0 < k)
    (j : Fin n) {Aux : Type v} (p : PMF (Fin n)) (z : Aux) :
    (isolatedProbeVerifier n k hk j Aux).view p (isolatedHonestProver p k) z =
      PMF.pure (isolatedHonestBit p j.castSucc) := by
  simp [MaliciousDistVerifier.view, isolatedProbeVerifier, isolatedRoundSpec,
    isolatedHonestProver, iid]

/-- The `η`-mass-floored isolated-elements property: isolated distributions on `Fin n` whose
nonzero point masses are all at least `η`. -/
@[expose] def isolatedPropertyWithFloor (n : ℕ) (η : ℝ) : Set (PMF (Fin n)) :=
  {p | p ∈ isolatedProperty n ∧ ∀ x : Fin n, p x ≠ 0 → η ≤ (p x).toReal}

/-- `isolatedPropertyWithFloor n η` is a subset of `isolatedProperty n`. -/
theorem isolatedPropertyWithFloor_subset (n : ℕ) (η : ℝ) :
    isolatedPropertyWithFloor n η ⊆ isolatedProperty n :=
  fun _ hp => hp.1

/-- Mixing a distribution `q` into `p` with weight `γ` moves `p` by at most `γ * dist q p` in
total variation distance. -/
private theorem dist_mix_right_le {α : Type*} [Fintype α] (γ : I) (q p : PMF α) :
    dist p (mix γ q p) ≤ (γ : ℝ) * dist q p := by
  rw [dist_comm, mix]
  refine (dist_bind_left_le (coin γ) (fun c => if c then q else p) p).trans_eq ?_
  rw [Fintype.sum_bool]
  simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, dist_self, mul_zero, add_zero]

/-- Any `0 ≤ η ≤ 1 / 2` with `q * η + 2 * δ < 1` admits a strictly positive `η' ∈ (0, 1 / 2]`
with `η ≤ η'` and `q * η' + 2 * δ < 1`. -/
private theorem exists_pos_floor (q : ℕ) {η : ℝ} {δ : ℝ≥0}
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hsmall : (q : ℝ) * η + 2 * (δ : ℝ) < 1) :
    ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 / 2 ∧ η ≤ η' ∧ (q : ℝ) * η' + 2 * (δ : ℝ) < 1 := by
  by_cases hpos : 0 < η
  · exact ⟨η, hpos, hη, le_rfl, hsmall⟩
  · have hη0 : η = 0 := le_antisymm (not_lt.mp hpos) hη₀
    rw [hη0, mul_zero, zero_add] at hsmall
    refine ⟨(1 - 2 * (δ : ℝ)) / (2 * ((q : ℝ) + 1)),
      div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      linarith [δ.coe_nonneg, Nat.cast_nonneg (α := ℝ) q]
    · rw [hη0]
      exact (div_pos (by linarith) (by positivity)).le
    · have hfrac : (q : ℝ) / (2 * ((q : ℝ) + 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hmul : (q : ℝ) * ((1 - 2 * (δ : ℝ)) / (2 * ((q : ℝ) + 1))) <
          (1 / 2) * (1 - 2 * (δ : ℝ)) := by
        rw [mul_div_assoc', mul_comm (q : ℝ), mul_div_assoc, mul_comm (1 / 2 : ℝ)]
        exact mul_lt_mul_of_pos_left hfrac (by linarith)
      linarith

/-- On `Fin n` (`3 ≤ n`), `mix γ (pure 2) (pure 0)` belongs to `isolatedPropertyWithFloor n η`
whenever `η ≤ γ ≤ 1 - η`. -/
private theorem mix_zero_two_mem_isolatedPropertyWithFloor {n : ℕ} (hn : 3 ≤ n) (γ : I) {η : ℝ}
    (hη_lo : η ≤ (γ : ℝ)) (hη_hi : (γ : ℝ) ≤ 1 - η) :
    mix γ (PMF.pure ⟨2, by omega⟩) (PMF.pure ⟨0, by omega⟩) ∈ isolatedPropertyWithFloor n η := by
  have hzero (y : Fin n) (h0 : y.val ≠ 0) (h2 : y.val ≠ 2) :
      mix γ (PMF.pure ⟨2, by omega⟩) (PMF.pure ⟨0, by omega⟩) y = 0 := by
    have hne0 : y ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
    have hne2 : y ≠ ⟨2, by omega⟩ := fun h => h2 (congrArg Fin.val h)
    simp [mix_apply, PMF.pure_apply_of_ne _ _ hne0, PMF.pure_apply_of_ne _ _ hne2]
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · by_cases h0 : i.val = 0
    · exact Or.inr (hzero ⟨i.val + 1, hi⟩ (show i.val + 1 ≠ 0 by omega)
        (show i.val + 1 ≠ 2 by omega))
    · by_cases h2 : i.val = 2
      · exact Or.inr (hzero ⟨i.val + 1, hi⟩ (show i.val + 1 ≠ 0 by omega)
          (show i.val + 1 ≠ 2 by omega))
      · exact Or.inl (hzero i h0 h2)
  · by_cases hx2 : x = ⟨2, by omega⟩
    · subst hx2
      have hne : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h
        simp at hv
      rw [mix_apply_toReal, PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hne]
      simp only [ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero]
      exact hη_lo
    · by_cases hx0 : x = ⟨0, by omega⟩
      · subst hx0
        have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp at hv
        rw [mix_apply_toReal, PMF.pure_apply_of_ne _ _ hne, PMF.pure_apply_self]
        simp only [ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero, mul_one, zero_add]
        linarith
      · exact absurd (hzero x (fun h => hx0 (Fin.ext h)) (fun h => hx2 (Fin.ext h))) hx

/-- **Quantitative Perfect HVZK vs. Malicious-Verifier Statistical ZK separation**: on
`isolatedPropertyWithFloor n η` (`3 ≤ n`, `0 < k`, `0 ≤ η ≤ 1 / 2`), the honest prover of
`isolatedIP n k` is NOT `(qSim, δ)`-malicious-verifier statistical ZK whenever
`(qSim 0 : ℝ) * η + 2 * δ < 1`. -/
theorem isolatedIP_not_maliciousZK_of_small_qSim {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    {Aux : Type v} [Nonempty Aux] {qSim : ℕ → ℕ} {η : ℝ} {δ : ℝ≥0}
    (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2) (hsmall : (qSim 0 : ℝ) * η + 2 * (δ : ℝ) < 1) :
    ¬ IsStatisticalMaliciousZK (fun p => isolatedHonestProver p k)
      (isolatedPropertyWithFloor n η) Aux Bool qSim δ := by
  intro hzk
  obtain ⟨η', hη'pos, hη'le, hη_le_η', hsmall'⟩ := exists_pos_floor (qSim 0) hη₀ hη hsmall
  let γ : I := ⟨η', hη'pos.le, by linarith⟩
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  let p₁ : PMF (Fin n) := PMF.pure a₀
  let p₂ : PMF (Fin n) := mix γ (PMF.pure a₂) (PMF.pure a₀)
  have hp₁ : p₁ ∈ isolatedPropertyWithFloor n η :=
    ⟨isolatedProperty_pure a₀, fun x hx => by
      have hxa : x = a₀ := by_contra fun hne => hx (PMF.pure_apply_of_ne a₀ x hne)
      subst hxa
      simp only [p₁, PMF.pure_apply_self, ENNReal.toReal_one]
      linarith⟩
  have hp₂ : p₂ ∈ isolatedPropertyWithFloor n η :=
    mix_zero_two_mem_isolatedPropertyWithFloor hn γ hη_le_η' (by linarith)
  let Vstar := isolatedProbeVerifier n k hk a₂ Aux
  let z₀ : Aux := Classical.arbitrary Aux
  have hzk' : IsStatisticalMaliciousZK (fun p => isolatedHonestProver p k)
      (isolatedPropertyWithFloor n η) Aux Bool qSim (ENNReal.ofReal (δ : ℝ)) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hzk
  have hle := dist_view_le_of_isStatisticalMaliciousZK δ.coe_nonneg hzk' Vstar z₀ hp₁ hp₂
  have hne20 : a₂ ≠ a₀ := fun h => by
    have hv := congrArg Fin.val h
    simp [a₂, a₀] at hv
  have hv₁ : Vstar.view p₁ (isolatedHonestProver p₁ k) z₀ = PMF.pure true := by
    rw [view_isolatedProbeVerifier_honest]
    simp [isolatedHonestBit, a₂, p₁, PMF.pure_apply_of_ne _ _ hne20]
  have hp₂_pos : p₂ a₂ ≠ 0 := by
    rw [show p₂ = mix γ (PMF.pure a₂) (PMF.pure a₀) from rfl, mix_apply,
      PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hne20, mul_one, mul_zero, add_zero]
    exact (ENNReal.ofReal_pos.mpr hη'pos).ne'
  have hv₂ : Vstar.view p₂ (isolatedHonestProver p₂ k) z₀ = PMF.pure false := by
    rw [view_isolatedProbeVerifier_honest]
    simp [isolatedHonestBit, a₂, hp₂_pos, show 2 < n by omega]
  have hdist_views : dist (Vstar.view p₁ (isolatedHonestProver p₁ k) z₀)
      (Vstar.view p₂ (isolatedHonestProver p₂ k) z₀) = 1 := by
    rw [hv₁, hv₂, dist_pure_left]
    simp
  have hdist_iid : dist (iid p₁ (qSim Vstar.qV)) (iid p₂ (qSim Vstar.qV)) ≤
      (qSim 0 : ℝ) * η' := by
    rw [qV_isolatedProbeVerifier]
    exact (dist_iid_le p₁ p₂ (qSim 0)).trans
      (mul_le_mul_of_nonneg_left
        ((dist_mix_right_le γ (PMF.pure a₂) (PMF.pure a₀)).trans
          ((mul_le_mul_of_nonneg_left (dist_le_one _ _) γ.property.1).trans_eq (mul_one _)))
        (Nat.cast_nonneg _))
  linarith

/-- **Unconditional impossibility of malicious statistical ZK for `isolatedIP`**: on the full
`isolatedProperty n` (`3 ≤ n`, `0 < k`), `isolatedHonestProver` is NOT malicious-verifier
statistical ZK for ANY sample budget function `qSim : ℕ → ℕ` at any error `δ < 1 / 2`. -/
theorem isolatedIP_not_maliciousZK {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    {Aux : Type v} [Nonempty Aux] (qSim : ℕ → ℕ) {δ : ℝ≥0} (hδ : (δ : ℝ) < 1 / 2) :
    ¬ IsStatisticalMaliciousZK (fun p => isolatedHonestProver p k)
      (isolatedProperty n) Aux Bool qSim δ := fun hzk =>
  isolatedIP_not_maliciousZK_of_small_qSim hn hk (η := 0) le_rfl (by norm_num) (by linarith)
    (hzk.mono_property (isolatedPropertyWithFloor_subset n 0))

/-- **Flagship HVZK-vs-Malicious-ZK separation**: `isolatedIP n k` (`3 ≤ n`, `0 < k`) is
simultaneously Perfect HVZK with `qSim = k` samples and NOT malicious-verifier statistical ZK for
any sample budget `qSim : ℕ → ℕ` at any error `δ < 1 / 2`. -/
theorem isolatedIP_hvzk_not_maliciousZK {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    {Aux : Type v} [Nonempty Aux] (qSim : ℕ → ℕ) {δ : ℝ≥0} (hδ : (δ : ℝ) < 1 / 2) :
    IsPerfectHVZK (isolatedIP n k) (fun p => isolatedHonestProver p k) (isolatedProperty n) k ∧
      ¬ IsStatisticalMaliciousZK (fun p => isolatedHonestProver p k)
        (isolatedProperty n) Aux Bool qSim δ :=
  ⟨isolatedIP_isPerfectHVZK n k, isolatedIP_not_maliciousZK hn hk qSim hδ⟩

/-! ### 3. Non-singleton sample-based protocol realizing `IsPerfectMaliciousZK` -/

/-- The heavy-atom distribution property `heavyAtomProperty α τ`: distributions putting mass at
least `τ` on some unknown element `a : α`. -/
@[expose] def heavyAtomProperty (α : Type*) (τ : ℝ) : Set (PMF α) :=
  {p | ∃ a : α, τ ≤ (p a).toReal}

/-- `heavyAtomProperty α τ` is non-singleton whenever `α` is nontrivial and `τ ≤ 1`. -/
theorem heavyAtomProperty_nontrivial {α : Type*} [Nontrivial α] {τ : ℝ} (hτ : τ ≤ 1) :
    ∃ p₁ p₂ : PMF α, p₁ ∈ heavyAtomProperty α τ ∧ p₂ ∈ heavyAtomProperty α τ ∧ p₁ ≠ p₂ := by
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne α
  refine ⟨PMF.pure a₁, PMF.pure a₂, ⟨a₁, by simpa using hτ⟩, ⟨a₂, by simpa using hτ⟩, fun h => ?_⟩
  have h0 := congrArg (fun μ => μ a₁) h
  rw [PMF.pure_apply_self, PMF.pure_apply_of_ne a₂ a₁ hne] at h0
  exact one_ne_zero h0

/-- If `p` is `ε`-far (`0 < ε`) from `heavyAtomProperty α τ` (`τ ≤ 1`), then every atom has mass
at most `τ - ε`. -/
theorem farFrom_heavyAtomProperty_le {α : Type*} [Fintype α] {p : PMF α} {τ ε : ℝ}
    (hfar : FarFrom p (heavyAtomProperty α τ) ε) (hτ : τ ≤ 1) (hε : 0 < ε) (a : α) :
    (p a).toReal ≤ τ - ε := by
  have hlt : (p a).toReal < τ := by
    by_contra hge
    have := hfar p ⟨a, not_lt.mp hge⟩
    rw [dist_self] at this
    linarith
  have hdenom : 0 < 1 - (p a).toReal := by linarith
  let γ : I := ⟨(τ - (p a).toReal) / (1 - (p a).toReal),
    div_nonneg (by linarith) hdenom.le, (div_le_one hdenom).mpr (by linarith)⟩
  let q : PMF α := mix γ (PMF.pure a) p
  have hq_mem : q ∈ heavyAtomProperty α τ := by
    refine ⟨a, ?_⟩
    rw [show q = mix γ (PMF.pure a) p from rfl, mix_apply_toReal, PMF.pure_apply_self,
      ENNReal.toReal_one]
    have hcalc : (γ : ℝ) * 1 + (1 - (γ : ℝ)) * (p a).toReal = τ := by
      dsimp only [γ]
      field_simp [hdenom.ne']
      ring
    linarith
  have hdist : dist p q ≤ τ - (p a).toReal := by
    refine (dist_mix_right_le γ (PMF.pure a) p).trans_eq ?_
    rw [dist_pure_left]
    dsimp only [γ]
    field_simp [hdenom.ne']
  linarith [hfar q hq_mem]

open Classical in
/-- Return the unique atom occurring strictly more than `r` times among `2 * r` draws if one
exists, and an arbitrary default element otherwise. -/
@[expose] noncomputable def strictMajorityAtom {α : Type*} [Nonempty α] (r : ℕ)
    (y : Fin (2 * r) → α) : α :=
  if h : ∃ a : α, r < (Finset.univ.filter fun i => y i = a).card then Classical.choose h
  else Classical.arbitrary α

/-- Whenever an atom `a` occurs strictly more than `r` times in `y : Fin (2 * r) → α`,
`strictMajorityAtom r y = a`. -/
theorem strictMajorityAtom_eq {α : Type*} [Nonempty α] [DecidableEq α] {r : ℕ}
    {y : Fin (2 * r) → α} {a : α}
    (ha : r < (Finset.univ.filter fun i => y i = a).card) :
    strictMajorityAtom r y = a := by
  dsimp only [strictMajorityAtom]
  split_ifs with hex
  · set b := Classical.choose hex
    have hb : r < (Finset.univ.filter fun i => y i = b).card := by
      convert Classical.choose_spec hex
    by_contra hne
    have hdisj : Disjoint (Finset.univ.filter fun i => y i = a)
        (Finset.univ.filter fun i => y i = b) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h2.symm.trans h1)
    have hcard : (Finset.univ.filter fun i => y i = a).card +
        (Finset.univ.filter fun i => y i = b).card ≤ 2 * r := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_univ ((Finset.univ.filter fun i => y i = a) ∪
          (Finset.univ.filter fun i => y i = b))
    omega
  · exact absurd ⟨a, by convert ha⟩ hex

/-- Sample-based honest prover for `heavyAtomProperty α τ` with sample budget `qP = 2 * rP`: draws
`2 * rP` i.i.d. samples from `p` and sends their strict majority atom `strictMajorityAtom rP y`. -/
@[expose] noncomputable def heavyAtomSampleProver {α : Type} [Nonempty α] (rP : ℕ) :
    SampleBasedProver α [.prover α] where
  qP := 2 * rP
  strategy y := PMF.pure (strictMajorityAtom rP y, ())

/-- `heavyAtomSampleProver rP` uses `2 * rP` samples. -/
@[simp, scoped grind =] theorem qP_heavyAtomSampleProver {α : Type} [Nonempty α]
    (rP : ℕ) : (heavyAtomSampleProver (α := α) rP).qP = 2 * rP := rfl

/-- Sample-access interactive verifier for `heavyAtomProperty α τ` with `2 * rV` samples: receives a
candidate atom `a : α` from the prover and accepts iff `a` appears at least `rV` times among its
`2 * rV` draws from `p`. -/
@[expose] noncomputable def heavyAtomVerifier {α : Type} [DecidableEq α] (rV : ℕ) :
    DistVerifier.{0, 0} α [.prover α] where
  samples := 2 * rV
  Coins := Unit
  coins := PMF.pure ()
  strategy _ _ _ := ()
  decide x _ τ := Decidable.decide (rV ≤ (Finset.univ.filter fun i => x i = τ.1).card)

/-- `heavyAtomVerifier rV` draws `2 * rV` samples. -/
@[simp, scoped grind =] theorem samples_heavyAtomVerifier {α : Type} [DecidableEq α] (rV : ℕ) :
    (heavyAtomVerifier (α := α) rV).samples = 2 * rV := rfl

/-- On any static candidate atom `a`, `heavyAtomVerifier rV` accepts with the exact event
probability that `a` appears at least `rV` times in `2 * rV` draws from `p`. -/
private theorem heavyAtomVerifier_maAcceptProb_eq {α : Type} [DecidableEq α] (rV : ℕ)
    (p : PMF α) (a : α) :
    (heavyAtomVerifier rV).toMADistVerifier.acceptProb p a =
      ((iid p (2 * rV)).toOuterMeasure
        {x | rV ≤ (Finset.univ.filter fun i => x i = a).card}).toReal := by
  rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq,
    ← PMF.toOuterMeasure_apply_singleton]
  dsimp only [DistVerifier.toMADistVerifier, heavyAtomVerifier]
  simp only [PMF.pure_map]
  change (((iid p (2 * rV)).bind (PMF.pure ∘ fun x =>
    Decidable.decide (rV ≤ (Finset.univ.filter fun i => x i = a).card))).toOuterMeasure
      {true}).toReal = _
  rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  congr 2
  ext x
  simp

/-- **Completeness of `heavyAtomVerifier`**: for every `p ∈ heavyAtomProperty α τ` (`1 / 2 ≤ τ`),
`heavyAtomVerifier rV` accepts the sample-based honest prover
`(heavyAtomSampleProver rP).toProverStrategy p` with probability at least
`(1 - (4 * (1 - τ) * τ) ^ rP) * (1 - (4 * (1 - τ) * τ) ^ rV)`. -/
theorem heavyAtomVerifier_complete {α : Type} [Nonempty α] [DecidableEq α]
    (rP rV : ℕ) {p : PMF α} {τ : ℝ} (hp : p ∈ heavyAtomProperty α τ) (hτ_lo : 1 / 2 ≤ τ) :
    (1 - (4 * (1 - τ) * τ) ^ rP) * (1 - (4 * (1 - τ) * τ) ^ rV) ≤
      (heavyAtomVerifier rV).acceptProb p ((heavyAtomSampleProver rP).toProverStrategy p) := by
  rcases hp with ⟨a₀, ha₀⟩
  have hτ_hi : τ ≤ 1 := ha₀.trans (toReal_apply_le_one p a₀)
  have hP : ((heavyAtomSampleProver rP).toProverStrategy p) (a₀, ()) =
      (iid p (2 * rP)).toOuterMeasure {y | strictMajorityAtom rP y = a₀} := by
    rw [SampleBasedProver.toProverStrategy, ProverStrategy.bind, heavyAtomSampleProver]
    simp only [PMF.bind_apply, PMF.pure_apply, Prod.mk.injEq, and_true, PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : strictMajorityAtom rP y = a₀
    · rw [Set.indicator_of_mem hy, ite_eq_left hy.symm, mul_one]
    · rw [Set.indicator_of_notMem hy, ite_eq_right (Ne.symm hy), mul_zero]
  have hp1 : 1 - (4 * (1 - τ) * τ) ^ rP ≤
      (((heavyAtomSampleProver rP).toProverStrategy p) (a₀, ())).toReal := by
    rw [hP]
    exact (le_toOuterMeasure_iid_atom_gt p a₀ rP ha₀ hτ_lo).trans
      (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun y hy => strictMajorityAtom_eq hy))
  have hp2 : 1 - (4 * (1 - τ) * τ) ^ rV ≤
      (heavyAtomVerifier rV).toMADistVerifier.acceptProb p a₀ := by
    rw [heavyAtomVerifier_maAcceptProb_eq]
    exact (le_toOuterMeasure_iid_atom_gt p a₀ rV ha₀ hτ_lo).trans
      (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun x (hx : rV < _) => le_of_lt hx))
  have hacc_ge :
      (((heavyAtomSampleProver rP).toProverStrategy p) (a₀, ())).toReal *
        (heavyAtomVerifier rV).toMADistVerifier.acceptProb p a₀ ≤
      (heavyAtomVerifier rV).acceptProb p ((heavyAtomSampleProver rP).toProverStrategy p) := by
    rw [(heavyAtomVerifier rV).acceptProb_prover_eq_bind,
      MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
    have hterm :
        ((heavyAtomSampleProver (α := α) rP).toProverStrategy p) (a₀, ()) *
          ((iid p (heavyAtomVerifier (α := α) rV).samples).bind
            ((heavyAtomVerifier (α := α) rV).toMADistVerifier.verify a₀)) true ≤
        (PMF.bind ((heavyAtomSampleProver (α := α) rP).toProverStrategy p) fun ⟨π, _⟩ =>
          (iid p (heavyAtomVerifier (α := α) rV).samples).bind
            ((heavyAtomVerifier (α := α) rV).toMADistVerifier.verify π)) true := by
      rw [PMF.bind_apply]
      exact le_tsum (f := fun q : α × Unit =>
        ((heavyAtomSampleProver (α := α) rP).toProverStrategy p) q *
          ((iid p (heavyAtomVerifier (α := α) rV).samples).bind
            ((heavyAtomVerifier (α := α) rV).toMADistVerifier.verify q.1)) true) (a₀, ())
    ennreal_to_real using hterm
  have hnonneg2 : 0 ≤ 1 - (4 * (1 - τ) * τ) ^ rV := by
    have hpow : (4 * (1 - τ) * τ) ^ rV ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    linarith
  exact (mul_le_mul hp1 hp2 hnonneg2 ENNReal.toReal_nonneg).trans hacc_ge

/-- **Adaptive soundness of `heavyAtomVerifier`**: every distribution `ε`-far (`0 < ε`) from
`heavyAtomProperty α τ` (`τ ≤ 1`, `τ - ε ≤ 1 / 2`) is accepted by `heavyAtomVerifier rV` with
probability at most `(4 * (τ - ε) * (1 - (τ - ε))) ^ rV` against every prover strategy. -/
theorem heavyAtomVerifier_sound {α : Type} [Fintype α] [DecidableEq α]
    (rV : ℕ) {p : PMF α} {τ ε : ℝ} (hfar : FarFrom p (heavyAtomProperty α τ) ε)
    (hτ_hi : τ ≤ 1) (hε : 0 < ε) (hsub : τ - ε ≤ 1 / 2)
    (P_adv : ProverStrategy [.prover α]) :
    (heavyAtomVerifier rV).acceptProb p P_adv ≤ (4 * (τ - ε) * (1 - (τ - ε))) ^ rV := by
  have hma : IsMADistTester (heavyAtomVerifier (α := α) rV).toMADistVerifier
      (heavyAtomProperty α τ) ε 0 ((4 * (τ - ε) * (1 - (τ - ε))) ^ rV) := by
    refine ⟨fun q ⟨a, _⟩ => ⟨a, by
      rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
      exact ENNReal.toReal_nonneg⟩, fun q hqfar a => ?_⟩
    rw [heavyAtomVerifier_maAcceptProb_eq]
    exact toOuterMeasure_iid_atom_ge_le q a rV
      (farFrom_heavyAtomProperty_le hqfar hτ_hi hε a) hsub
  exact ((isDistIP_prover_iff_isMADistTester _ _ _ _ _).mpr hma).sound p hfar P_adv

/-- **Prover-pinned distribution IP for `heavyAtomVerifier`**: with the sample-based honest prover
`heavyAtomSampleProver rP`, `heavyAtomVerifier rV` satisfies `IsDistIPWith` for
`heavyAtomProperty α τ` with completeness `(1 - (4 * (1 - τ) * τ) ^ rP) * (1 - (4 * (1 - τ) * τ)
^ rV)` and adaptive soundness `(4 * (τ - ε) * (1 - (τ - ε))) ^ rV`. -/
theorem heavyAtomVerifier_isDistIPWith {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (rP rV : ℕ) {τ ε : ℝ} (hτ_lo : 1 / 2 ≤ τ) (hτ_hi : τ ≤ 1) (hε : 0 < ε)
    (hsub : τ - ε ≤ 1 / 2) :
    IsDistIPWith (heavyAtomVerifier (α := α) rV)
      (heavyAtomSampleProver (α := α) rP).toProverStrategy
      (heavyAtomProperty α τ) ε
      ((1 - (4 * (1 - τ) * τ) ^ rP) * (1 - (4 * (1 - τ) * τ) ^ rV))
      ((4 * (τ - ε) * (1 - (τ - ε))) ^ rV) where
  complete _ hp := heavyAtomVerifier_complete rP rV hp hτ_lo
  sound _ hfar P_adv := heavyAtomVerifier_sound rV hfar hτ_hi hε hsub P_adv

/-- Concrete `(2 / 3, 1 / 3)` instantiation on any finite nonempty `α`: `heavyAtomVerifier 7` and
`heavyAtomSampleProver 7` simultaneously satisfy prover-pinned `(2 / 3, 1 / 3)` distribution IP
(`IsDistIPWith`) for `heavyAtomProperty α (3 / 4)` at `ε = 1 / 2` and `IsPerfectMaliciousZK` with
`qSim qV = qV + 14` for the exact same honest prover. By `farFrom_heavyAtomProperty_le`, the
soundness hypothesis `FarFrom p (heavyAtomProperty α (3 / 4)) (1 / 2)` is inhabited whenever
`4 ≤ Fintype.card α` (for instance `uniformOfFintype (Fin 4)` on `Fin 4`). -/
theorem heavyAtomIP_two_thirds_and_maliciousZK {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    (Aux : Type v) (View : Type w) :
    IsDistIPWith (heavyAtomVerifier (α := α) 7)
      (heavyAtomSampleProver (α := α) 7).toProverStrategy
      (heavyAtomProperty α (3 / 4)) (1 / 2) (2 / 3) (1 / 3) ∧
      IsPerfectMaliciousZK (heavyAtomSampleProver (α := α) 7).toProverStrategy
        (heavyAtomProperty α (3 / 4)) Aux View (fun qV => qV + 14) := by
  refine ⟨?_, (heavyAtomSampleProver 7).isPerfectMaliciousZK (heavyAtomProperty α (3 / 4)) Aux View⟩
  exact (heavyAtomVerifier_isDistIPWith (α := α) 7 7 (τ := 3 / 4) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mono le_rfl (by norm_num) (by norm_num)

/-! ### 4. Concrete non-zero-error statistical HVZK protocol distinct from exact equality -/

/-- Distributions on `Bool` assigning probability at most `ρ` to `true`. -/
@[expose] def lowTrueProperty (ρ : ℝ) : Set (PMF Bool) :=
  {p | (p true).toReal ≤ ρ}

/-- 1-round (2-message) specification for the rare-leak protocol: the verifier sends `m` fair coins
and the prover replies with `1` bit. -/
abbrev rareLeakRoundSpec (m : ℕ) : RoundSpec :=
  [.verifier (Fin m → Bool), .prover Bool]

/-- Verifier for `lowTrueProperty (1 / 4)`: draws `2 * r` i.i.d. samples `x` and `m` fair coins
`c`, sends `c`, and accepts iff at least `r` samples are `false` and the prover replied `false`
whenever `c` is not all-`true`. -/
@[expose] noncomputable def rareLeakVerifier (r m : ℕ) :
    DistVerifier.{0, 0} Bool (rareLeakRoundSpec m) where
  samples := 2 * r
  Coins := Fin m → Bool
  coins := uniformOfFintype (Fin m → Bool)
  strategy _ c := (c, fun _ => ())
  decide x c τ := match τ with
    | (_, (reply, ())) =>
        Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card) &&
          (Decidable.decide (c = fun _ => true) || !reply)

/-- `rareLeakVerifier r m` draws `2 * r` samples. -/
@[simp, scoped grind =] theorem samples_rareLeakVerifier (r m : ℕ) :
    (rareLeakVerifier r m).samples = 2 * r := rfl

/-- Reply bit of the rare-leak honest prover: returns `false` off the all-`true` challenge and
reveals `decide (p = PMF.pure false)` on the all-`true` challenge `c = fun _ => true`. -/
@[expose] noncomputable def rareLeakBit {m : ℕ} (p : PMF Bool) (c : Fin m → Bool) : Bool :=
  if c = fun _ => true then @Decidable.decide (p = PMF.pure false) (Classical.propDecidable _)
  else false

/-- Off the all-`true` challenge, `rareLeakBit p c = false`. -/
@[simp, scoped grind =] theorem rareLeakBit_of_ne {m : ℕ} (p : PMF Bool) {c : Fin m → Bool}
    (hc : c ≠ fun _ => true) : rareLeakBit p c = false :=
  ite_eq_right hc

/-- On the all-`true` challenge and `PMF.pure false`, `rareLeakBit` returns `true`. -/
@[simp, scoped grind =] theorem rareLeakBit_pure_false (m : ℕ) :
    rareLeakBit (PMF.pure false) (fun _ : Fin m => true) = true := by
  simp [rareLeakBit]

/-- On the all-`true` challenge and any `p ≠ PMF.pure false`, `rareLeakBit` returns `false`. -/
@[simp, scoped grind =] theorem rareLeakBit_of_ne_pure_false (m : ℕ) {p : PMF Bool}
    (hp : p ≠ PMF.pure false) : rareLeakBit p (fun _ : Fin m => true) = false := by
  simp [rareLeakBit, hp]

/-- Honest prover for `rareLeakVerifier r m`: replies `rareLeakBit p c` on challenge `c`. -/
@[expose] noncomputable def rareLeakHonestProver (m : ℕ) (p : PMF Bool) :
    ProverStrategy (rareLeakRoundSpec m) :=
  fun c => PMF.pure (PMF.pure (rareLeakBit p c, ()))

/-- `2 * r`-sample statistical HVZK simulator for `rareLeakVerifier r m`: draws `m` fair coins `c`
and always sets the prover's reply bit to `false`. -/
@[expose] noncomputable def rareLeakSim (r m : ℕ) :
    SampleSimulator Bool (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) where
  qSim := 2 * r
  sim x := (uniformOfFintype (Fin m → Bool)).map fun c => ⟨x, c, (c, (false, ()))⟩

/-- `rareLeakSim r m` uses `2 * r` samples. -/
@[simp, scoped grind =] theorem qSim_rareLeakSim (r m : ℕ) :
    (rareLeakSim r m).qSim = 2 * r := rfl

/-- Simplified view formula for `(rareLeakVerifier r m, rareLeakHonestProver m)`. -/
private theorem rareLeakVerifier_view_eq (r m : ℕ) (p : PMF Bool) :
    (rareLeakVerifier r m).view p (rareLeakHonestProver m p) =
      (iid p (2 * r)).bind fun x => (uniformOfFintype (Fin m → Bool)).map fun c =>
        DistView.mk x c (c, (rareLeakBit p c, ())) := by
  rw [DistVerifier.view]
  dsimp only [rareLeakVerifier]
  refine congrArg (iid p (2 * r)).bind (funext fun x =>
    congrArg (uniformOfFintype (Fin m → Bool)).bind (funext fun c => ?_))
  rw [runInteraction_cons_verifier, rareLeakHonestProver, PMF.pure_bind, PMF.map_comp,
    runInteraction_cons_prover, PMF.pure_bind, PMF.map_comp, runInteraction_nil]
  simp

/-- Any distribution `(1 / 2)`-far from `lowTrueProperty (1 / 4)` puts at most `1 / 4` mass on
`false`. -/
private theorem false_le_quarter_of_farFrom_lowTrue {p : PMF Bool}
    (hfar : FarFrom p (lowTrueProperty (1 / 4)) (1 / 2)) : (p false).toReal ≤ 1 / 4 := by
  let q : PMF Bool := coin ⟨1 / 4, by norm_num, by norm_num⟩
  have hq : q ∈ lowTrueProperty (1 / 4) := by simp [lowTrueProperty, q, coin_apply_toReal]
  have hdist := hfar q hq
  rw [dist_bool] at hdist
  simp only [q, coin_apply_toReal, ↓reduceIte] at hdist
  have hsum := toReal_true_add_toReal_false p
  have ht0 : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  rcases le_abs.mp hdist with h1 | h2 <;> linarith

/-- Completeness of `rareLeakVerifier r m`: every `p ∈ lowTrueProperty (1 / 4)` is accepted
against `rareLeakHonestProver m p` with probability at least `1 - (3 / 4) ^ r`. -/
theorem rareLeakVerifier_complete (r m : ℕ) {p : PMF Bool} (hp : p ∈ lowTrueProperty (1 / 4)) :
    1 - (3 / 4 : ℝ) ^ r ≤ (rareLeakVerifier r m).acceptProb p (rareLeakHonestProver m p) := by
  have hacc : (rareLeakVerifier r m).acceptProb p (rareLeakHonestProver m p) =
      ((iid p (2 * r)).toOuterMeasure
        {x | r ≤ (Finset.univ.filter fun i => x i = false).card}).toReal := by
    rw [DistVerifier.acceptProb_eq_view, rareLeakVerifier_view_eq,
      ← PMF.toOuterMeasure_apply_singleton]
    simp only [rareLeakVerifier, pmf_norm]
    have hsimp (x : Fin (2 * r) → Bool) (c : Fin m → Bool) :
        (Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card) &&
          (Decidable.decide (c = fun _ => true) || !rareLeakBit p c)) =
          Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card) := by
      by_cases hc : c = fun _ => true
      · simp [hc]
      · simp [hc]
    have hconst (x : Fin (2 * r) → Bool) :
        (uniformOfFintype (Fin m → Bool)).map (fun c =>
          Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card) &&
            (Decidable.decide (c = fun _ => true) || !rareLeakBit p c)) =
          PMF.pure (Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card)) := by
      simp_rw [hsimp x]
      exact PMF.map_const _ _
    simp_rw [hconst]
    change (((iid p (2 * r)).bind (PMF.pure ∘ fun x =>
      Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card))).toOuterMeasure
        {true}).toReal = _
    rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
    congr 2
    ext x
    simp
  rw [hacc]
  have hp_false : 3 / 4 ≤ (p false).toReal := by
    linarith [toReal_true_add_toReal_false p, show (p true).toReal ≤ 1 / 4 from hp]
  have hgt := le_toOuterMeasure_iid_atom_gt p false r hp_false (by norm_num)
  rw [show (4 * (1 - (3 / 4 : ℝ)) * (3 / 4)) = 3 / 4 by norm_num] at hgt
  exact hgt.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun x (hx : r < _) => le_of_lt hx))

/-- Adaptive soundness of `rareLeakVerifier r m`: every distribution `(1 / 2)`-far from
`lowTrueProperty (1 / 4)` is accepted with probability at most `(3 / 4) ^ r` against every prover
strategy. -/
theorem rareLeakVerifier_sound (r m : ℕ) {p : PMF Bool}
    (hfar : FarFrom p (lowTrueProperty (1 / 4)) (1 / 2))
    (P_adv : ProverStrategy (rareLeakRoundSpec m)) :
    (rareLeakVerifier r m).acceptProb p P_adv ≤ (3 / 4 : ℝ) ^ r := by
  have hle : (rareLeakVerifier r m).acceptProb p P_adv ≤
      ((iid p (2 * r)).toOuterMeasure
        {y | r ≤ (Finset.univ.filter fun i => y i = false).card}).toReal := by
    rw [DistVerifier.acceptProb_eq_bind, ← PMF.toOuterMeasure_apply_singleton]
    dsimp only [rareLeakVerifier]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : r ≤ (Finset.univ.filter fun i => x i = false).card
    · rw [Set.indicator_of_mem (show x ∈ {y | r ≤ (Finset.univ.filter fun i => y i = false).card}
        from hx)]
      exact mul_le_of_le_one_right zero_le (toOuterMeasure_le_one _ _)
    · rw [Set.indicator_of_notMem
        (show x ∉ {y | r ≤ (Finset.univ.filter fun i => y i = false).card} from hx)]
      have hzero : ((uniformOfFintype (Fin m → Bool)).bind fun c =>
          (runInteraction (rareLeakRoundSpec m) P_adv (c, fun _ => ())).map
            fun τ => match τ with
              | (_, (reply, ())) =>
                  Decidable.decide (r ≤ (Finset.univ.filter fun i => x i = false).card) &&
                    (Decidable.decide (c = fun _ => true) || !reply)).toOuterMeasure {true} = 0 :=
        by
        simp only [hx, decide_false, Bool.false_and]
        have hmf (c : Fin m → Bool) :
            (runInteraction (rareLeakRoundSpec m) P_adv (c, fun _ => ())).map (fun _ => false) =
              PMF.pure false := PMF.map_const _ false
        simp_rw [hmf]
        simp [PMF.bind_const]
      rw [hzero, mul_zero]
  have hge := toOuterMeasure_iid_atom_ge_le p false r
    (false_le_quarter_of_farFrom_lowTrue hfar) (by norm_num)
  rw [show (4 * (1 / 4 : ℝ) * (1 - 1 / 4)) = 3 / 4 by norm_num] at hge
  exact hle.trans hge

/-- `rareLeakVerifier r m` with `rareLeakHonestProver m` is a prover-pinned distribution IP for
`lowTrueProperty (1 / 4)` at proximity `1 / 2` with completeness `1 - (3 / 4) ^ r` and adaptive
soundness `(3 / 4) ^ r` (achieving `(2 / 3, 1 / 3)` at `r = 4`). -/
theorem rareLeakVerifier_isDistIPWith (r m : ℕ) :
    IsDistIPWith (rareLeakVerifier r m) (rareLeakHonestProver m)
      (lowTrueProperty (1 / 4)) (1 / 2) (1 - (3 / 4) ^ r) ((3 / 4) ^ r) where
  complete _ hp := rareLeakVerifier_complete r m hp
  sound _ hfar P_adv := rareLeakVerifier_sound r m hfar P_adv

/-- **Explicit exponentially small non-zero statistical HVZK**: using `CloseTo.of_le_off_event` off
the all-`true` challenge event, `rareLeakSim r m` simulates `(rareLeakVerifier r m,
rareLeakHonestProver m)` within statistical distance `(2 : ℝ≥0∞)⁻¹ ^ m` for every distribution
`p` on `Set.univ` (and hence on `lowTrueProperty (1 / 4)` via `IsStatisticalHVZK.mono_property`). -/
theorem rareLeakVerifier_isStatisticalHVZK (r m : ℕ) :
    IsStatisticalHVZK (rareLeakVerifier r m) (rareLeakHonestProver m)
      Set.univ (2 * r) ((2 : ℝ≥0∞)⁻¹ ^ m) := by
  refine ⟨rareLeakSim r m, le_rfl, fun p _ => ?_⟩
  let V := rareLeakVerifier r m
  let bad : Set (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) :=
    {v | v.coins = fun _ => true}
  let μ : PMF (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) :=
    V.view p (rareLeakHonestProver m p)
  have hμ : μ = (iid p (2 * r)).bind fun x => (uniformOfFintype (Fin m → Bool)).map fun c =>
      DistView.mk x c (c, (rareLeakBit p c, ())) :=
    rareLeakVerifier_view_eq r m p
  have hle_off : ∀ v ∉ bad, μ v ≤ (rareLeakSim r m).run p v := by
    intro v hv
    rw [hμ, SampleSimulator.run, rareLeakSim, PMF.bind_apply, PMF.bind_apply]
    refine le_of_eq (tsum_congr fun x => congrArg (iid p (2 * r) x * ·) ?_)
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun c => ?_
    by_cases hc : c = fun _ => true
    · have h1 : v ≠ DistView.mk x c (c, (rareLeakBit p c, ())) :=
        fun heq => hv (by simpa [bad, hc] using congrArg DistView.coins heq)
      have h2 : v ≠ DistView.mk x c (c, (false, ())) :=
        fun heq => hv (by simpa [bad, hc] using congrArg DistView.coins heq)
      rw [ite_eq_right h1, ite_eq_right h2]
    · rw [rareLeakBit_of_ne p hc]
  have hbad : μ.toOuterMeasure bad = (2 : ℝ≥0∞)⁻¹ ^ m := by
    have hpre : bad = (fun v => v.coins) ⁻¹' {fun _ => true} := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, hμ]
    simp only [pmf_norm, show (fun x : Fin m → Bool => x) = id from rfl, PMF.map_id,
      PMF.bind_const, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  have hcl : CloseTo μ ((rareLeakSim r m).run p) ((2 : ℝ≥0∞)⁻¹ ^ m) := by
    simpa only [hbad] using CloseTo.of_le_off_event bad hle_off
  exact hcl

/-- **No exact (`IsPerfectHVZK`) simulation at any sample budget**: `rareLeakVerifier r m` is NOT
perfectly HVZK on `lowTrueProperty (1 / 4)` for ANY `qSim : ℕ`, demonstrating that the non-zero
statistical simulation error `(2 : ℝ≥0∞)⁻¹ ^ m` is genuinely distinct from exact equality. -/
theorem rareLeakVerifier_not_perfectHVZK (r m qSim : ℕ) :
    ¬ IsPerfectHVZK (rareLeakVerifier r m) (rareLeakHonestProver m)
      (lowTrueProperty (1 / 4)) qSim := by
  rintro ⟨S, _, hsim⟩
  let p₁ : PMF Bool := PMF.pure false
  let p₂ : PMF Bool := mix ⟨1 / 4, by norm_num, by norm_num⟩ (PMF.pure true) (PMF.pure false)
  have hp₁ : p₁ ∈ lowTrueProperty (1 / 4) := by simp [lowTrueProperty, p₁]
  have hp₂ : p₂ ∈ lowTrueProperty (1 / 4) := by simp [lowTrueProperty, p₂, mix_apply_toReal]
  let v₀ : DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r) :=
    ⟨fun _ => false, fun _ => true, (fun _ => true, (true, ()))⟩
  let μ₁ : PMF (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) :=
    (rareLeakVerifier r m).view p₁ (rareLeakHonestProver m p₁)
  let μ₂ : PMF (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) :=
    (rareLeakVerifier r m).view p₂ (rareLeakHonestProver m p₂)
  let S' : SampleSimulator Bool (DistView Bool (rareLeakRoundSpec m) (Fin m → Bool) (2 * r)) := S
  have hmem₁ : v₀ ∈ μ₁.support := by
    rw [show μ₁ = _ from rareLeakVerifier_view_eq r m p₁, PMF.mem_support_bind_iff]
    refine ⟨fun _ => false, (mem_support_iid_iff p₁ _).mpr fun _ => by simp [p₁], ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨fun _ => true, by simp, by simp [p₁, v₀]⟩
  have hsim_supp : v₀ ∈ (S'.sim fun _ => false).support := by
    have hrun₁ : S'.run p₁ = S'.sim fun _ => false := by
      rw [SampleSimulator.run]
      have hiid : iid p₁ S'.qSim = PMF.pure fun _ => false := by
        ext x
        rw [iid_apply, PMF.pure_apply]
        by_cases hx : x = fun _ => false
        · subst hx
          simp [p₁]
        · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          rw [ite_eq_right hx]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (PMF.pure_apply_of_ne false (x i) hi)
      rw [hiid, PMF.pure_bind]
    have heq₁ : μ₁ = S'.run p₁ := hsim p₁ hp₁
    rwa [← hrun₁, ← heq₁]
  have hmem₂ : v₀ ∈ μ₂.support := by
    have heq₂ : μ₂ = S'.run p₂ := hsim p₂ hp₂
    rw [heq₂, SampleSimulator.run, PMF.mem_support_bind_iff]
    refine ⟨fun _ => false, (mem_support_iid_iff p₂ _).mpr fun _ => ?_, hsim_supp⟩
    rw [PMF.mem_support_iff, show p₂ = mix ⟨1 / 4, by norm_num, by norm_num⟩
      (PMF.pure true) (PMF.pure false) from rfl, mix_apply]
    simp
    norm_num
  have hp₂_ne : p₂ ≠ PMF.pure false := fun heq => by
    have h := congrArg (fun μ => (μ true).toReal) heq
    simp [p₂, mix_apply_toReal] at h
  rw [show μ₂ = _ from rareLeakVerifier_view_eq r m p₂, PMF.mem_support_bind_iff] at hmem₂
  obtain ⟨x, _, hmemc⟩ := hmem₂
  rw [PMF.mem_support_map_iff] at hmemc
  obtain ⟨c, _, hveq⟩ := hmemc
  have hbit := congrArg (fun v => v.transcript.2.1) hveq
  dsimp only [v₀] at hbit
  by_cases hc : c = fun _ => true
  · subst hc
    rw [rareLeakBit_of_ne_pure_false m hp₂_ne] at hbit
    exact Bool.false_ne_true hbit
  · rw [rareLeakBit_of_ne p₂ hc] at hbit
    exact Bool.false_ne_true hbit

/-! ### Concrete evaluation witnesses -/

/-- Concrete evaluation witness: on `Fin 4` with `ε = 1 / 2`, `isolatedIP 4 6` with
`isolatedHonestProver` is both a prover-pinned `(1, 1/3)` distribution IP and `6`-sample Perfect
HVZK, while failing malicious statistical ZK for any budget at `δ = 1 / 4`; on `Fin 4`,
`heavyAtomVerifier 7` with `heavyAtomSampleProver 7` achieves prover-pinned `(2/3, 1/3)` IP and
`qV + 14` perfect malicious ZK with both valid (`PMF.pure 0`) and `(1 / 2)`-far
(`uniformOfFintype (Fin 4)`) witnesses; and `rareLeakVerifier 4 10` with `rareLeakHonestProver 10`
is a prover-pinned `(2/3, 1/3)` IP on `lowTrueProperty (1 / 4)` (with valid `PMF.pure false` and
`(1 / 2)`-far `PMF.pure true` witnesses), explicit `2⁻¹ ^ 10` statistical HVZK error, and no
perfect HVZK simulator. -/
private example :
    let δ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    (IsDistIPWith (isolatedIP 4 6) (fun p => isolatedHonestProver p 6)
        (isolatedProperty 4) (1 / 2) 1 (1 / 3) ∧
      IsPerfectHVZK (isolatedIP 4 6) (fun p => isolatedHonestProver p 6) (isolatedProperty 4) 6 ∧
      ¬ IsStatisticalMaliciousZK (fun p => isolatedHonestProver p 6) (isolatedProperty 4)
          Unit Bool (fun q => q + 100) δ) ∧
    (IsDistIPWith (heavyAtomVerifier (α := Fin 4) 7)
        (heavyAtomSampleProver (α := Fin 4) 7).toProverStrategy
        (heavyAtomProperty (Fin 4) (3 / 4)) (1 / 2) (2 / 3) (1 / 3) ∧
      IsPerfectMaliciousZK (heavyAtomSampleProver (α := Fin 4) 7).toProverStrategy
        (heavyAtomProperty (Fin 4) (3 / 4)) Unit Bool (fun qV => qV + 14) ∧
      PMF.pure (0 : Fin 4) ∈ heavyAtomProperty (Fin 4) (3 / 4) ∧
      FarFrom (uniformOfFintype (Fin 4)) (heavyAtomProperty (Fin 4) (3 / 4)) (1 / 2)) ∧
    (IsDistIPWith (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) (1 / 2) (2 / 3) (1 / 3) ∧
      IsStatisticalHVZK (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) 8 ((2 : ℝ≥0∞)⁻¹ ^ 10) ∧
      ¬ IsPerfectHVZK (rareLeakVerifier 4 10) (rareLeakHonestProver 10)
        (lowTrueProperty (1 / 4)) 1000 ∧
      PMF.pure false ∈ lowTrueProperty (1 / 4) ∧
      FarFrom (PMF.pure true) (lowTrueProperty (1 / 4)) (1 / 2)) := by
  intro δ
  have hceil : ⌈(3 : ℝ) / (1 / 2)⌉₊ = 6 := by
    have h6 : (3 : ℝ) / (1 / 2) = (6 : ℕ) := by norm_num
    rw [h6, Nat.ceil_natCast]
  have hheavy := heavyAtomIP_two_thirds_and_maliciousZK (α := Fin 4) Unit Bool
  have hfarHeavy :
      FarFrom (uniformOfFintype (Fin 4)) (heavyAtomProperty (Fin 4) (3 / 4)) (1 / 2) := by
    intro q ⟨a, ha⟩
    rw [dist_comm, dist_eq_sum_max_sub_zero]
    have hsingle : max ((q a).toReal - (uniformOfFintype (Fin 4) a).toReal) 0 ≤
        ∑ x : Fin 4, max ((q x).toReal - (uniformOfFintype (Fin 4) x).toReal) 0 :=
      Finset.single_le_sum
        (f := fun x : Fin 4 => max ((q x).toReal - (uniformOfFintype (Fin 4) x).toReal) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_univ a)
    have hunif : (uniformOfFintype (Fin 4) a).toReal = 1 / 4 := by
      simp only [uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, one_div]
    have hmax : (1 / 2 : ℝ) ≤ max ((q a).toReal - (uniformOfFintype (Fin 4) a).toReal) 0 := by
      rw [hunif]
      exact le_max_of_le_left (by linarith)
    exact hmax.trans hsingle
  have hfarLow : FarFrom (PMF.pure true) (lowTrueProperty (1 / 4)) (1 / 2) := by
    intro q hq
    rw [dist_bool]
    have hq' : (q true).toReal ≤ 1 / 4 := hq
    simp only [PMF.pure_apply_self, ENNReal.toReal_one]
    exact le_trans (by linarith) (le_abs_self _)
  refine ⟨⟨?_, isolatedIP_isPerfectHVZK 4 6, ?_⟩,
    ⟨hheavy.1, hheavy.2, ⟨0, by norm_num [PMF.pure_apply_self, ENNReal.toReal_one]⟩, hfarHeavy⟩,
    (rareLeakVerifier_isDistIPWith 4 10).mono le_rfl (by norm_num) (by norm_num),
    (rareLeakVerifier_isStatisticalHVZK 4 10).mono_property (Set.subset_univ _),
    rareLeakVerifier_not_perfectHVZK 4 10 1000, by simp [lowTrueProperty], hfarLow⟩
  · rw [← hceil]
    exact (isolatedIP_isDistIP_and_isPerfectHVZK 4 (ε := 1 / 2) (by norm_num)).1
  · exact isolatedIP_not_maliciousZK (n := 4) (k := 6) (by omega) (by omega) _ (δ := δ) (by
      change (1 / 4 : ℝ) < 1 / 2
      norm_num)

end Cslib.DistributionTesting.Interactive
