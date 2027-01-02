/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Amplification
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# MA distribution lifting and the uniformity MA lower bound

A Merlin-Arthur (MA) distribution tester with proof complexity `p` bits (`|Proof| ≤ 2 ^ p`) and `s`
samples can be simulated without any prover using `O((p + 1) * s)` samples
[Chiesa and Gur, Theorem 2(1) and Section 5.2][ChiesaGur2018]: the induced proof-free tester
`maLiftedTester M r` draws `2 * r * M.samples` shared samples, evaluates the `r`-fold amplified
decision rule `majorityRule (M.verify π) r` for every candidate proof `π : Proof` on those shared
samples, and accepts iff some candidate proof passes. For `r = 9 * (p + 2)`, completeness is
preserved by monotonicity at the honest proof (`le_acceptProb_maLiftedTester`) and soundness follows
from a union bound over all `|Proof| ≤ 2 ^ p` proofs (`acceptProb_maLiftedTester_le_sum`,
`isTester_maLiftedTester`, `ma_lifting_to_tester`, `ma_lifting_distIP_to_tester`).

For any singleton distribution property `{q}`, hardwiring a single honest proof eliminates the
prover with zero sample blowup and no bound on `Proof` (`singleton_ma_to_tester`). Combining this
with the general-domain Paninski lower bound
`Cslib.DistributionTesting.card_le_of_isTester_uniform_of_two_le` yields Chiesa and Gur's
`Ω(√n / ε²)` MA uniformity lower bound on every domain of size `n ≥ 2`, regardless of proof length
(`uniform_ma_lower_bound`) [ChiesaGur2018, Theorem 2(2)].

Note that the ITCS 2018 conference version states Theorem 2 informally for constant proximity (the
full ECCC TR17-155 version was not consulted locally), while the Lean theorems establish explicit
quantitative `ε`-dependent bounds.

## Main definitions

* `Cslib.DistributionTesting.Interactive.maLiftedTester`: proof-free tester induced from an MA
  distribution verifier by majority amplification on shared samples and existential search over
  candidate proofs.

## Main results

* `Cslib.DistributionTesting.Interactive.le_acceptProb_maLiftedTester`,
  `Cslib.DistributionTesting.Interactive.acceptProb_maLiftedTester_le_sum`: completeness lower bound
  and union-bound soundness upper bound for `maLiftedTester`.
* `Cslib.DistributionTesting.Interactive.isTester_maLiftedTester`: general MA-to-BPP lifting for
  arbitrary error `δ ≤ 1 / 2` and repetition count `r`.
* `Cslib.DistributionTesting.Interactive.ma_lifting_to_tester`,
  `Cslib.DistributionTesting.Interactive.ma_lifting_distIP_to_tester`: Chiesa-Gur Theorem 2(1),
  lifting any `p`-bit, `s`-sample MA tester (or one-message distribution IP) to a proof-free
  `18 * (p + 2) * s`-sample `IsTester`.
* `Cslib.DistributionTesting.Interactive.singleton_ma_to_tester`: zero-blowup prover elimination
  for any singleton property `{q}`.
* `Cslib.DistributionTesting.Interactive.uniform_ma_lower_bound`: Chiesa-Gur Theorem 2(2),
  proving `|α| ≤ 810 * s ^ 2 * ε ^ 4` for every MA uniformity tester on `|α| ≥ 2` at `ε ≤ 1 / 2`.

## References

* [A. Chiesa, T. Gur, *Proofs of Proximity for Distribution Testing*, ITCS 2018, LIPIcs Vol. 94,
  Art. 53, pp. 53:1-53:14, Theorem 2 (p. 53:4) and Section 5.2 (p. 53:9)][ChiesaGur2018].
* [L. Paninski, *A coincidence-based test for uniformity given very sparsely sampled discrete
  data*][Paninski2008].

Reuses `CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound`
(author: Karn Seth), and
`CslibFrontier.Computability.PropertyTesting.Distribution.Interactive.Amplification`,
`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`,
`CslibFrontier.Probability.PMF.Bool`, `CslibFrontier.Probability.PMF.ToReal`,
`CslibFrontier.Tactic.ENNRealToReal`, and `CslibFrontier.Tactic.LinarithCast`
(author: Samuel Schlesinger).
-/

public section

namespace Cslib.DistributionTesting.Interactive

open Cslib.Probability.PMF

universe u v

variable {α : Type u}

/-! ### Shared-sample MA lifting to proof-free testers -/

/-- Proof-free tester induced from an MA distribution verifier `M` on finite `Proof`: on
`2 * r * M.samples` shared samples `x`, evaluate `majorityRule (M.verify π) r x` independently for
each `π : Proof` and accept iff some proof is accepted. -/
@[expose] noncomputable def maLiftedTester {Proof : Type} [Fintype Proof]
    (M : MADistVerifier α Proof) (r : ℕ) : (Fin (2 * r * M.samples) → α) → PMF Bool :=
  fun x => (pi fun π : Proof => majorityRule (M.verify π) r x).map
    fun v => decide (∃ π : Proof, v π = true)

/-- **Completeness monotonicity for `maLiftedTester`**: the induced proof-free tester accepts `p`
with probability at least the `r`-amplified MA acceptance probability of any fixed proof `π`. -/
theorem le_acceptProb_maLiftedTester {Proof : Type} [Fintype Proof]
    (M : MADistVerifier α Proof) (r : ℕ) (p : PMF α) (π : Proof) :
    (M.amplify r).acceptProb p π ≤ Cslib.DistributionTesting.acceptProb (maLiftedTester M r) p := by
  rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq,
    Cslib.DistributionTesting.acceptProb_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
  have hpt : (majorityRule (M.verify π) r x) true ≤ (maLiftedTester M r x) true := by
    calc (majorityRule (M.verify π) r x) true
        = ((pi fun π' : Proof => majorityRule (M.verify π') r x).map fun v => v π) true := by
          rw [pi_map_eval]
      _ ≤ (maLiftedTester M r x) true :=
          map_true_mono _ fun v _ hv => decide_eq_true ⟨π, hv⟩
  exact hpt

/-- **Union-bound soundness for `maLiftedTester`**: the induced proof-free tester accepts `p` with
probability at most the sum of the `r`-amplified MA acceptance probabilities over all proofs. -/
theorem acceptProb_maLiftedTester_le_sum {Proof : Type} [Fintype Proof]
    (M : MADistVerifier α Proof) (r : ℕ) (p : PMF α) :
    Cslib.DistributionTesting.acceptProb (maLiftedTester M r) p ≤
      ∑ π : Proof, (M.amplify r).acceptProb p π := by
  have hle : ((iid p (2 * r * M.samples)).bind (maLiftedTester M r)) true ≤
      ∑ π : Proof, ((iid p (2 * r * M.samples)).bind (majorityRule (M.verify π) r)) true := by
    simp only [PMF.bind_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_le_tsum fun x => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    have hunion : (maLiftedTester M r x) true ≤
        ∑ π : Proof,
          ((pi fun π' : Proof => majorityRule (M.verify π') r x).map fun v => v π) true :=
      map_true_le_sum _ Finset.univ fun v _ hv => by
        obtain ⟨π, hπ⟩ := of_decide_eq_true hv
        exact ⟨π, Finset.mem_univ π, hπ⟩
    simpa only [pi_map_eval] using hunion
  rw [Cslib.DistributionTesting.acceptProb_eq]
  simp_rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
  ennreal_to_real using hle

/-- General MA-to-tester lifting: if `M` is an MA tester with symmetric error `δ ≤ 1 / 2` and
`|Proof| * (4 * δ * (1 - δ)) ^ r ≤ 1 / 3`, then `maLiftedTester M r` is a proof-free `IsTester`
for `P` at proximity `ε`. -/
theorem isTester_maLiftedTester [Fintype α] {Proof : Type} [Fintype Proof]
    {M : MADistVerifier α Proof} {P : Set (PMF α)} {ε δ : ℝ}
    (hM : IsMADistTester M P ε (1 - δ) δ) (hδ : δ ≤ 1 / 2) {r : ℕ}
    (hcard : (Fintype.card Proof : ℝ) * (4 * δ * (1 - δ)) ^ r ≤ 1 / 3) :
    Cslib.DistributionTesting.IsTester (maLiftedTester M r) P ε where
  accept p hp := by
    obtain ⟨π, hπ⟩ := (hM.amplify hδ r).complete p hp
    have hδ0 : 0 ≤ δ := by
      obtain ⟨π₀, hπ₀⟩ := hM.complete p hp
      have hle1 : M.acceptProb p π₀ ≤ 1 := by
        rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
        exact toReal_apply_le_one _ true
      linarith
    have hpow_nn : 0 ≤ (4 * δ * (1 - δ)) ^ r := pow_nonneg (by nlinarith) r
    have h1 : (1 : ℝ) ≤ Fintype.card Proof :=
      Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨π⟩)
    have hpow_le : (4 * δ * (1 - δ)) ^ r ≤ 1 / 3 :=
      (le_mul_of_one_le_left hpow_nn h1).trans hcard
    exact (by linarith : (2 / 3 : ℝ) ≤ 1 - (4 * δ * (1 - δ)) ^ r).trans
      (hπ.trans (le_acceptProb_maLiftedTester M r p π))
  reject p hfar := by
    refine (acceptProb_maLiftedTester_le_sum M r p).trans ?_
    calc ∑ π : Proof, (M.amplify r).acceptProb p π
        ≤ ∑ _π : Proof, (4 * δ * (1 - δ)) ^ r :=
          Finset.sum_le_sum fun π _ => (hM.amplify hδ r).sound p hfar π
      _ = (Fintype.card Proof : ℝ) * (4 * δ * (1 - δ)) ^ r := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 / 3 := hcard

/-- **Chiesa-Gur MA lifting theorem** [ChiesaGur2018, Theorem 2(1), p. 53:4]: every MA distribution
tester with proof complexity at most `p` bits (`HasCommBound [.prover Proof] p`) and `s` samples
induces a proof-free `IsTester` using `18 * (p + 2) * s` samples (`O((p + 1) * s)`). -/
theorem ma_lifting_to_tester [Fintype α] {Proof : Type} {M : MADistVerifier α Proof}
    {P : Set (PMF α)} {ε : ℝ} {p : ℕ}
    (hcomm : HasCommBound [.prover Proof] p)
    (hM : IsMADistTester M P ε (2 / 3) (1 / 3)) :
    ∃ T : (Fin (18 * (p + 2) * M.samples) → α) → PMF Bool,
      Cslib.DistributionTesting.IsTester T P ε := by
  have : Finite Proof :=
    have := hcomm.finite
    Finite.of_injective (·, ()) fun _ _ h => (Prod.mk.inj h).1
  let : Fintype Proof := Fintype.ofFinite Proof
  have hcardN : Fintype.card Proof ≤ 2 ^ p := by
    have h1 := hcomm.card_le
    change Nat.card (Proof × Unit) ≤ 2 ^ p at h1
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_unique, mul_one] using h1
  let r : ℕ := 9 * (p + 2)
  have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r ≤ Real.exp (-((p : ℝ) + 2)) := by
    have hrew : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 1 - 1 / 9 := by norm_num
    rw [hrew]
    exact Real.one_sub_pow_le_exp (by norm_num) (by
      dsimp only [r]
      cast_linarith)
  have hcard : (Fintype.card Proof : ℝ) * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r ≤ 1 / 3 := by
    have hcardR : (Fintype.card Proof : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hcardN
    calc (Fintype.card Proof : ℝ) * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r
        ≤ Real.exp p * Real.exp (-((p : ℝ) + 2)) :=
          mul_le_mul (hcardR.trans (Real.two_pow_le_exp p)) hpow (by positivity)
            (Real.exp_pos _).le
      _ = Real.exp (-2) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ 1 / 3 := Real.exp_neg_two_le_one_third
  have hM' : IsMADistTester M P ε (1 - 1 / 3) (1 / 3) := by
    simpa only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] using hM
  have hsamp : 2 * r * M.samples = 18 * (p + 2) * M.samples := by
    dsimp only [r]
    ring
  rw [← hsamp]
  exact ⟨maLiftedTester M r, isTester_maLiftedTester hM' (by norm_num) hcard⟩

/-- One-message distribution interactive proof form of Chiesa-Gur MA lifting: every `p`-bit,
`s`-sample `DistVerifier α [.prover Proof]` induces a proof-free `18 * (p + 2) * s`-sample
`IsTester`. -/
theorem ma_lifting_distIP_to_tester [Fintype α] {Proof : Type}
    {V : DistVerifier.{u, v} α [.prover Proof]} {P : Set (PMF α)} {ε : ℝ} {p : ℕ}
    (hcomm : HasCommBound [.prover Proof] p)
    (hV : IsDistIP V P ε (2 / 3) (1 / 3)) :
    ∃ T : (Fin (18 * (p + 2) * V.samples) → α) → PMF Bool,
      Cslib.DistributionTesting.IsTester T P ε :=
  ma_lifting_to_tester hcomm ((isDistIP_prover_iff_isMADistTester V P ε (2 / 3) (1 / 3)).mp hV)

/-! ### Singleton prover elimination and the uniformity MA lower bound -/

/-- **Zero-blowup prover elimination for singleton properties**: every MA distribution tester for a
singleton property `{q}` yields a proof-free `IsTester` with the exact same sample count and no
assumption on `Proof` (hardwiring one honest proof for `q`). -/
theorem singleton_ma_to_tester [Fintype α] {Proof : Type} {M : MADistVerifier α Proof}
    {q : PMF α} {ε : ℝ} (hM : IsMADistTester M {q} ε (2 / 3) (1 / 3)) :
    ∃ T : (Fin M.samples → α) → PMF Bool, Cslib.DistributionTesting.IsTester T {q} ε := by
  obtain ⟨π, hπ⟩ := hM.complete q (Set.mem_singleton_self q)
  rw [MADistVerifier.acceptProb_eq] at hπ
  refine ⟨M.verify π, ⟨fun p hp => ?_, fun p hfar => ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hp]
    exact hπ
  · simpa only [MADistVerifier.acceptProb_eq] using hM.sound p hfar π

/-- **Chiesa-Gur MA uniformity lower bound** [ChiesaGur2018, Theorem 2(2), p. 53:4]: on any finite
domain `α` of size `n ≥ 2`, every MA uniformity tester at proximity `ε ≤ 1 / 2` satisfies
`n ≤ 810 * s ^ 2 * ε ^ 4` (`s = Ω(√n / ε²)`), regardless of proof size. -/
theorem uniform_ma_lower_bound [Fintype α] [Nonempty α] (h2 : 2 ≤ Fintype.card α)
    {Proof : Type} {M : MADistVerifier α Proof} {ε : ℝ}
    (hM : IsMADistTester M {uniformOfFintype α} ε (2 / 3) (1 / 3)) (hε : ε ≤ 1 / 2) :
    (Fintype.card α : ℝ) ≤ 810 * (M.samples : ℝ) ^ 2 * ε ^ 4 := by
  obtain ⟨T, hT⟩ := singleton_ma_to_tester hM
  exact Cslib.DistributionTesting.card_le_of_isTester_uniform_of_two_le h2 hT hε

/-! ### Non-vacuity and concrete-parameter witnesses -/

/-- Concrete-parameter witness: on `Bool` (`|Bool| = 2`), every MA uniformity tester at `ε = 1 / 2`
requires at least `1` sample regardless of `Proof`. -/
private example {Proof : Type} {M : MADistVerifier Bool Proof}
    (hM : IsMADistTester M {uniformOfFintype Bool} (1 / 2) (2 / 3) (1 / 3)) :
    1 ≤ M.samples := by
  have h := uniform_ma_lower_bound (by decide) hM (le_refl (1 / 2))
  rw [Fintype.card_bool] at h
  by_contra hlt
  have h0 : M.samples = 0 := by omega
  rw [h0] at h
  norm_num at h

/-- Non-vacuity witness: lifting a 1-sample, 0-proof-bit MA tester for `{PMF.pure false}` on `Bool`
at `ε = 2 / 3` produces a proof-free `IsTester` using `36` samples. -/
private example :
    ∃ T : (Fin 36 → Bool) → PMF Bool,
      Cslib.DistributionTesting.IsTester T {PMF.pure false} (2 / 3) := by
  let M : MADistVerifier Bool Unit := ⟨1, fun _ x => PMF.pure !(x 0)⟩
  have hacc (p : PMF Bool) : M.acceptProb p () = (p false).toReal := by
    rw [MADistVerifier.acceptProb_eq, Cslib.DistributionTesting.acceptProb_eq]
    simp [M, iid, PMF.bind_apply]
  have hM : IsMADistTester M {PMF.pure false} (2 / 3) (2 / 3) (1 / 3) := by
    refine ⟨fun p hp => ⟨(), ?_⟩, fun p hfar _ => ?_⟩
    · rw [Set.mem_singleton_iff.mp hp, hacc]
      simp
      norm_num
    · have hdist : 2 / 3 ≤ dist p (PMF.pure false) := hfar (PMF.pure false) rfl
      have hd : dist p (PMF.pure false) = 1 - (p false).toReal := by
        simp only [dist_eq, Fintype.sum_bool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          ENNReal.toReal_zero, sub_zero, ENNReal.toReal_one, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonpos (sub_nonpos.mpr (toReal_apply_le_one p false))]
        linarith [toReal_true_add_toReal_false p]
      linarith [hacc p]
  have hcomm : HasCommBound [.prover Unit] 0 := by
    simpa only [add_zero] using hasCommBound_nil.cons (t := .prover Unit) inferInstance (by simp)
  exact ma_lifting_to_tester hcomm hM

end Cslib.DistributionTesting.Interactive
