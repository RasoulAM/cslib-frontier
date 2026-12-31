/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Protocols.ThresholdPRF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.DyadicAbsorption
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete bounds and attack witnesses for word-level threshold DDH-PRF

This module supplies concrete `WithinDDHControl` reduction bounds, a nontrivial `< 1`
parameter regime, and explicit over-threshold / fixed-group attack witnesses on top of
`CslibFrontier.Crypto.Protocols.ThresholdPRF.Security` (original formalization in the ROM with
static corruptions, trusted dealing, no DKG, and no Chaum-Pedersen DLEQ proofs; `#5684` and `#5770`
track DKG and DLEQ extensions):

* **Concrete error surface (`thresholdPRFWordError`, `thresholdPRFWordError_mono`,
  `thresholdPRFWordError_lt_one`)**: accumulates the DDH error `εDDH`, expected inverse group
  order `invOrder` (bounded by `10 * εDDH n B₀` under finite-control DDH, accounting for `5`
  expected-inverse-order steps), exponent-sampling slack `2 / 2 ^ n`, and ROM query-rerandomization
  slack `4 * q / 2 ^ (n + mLen)`, together with monotonicity and an explicit `< 1` regime.
* **Existential finite-control `WithinDDHControl` transfers
  (`advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`,
  `advantage_thresholdPRFWord_le_of_ddhControlWithin`)**: track finite-control DDH distinguishers
  via `WithinDDHControl` while PRF adversaries remain in `IsOraclePPT` (`#4088` and `#5285` track
  oracle-machine finite-control bounds separately, so neither theorem supplies an explicit
  `t`-budget overhead map or `Game.IndistinguishableWithin` conclusion). Both hoist `B₀` outside
  `parties`, `corrupt`, `A`, `setup`, `εDDH`, and `threshold` (eliminating `5 * expectedInvOrder`
  via `expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin`), and hoist existential
  per-`A` `B` outside `setup`, `εDDH`, `hDDH`, and `threshold`. Explicit query-count and
  descriptor-length schedules `(q, mLen)` apply only to
  `advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`, whereas
  `advantage_thresholdPRFWord_le_of_ddhControlWithin` hoists `(C, deg)` outside `setup`, `εDDH`,
  `hDDH`, and `threshold`, where `C * (n + 1) ^ deg` (`C` absorbing `(|d| + 1) ^ deg ≤ K * 2 ^ |d|`
  into `2 ^ (n + |d|)`) is an existential post-absorption error-numerator polynomial rather than a
  standalone query-count bound on `A`. Both transfers require the static-corruption validity
  assumptions on `corrupt d` (`(corrupt d).length = threshold d`, `∀ x ∈ corrupt d, 1 ≤ x < order`,
  and `(corrupt d).Nodup`).
* **Over-threshold coalition break (`thresholdPRFOverThresholdDistinguisher`,
  `one_sub_expected_inv_pred_order_le_advantage_thresholdPRFWord_overThreshold`,
  `not_indistinguishable_thresholdPRFWord_of_overThreshold`)**: `2`-query uniform strict
  oracle-PPT adversary witnessing advantage `≥ 1 - expectedInvPredOrder` (`≥ 1 / 2`) whenever
  `threshold d < (corrupt d).length` with validated duplicate-free `corrupt d` and a
  polynomial-time validated honest party `iStar d ∈ parties d` outside `corrupt d`.
* **Zero-hash attack elimination (`thresholdPRFZeroHashDistinguisher`,
  `advantage_thresholdPRFWord_zeroHash_eq_zero`)**: the `2`-query zero-hash distinguisher testing
  for `H([]) = 0` now achieves exact advantage `0` unconditionally across all setups and party
  schedules because the random oracle maps into `G \ {0}`.
* **Fixed-group generator-hash lower-bound and refutation witness
  (`thresholdPRFGenHashDistinguisher`, `advantage_thresholdPRFWord_genHash_pure_ge`,
  `not_indistinguishable_thresholdPRFWord_of_fixedGroup`)**: `2`-query uniform strict oracle-PPT
  adversary querying `.hash []` and `.partialEval (iStar d, [])` and testing whether `H([]) = g`
  and the partial reply matches `vk_{iStar d}` (extracted from `inp.verificationKeys`), attaining
  advantage at least `((F.order d₀ - 2 : ℕ) : ℝ≥0) / ((F.order d₀ - 1 : ℕ) : ℝ≥0) ^ 2` on any fixed
  group `d₀` with validated honest party `iStar d₀ ∈ parties d₀` outside `corrupt d₀` (strictly
  positive whenever `2 < F.order d₀`, refuting fixed-group asymptotic security).

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError`: concrete word-level threshold
  DDH-PRF error formula.
* `Cslib.Crypto.Protocols.ThresholdPRF.expectedInvPredOrder`: `ℝ≥0`-valued expected inverse
  reduced group order `E_{d ← setup n}[1 / (F.order d - 1)]`.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFOverThresholdDistinguisher`: `2`-query attack
  adversary for over-threshold corruptions.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFZeroHashDistinguisher`: `2`-query zero-hash
  distinguisher (now yielding exact advantage `0`).
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFGenHashDistinguisher`: `2`-query generator-hash
  fixed-group attack distinguisher.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError_mono`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError_lt_one`: monotonicity and `< 1` regime
  for `thresholdPRFWordError`.
* `Protocols.ThresholdPRF.advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`:
  hoisted query-bounded existential finite-control `WithinDDHControl` reduction bound.
* `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWord_le_of_ddhControlWithin`: hoisted
  existential finite-control `WithinDDHControl` reduction bound.
* `Cslib.Crypto.Protocols.ThresholdPRF.isQueryBounded_thresholdPRFOverThresholdDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.isOraclePPT_thresholdPRFOverThresholdDistinguisher`:
  `2`-query and uniform strict oracle-PPT witnesses for `thresholdPRFOverThresholdDistinguisher`.
* `ThresholdPRF.one_sub_expected_inv_pred_order_le_advantage_thresholdPRFWord_overThreshold`:
  concrete over-threshold coalition break.
* `Cslib.Crypto.Protocols.ThresholdPRF.not_indistinguishable_thresholdPRFWord_of_overThreshold`:
  asymptotic over-threshold coalition refutation.
* `Cslib.Crypto.Protocols.ThresholdPRF.isQueryBounded_thresholdPRFZeroHashDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.isOraclePPT_thresholdPRFZeroHashDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWord_zeroHash_eq_zero`: `2`-query,
  uniform strict oracle-PPT, and exact zero-advantage witnesses for
  `thresholdPRFZeroHashDistinguisher`.
* `Cslib.Crypto.Protocols.ThresholdPRF.isQueryBounded_thresholdPRFGenHashDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.isOraclePPT_thresholdPRFGenHashDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWord_genHash_pure_ge`,
  `Cslib.Crypto.Protocols.ThresholdPRF.not_indistinguishable_thresholdPRFWord_of_fixedGroup`:
  fixed-group total-advantage lower bound and asymptotic refutation for odd-prime groups.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 / Definition 10.8),
  Section 10.11 (Exercise 10.8), Section 22.1.1 (Lemma 22.1 / Corollary 22.2), and
  Section 22.5.2.
* Historical context: M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and
  KDCs*, EUROCRYPT 1999 (cited for bibliographic attribution; no numbered theorem claim).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete error surface and nontrivial `< 1` regime -/

/-- Explicit concrete security error of the word-level ROM threshold DDH-PRF game
(`thresholdPRFWordRealGame` vs `thresholdPRFWordIdealGame`), accumulating the DDH distinguishing
error `εDDH`, the expected inverse group order contribution `invOrder` (bounded by `10 * εDDH₀`
under finite-control DDH), the statistical exponent-sampling slack `2 / 2 ^ n`, and the ROM
query-rerandomization slack `4 * q / 2 ^ (n + mLen)` for at most `q` oracle queries over group
descriptions of length at least `mLen`. -/
@[expose] noncomputable def thresholdPRFWordError (q mLen n : ℕ) (invOrder εDDH : ℝ≥0) : ℝ≥0 :=
  εDDH + invOrder + 2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)

/-- Monotonicity of `thresholdPRFWordError`: non-decreasing in `(q, invOrder, εDDH)` and
non-increasing in `(mLen, n)`. -/
theorem thresholdPRFWordError_mono {q₁ q₂ m₁ m₂ n₁ n₂ : ℕ} {inv₁ inv₂ ε₁ ε₂ : ℝ≥0}
    (hq : q₁ ≤ q₂) (hm : m₂ ≤ m₁) (hn : n₂ ≤ n₁) (hinv : inv₁ ≤ inv₂) (hε : ε₁ ≤ ε₂) :
    thresholdPRFWordError q₁ m₁ n₁ inv₁ ε₁ ≤ thresholdPRFWordError q₂ m₂ n₂ inv₂ ε₂ := by
  unfold thresholdPRFWordError
  have hpow1 : (2 : ℝ≥0) ^ n₂ ≤ 2 ^ n₁ := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpow2 : (2 : ℝ≥0) ^ (n₂ + m₂) ≤ 2 ^ (n₁ + m₁) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add hn hm)
  have h1 : (2 : ℝ≥0) / 2 ^ n₁ ≤ 2 / 2 ^ n₂ :=
    div_le_div_of_nonneg_left zero_le (by positivity) hpow1
  have h2 : 4 * (q₁ : ℝ≥0) / 2 ^ (n₁ + m₁) ≤ 4 * (q₂ : ℝ≥0) / 2 ^ (n₂ + m₂) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow2
  exact add_le_add (add_le_add (add_le_add hε hinv) h1) h2

/-- Explicit nontrivial (`< 1`) parameter regime for `thresholdPRFWordError`: whenever the
statistical slack parameters satisfy `4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)` and the computational
terms satisfy `invOrder + εDDH ≤ 1 / 2`, the total concrete error stays strictly below `1`. -/
theorem thresholdPRFWordError_lt_one {q mLen n : ℕ} {invOrder εDDH : ℝ≥0}
    (hstat : 4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)) (hcomp : invOrder + εDDH ≤ 1 / 2) :
    thresholdPRFWordError q mLen n invOrder εDDH < 1 := by
  have hhalf : (2 : ℝ≥0) / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hpow : (2 : ℝ) ^ (n + mLen) = 2 ^ n * 2 ^ mLen := by rw [pow_add]
    have hmpos : (0 : ℝ) < 2 ^ mLen := by positivity
    have hnmpos : (0 : ℝ) < 2 ^ (n + mLen) := by positivity
    rw [show (2 : ℝ) / 2 ^ n = 2 * 2 ^ mLen / 2 ^ (n + mLen) by
      rw [hpow, mul_div_mul_right _ _ hmpos.ne'], ← add_div, div_lt_div_iff₀ hnmpos (by norm_num)]
    exact_mod_cast (by omega : (2 * 2 ^ mLen + 4 * q) * 2 < 1 * 2 ^ (n + mLen))
  have hsum : thresholdPRFWordError q mLen n invOrder εDDH =
      (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) := by
    unfold thresholdPRFWordError
    ring
  rw [hsum]
  calc
    (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) < 1 / 2 + 1 / 2 :=
      add_lt_add_of_le_of_lt hcomp hhalf
    _ = 1 := by norm_num

/-! ### Finite-control `WithinDDHControl` concrete bounds -/

private theorem advantage_thresholdPRFWord_le_of_bound_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
      (corrupt d).Nodup)
    (A : ThresholdPRFWordAdversary F)
    {B B₀ : ControlTime.ControlProfile}
    (hwB : ∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A))
    (hwB₀ : ∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F))
    (Q : ℕ → F.Desc → ℕ) (q mLen : ℕ → ℕ)
    (hQ : ∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length ≤ (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (Q n d))
    (hε : ∀ n, ∀ d ∈ (setup n).support,
      (2 * (Q n d : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤
        (2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) (n : ℕ) :
    Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
      thresholdPRFWordError (q n) (mLen n) n (10 * εDDH n B₀) (εDDH n B) := by
  have hbase :=
    advantage_thresholdPRFWordRealGame_idealGame_le F setup parties threshold corrupt A n
      (Q n) ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) (hvalid n) (hQ n) (hε n)
  have hddh : Game.advantage (F.ddhRealGame setup (thresholdPRFToDDHWord F parties corrupt A) n)
      (F.ddhRandomGame setup (thresholdPRFToDDHWord F parties corrupt A) n) ≤ εDDH n B :=
    hDDH n B _ (hwB n)
  have hinv := F.expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin hDDH (hwB₀ n)
  have hinv5 : 5 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 10 * εDDH n B₀ := by
    calc 5 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
        ≤ 5 * (2 * εDDH n B₀) := mul_le_mul_of_nonneg_left hinv zero_le
      _ = 10 * εDDH n B₀ := by ring
  have hslack : 2 * ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) =
      4 * (q n : ℝ≥0) / 2 ^ (n + mLen n) := by
    rw [mul_div_assoc', ← mul_assoc]
    norm_num
  refine hbase.trans ?_
  unfold thresholdPRFWordError
  rw [hslack]
  gcongr

/-- **Existential query-bounded finite-control threshold DDH-PRF bound under `WithinDDHControl`**
(intermediate step toward `#4088` and `#5285`): hoists a fixed polynomially bounded profile `B₀`
realizing `PrimeOrderGroupFamily.ddhZeroDistinguisher F` outside all setup, schedule, and adversary
parameters, and, for each PRF adversary `A` (which remains in `IsOraclePPT`), chooses existentially
after `A` a polynomially bounded profile `B` realizing `thresholdPRFToDDHWord F parties corrupt A`
outside `setup`, `εDDH`, `threshold`, `q`, and `mLen` (no explicit `t`-budget overhead map from the
resources of `A` to `B` and no `Game.IndistinguishableWithin` conclusion; oracle-machine
finite-control bounds are tracked in `#4088` and `#5285`). -/
theorem advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin
    {F : PrimeOrderGroupFamily} :
    ∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ {parties corrupt : F.Desc → List ℕ},
        ComputableInPolyTime parties F.encDesc (encList encNat) →
        ComputableInPolyTime corrupt F.encDesc (encList encNat) →
        ∀ {A : ThresholdPRFWordAdversary F}, A.IsOraclePPT →
          ∃ B : ControlTime.ControlProfile,
            PolynomiallyBounded B.profile ∧
            (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
            ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
              Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
                F.WithinDDHControl εDDH →
              ∀ {threshold : F.Desc → ℕ},
                (∀ n, ∀ d ∈ (setup n).support,
                  (corrupt d).length = threshold d ∧
                  (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
                  (corrupt d).Nodup) →
                ∀ {q mLen : ℕ → ℕ},
                  (∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
                    inp.secParam = n → inp.groupParameters = d →
                    inp.corruptShares.length = (corrupt d).length →
                    (∀ c ∈ inp.corruptShares, c < F.order d) →
                    inp.verificationKeys.length ≤ (parties d).length →
                    (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
                    ProbOracleComp.IsQueryBounded (A inp) (q n)) →
                  (∀ n, ∀ d ∈ (setup n).support, mLen n ≤ (F.encDesc d).length) →
                  ∀ n, Game.advantage
                    (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
                    (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
                    thresholdPRFWordError (q n) (mLen n) n (10 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨B₀, hB₀, hwB₀⟩ := F.exists_withinDDHControl_ddhZeroDistinguisher
  refine ⟨B₀, hB₀, hwB₀, fun {_ _} hparties hcorrupt A hA => ?_⟩
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  refine ⟨B, hB, hwB, fun {_ _} hDDH {_} hvalid {q mLen} hq hm n => ?_⟩
  refine advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hvalid A hwB hwB₀
    (fun m _ => q m) q mLen hq (fun m d hd => ?_) n
  have hpow : 2 ^ (m + mLen m) ≤ 2 ^ (m + (F.encDesc d).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (hm m d hd) m)
  exact div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hpow)

/-- **Existential finite-control threshold DDH-PRF bound under `WithinDDHControl`** (intermediate
step toward `#4088` and `#5285`): hoists `B₀` outside all setup, schedule, and adversary
parameters, and, for each PRF adversary `A` (which remains in `IsOraclePPT`), hoists existential
post-absorption error-numerator parameters `(C, deg)` (`C * (n + 1) ^ deg`, absorbing descriptor
length into `2 ^ (n + |d|)`) and `ControlProfile` `B` (for `thresholdPRFToDDHWord`, chosen
existentially after `A`) outside `setup`, `εDDH`, `hDDH`, and `threshold` (no explicit `t`-budget
overhead map, query schedule on `A`, or `Game.IndistinguishableWithin` conclusion; oracle-machine
finite-control bounds are tracked in `#4088` and `#5285`). -/
theorem advantage_thresholdPRFWord_le_of_ddhControlWithin
    {F : PrimeOrderGroupFamily} :
    ∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ {parties corrupt : F.Desc → List ℕ},
        ComputableInPolyTime parties F.encDesc (encList encNat) →
        ComputableInPolyTime corrupt F.encDesc (encList encNat) →
        ∀ {A : ThresholdPRFWordAdversary F}, A.IsOraclePPT →
          ∃ C deg : ℕ, ∃ B : ControlTime.ControlProfile,
            PolynomiallyBounded B.profile ∧
            (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
            ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
              Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
                F.WithinDDHControl εDDH →
              ∀ {threshold : F.Desc → ℕ},
                (∀ n, ∀ d ∈ (setup n).support,
                  (corrupt d).length = threshold d ∧
                  (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
                  (corrupt d).Nodup) →
                ∀ n, Game.advantage
                  (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
                  (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
                  thresholdPRFWordError (C * (n + 1) ^ deg) 0 n (10 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨B₀, hB₀, hwB₀⟩ := F.exists_withinDDHControl_ddhZeroDistinguisher
  refine ⟨B₀, hB₀, hwB₀, fun {_ _} hparties hcorrupt A hA => ?_⟩
  obtain ⟨C, deg, hQ⟩ := exists_query_poly_bound F hparties hcorrupt hA
  obtain ⟨K, hK⟩ := exists_mul_pow_div_two_pow_add_le deg
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  refine ⟨C * K, deg, B, hB, hwB, fun {_ _} hDDH {_} hvalid n => ?_⟩
  refine advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hvalid A hwB hwB₀
    (fun m d => C * (m + (F.encDesc d).length + 1) ^ deg)
    (fun m => C * K * (m + 1) ^ deg) (fun _ => 0)
    (fun m d _ => hQ m d) (fun m d _ => ?_) n
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, add_zero] using
    hK (2 * C) m (F.encDesc d).length

/-! ### Shared two-query distinguishing infrastructure -/

private noncomputable def twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool) :
    ThresholdPRFWordAdversary F := fun inp => do
  let cap := F.elemLenBound inp.groupParameters
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar inp.groupParameters, []))
  return pred inp hWord pWord

private theorem isQueryBounded_twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (twoQueryThresholdPRF F iStar pred inp) 2 := by
  have hq : ∀ op req, (List.take (F.elemLenBound inp.groupParameters) <$>
      ProbOracleComp.query (spec := fun _ : ThresholdPRFOp × List Bool => List Bool)
        (op, req)).IsQueryBounded 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have h1 := OracleComp.IsCostBounded.bind (hq .hash []) fun hWord =>
    OracleComp.IsCostBounded.bind
      (hq .partialEval (encProd encNat encBits (iStar inp.groupParameters, [])))
      fun pWord => OracleComp.IsCostBounded.pure (pred inp hWord pWord) 0
  exact h1.mono (by norm_num)

private theorem isOraclePPT_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    {pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool}
    (hpred : ComputableInPolyTime
      (fun z : (ThresholdPRFWordInput F × List Bool) × List Bool => pred z.1.1 z.1.2 z.2)
      (encProd (encProd (encThresholdPRFWordInput F) encBits) encBits) encBool) :
    (twoQueryThresholdPRF F iStar pred).IsOraclePPT := by
  have hd : ComputableInPolyTime (fun inp : ThresholdPRFWordInput F => inp.groupParameters)
      (encThresholdPRFWordInput F) F.encDesc := by
    realize_ppt
  have hcap : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => F.elemLenBound inp.groupParameters)
      (encThresholdPRFWordInput F) encUnary :=
    F.computableInPolyTime_elemLenBound hd
  have hreq1 : ComputableInPolyTime (fun _ : ThresholdPRFWordInput F => ([] : List Bool))
      (encThresholdPRFWordInput F) encBits := by
    realize_ppt
  have hq1 : IsOraclePPTOn (encThresholdPRFWordInput F) encBits
      (fun inp : ThresholdPRFWordInput F =>
        List.take (F.elemLenBound inp.groupParameters) <$>
          ProbOracleComp.query (ThresholdPRFOp.hash, [])) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.hash hreq1 hcap
  let encMid := encProd (encThresholdPRFWordInput F) encBits
  have hfst : ComputableInPolyTime (fun p : ThresholdPRFWordInput F × List Bool => p.1)
      encMid (encThresholdPRFWordInput F) :=
    ComputableInPolyTime.fst _ _
  have hreq2 : ComputableInPolyTime
      (fun p : ThresholdPRFWordInput F × List Bool =>
        encProd encNat encBits (iStar p.1.groupParameters, []))
      encMid encBits :=
    ComputableInPolyTime.encoding_comp
      ((hiStar.comp (hd.comp hfst)).prod (ComputableInPolyTime.const []))
  have hq2 : IsOraclePPTOn encMid encBits
      (fun p : ThresholdPRFWordInput F × List Bool =>
        List.take (F.elemLenBound p.1.groupParameters) <$>
          ProbOracleComp.query
            (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar p.1.groupParameters, []))) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.partialEval hreq2 (hcap.comp hfst)
  exact hq1.bind_with (hq2.map_with hpred)

private theorem runWith_realOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) {t : ℕ} (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d)
    (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun (α : (ZMod (F.order d))ˣ) =>
        let h := (α : ZMod (F.order d)) • F.generator d
        let s := (Shamir.Polynomial.sharingPolynomial k
          (Shamir.Polynomial.tailPolynomial t r)).eval (iStar d : ZMod (F.order d))
        pred inp (F.encode d h) (F.encode d (s • h)) := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFRealOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi_val, hi, and_self,
    decide_true, ↓reduceIte, shareAt_of_valid F inp.groupParameters k r hi_val,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun (α : (ZMod (F.order inp.groupParameters))ˣ) => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters
        ((α : ZMod (F.order inp.groupParameters)) • F.generator inp.groupParameters)) =
      F.encode inp.groupParameters
        ((α : ZMod (F.order inp.groupParameters)) • F.generator inp.groupParameters) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters
        ((Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
          (iStar inp.groupParameters : ZMod (F.order inp.groupParameters)) •
          ((α : ZMod (F.order inp.groupParameters)) • F.generator inp.groupParameters))) =
      F.encode inp.groupParameters
        ((Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
          (iStar inp.groupParameters : ZMod (F.order inp.groupParameters)) •
          ((α : ZMod (F.order inp.groupParameters)) • F.generator inp.groupParameters)) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

private theorem runWith_pairSimOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (corruptNodes : List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) (σ : List ℕ) (randPair : PMF (F.Carrier d × F.Carrier d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d)
    (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d) :
    (ProbOracleComp.runWith
      (thresholdPRFPairSimOracle F d (parties d) corruptNodes σ randPair)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      randPair.map fun hy =>
        let reply :=
          if F.encode d hy.1 == F.encode d 0 then F.encode d 0
          else F.encode d (F.lagrangeCombine d (iStar d)
            ((0, hy.2) :: (corruptNodes.zip σ).map
              fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1)))
        pred inp (F.encode d hy.1) reply := by
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFPairSimOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi_val, hi, and_self,
    decide_true, ↓reduceIte, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind,
    PMF.map, Function.comp_def, Prod.map, id_eq, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun hy => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters hy.1) = F.encode inp.groupParameters hy.1 :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (if F.encode inp.groupParameters hy.1 == F.encode inp.groupParameters 0 then
        F.encode inp.groupParameters 0
      else F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: (corruptNodes.zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1)))) =
      (if F.encode inp.groupParameters hy.1 == F.encode inp.groupParameters 0 then
        F.encode inp.groupParameters 0
      else F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: (corruptNodes.zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1)))) := by
    split_ifs <;> exact List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

private theorem lagrangeWeightNat_cons_zero_ne_zero (q : ℕ) [Fact q.Prime] (nodes : List ℕ)
    (iStar : ℕ) (hnot : (iStar : ZMod q) ∉ nodes.map (Nat.cast : ℕ → ZMod q)) :
    (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: nodes) 0 iStar : ZMod q) ≠ 0 := by
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast, List.map_cons, List.prod_cons, Nat.cast_zero]
  simp only [↓reduceIte, one_mul, ne_eq, List.prod_eq_zero_iff, List.mem_map,
    not_exists, not_and]
  intro j hj hzero
  by_cases hj0 : (j : ZMod q) = 0
  · simp [hj0] at hzero
  · have hzero' : ((iStar : ZMod q) - j) / (0 - (j : ZMod q)) = 0 := by
      simpa [hj0] using hzero
    rcases div_eq_zero_iff.mp hzero' with h | h
    · rw [sub_eq_zero] at h
      exact hnot (List.mem_map.mpr ⟨j, hj, h.symm⟩)
    · rw [zero_sub, neg_eq_zero] at h
      exact hj0 h

private theorem encode_unit_smul_generator_beq_zero (F : PrimeOrderGroupFamily) (d : F.Desc)
    [Fact (F.order d).Prime] (β : (ZMod (F.order d))ˣ) :
    (F.encode d ((β : ZMod (F.order d)) • F.generator d) == F.encode d 0) = false :=
  beq_false_of_ne fun h => by
    have h0 := F.encode_injective d h
    rw [smul_eq_zero] at h0
    exact h0.elim β.ne_zero (F.generator_ne_zero d)

/-! ### Over-threshold coalition attack witness -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary against `thresholdPRFWordRealGame` when
a coalition `corrupt d` strictly exceeds `threshold d`: queries `.hash []` for `H([])`, queries
`.partialEval` at honest party `iStar d`, Lagrange-combines `inp.corruptShares` into a single
exponent `wH` via `PrimeOrderGroupFamily.dotProductNat`, computes `F.smul (d, wH, hWord)`, and
compares with the oracle reply. -/
noncomputable def thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) : ThresholdPRFWordAdversary F :=
  fun inp => do
    let d := inp.groupParameters
    let cap := F.elemLenBound d
    let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
    let pWord ← List.take cap <$> ProbOracleComp.query
      (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
    let q := F.order d
    let nodes := corrupt d
    let wH := PrimeOrderGroupFamily.dotProductNat q
      (nodes.map fun node => PrimeOrderGroupFamily.lagrangeWeightNat q nodes node (iStar d))
      inp.corruptShares
    return (pWord == F.smul (d, wH, hWord))

private theorem thresholdPRFOverThresholdDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) :
    thresholdPRFOverThresholdDistinguisher F iStar corrupt =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let d := inp.groupParameters
        let q := F.order d
        let nodes := corrupt d
        let wH := PrimeOrderGroupFamily.dotProductNat q
          (nodes.map fun node => PrimeOrderGroupFamily.lagrangeWeightNat q nodes node (iStar d))
          inp.corruptShares
        pWord == F.smul (d, wH, hWord)) :=
  rfl

/-- `thresholdPRFOverThresholdDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) 2 := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFOverThresholdDistinguisher` whenever
`iStar` and `corrupt` are computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} {corrupt : F.Desc → List ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    (thresholdPRFOverThresholdDistinguisher F iStar corrupt).IsOraclePPT := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  have hi := hiStar
  have hc := hcorrupt
  realize_ppt

private theorem filterMap_shareAt_val_of_valid (F : PrimeOrderGroupFamily) (d : F.Desc) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) {nodes : List ℕ}
    (hvalid : ∀ x ∈ nodes, 1 ≤ x ∧ x < F.order d) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (nodes.filterMap fun l => (shareAt F d k r l).map ZMod.val) =
      nodes.map fun (l : ℕ) =>
        ((Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
          (l : ZMod (F.order d))).val := by
  induction nodes with
  | nil => rfl
  | cons a tl ih =>
    have ha := hvalid a List.mem_cons_self
    simp only [List.filterMap_cons, shareAt_of_valid F d k r ha, Option.map_some, List.map_cons]
    exact congrArg _ (ih fun x hx => hvalid x (List.mem_cons_of_mem a hx))

private theorem map_fst_runWith_overThreshold_real_eq_pure (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hlt : t < (corrupt d).length)
    (hcor_val : ∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) (hcor_nd : (corrupt d).Nodup)
    (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d)
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val
          verificationKeys := (parties d).filterMap fun i =>
            (shareAt F d k r i).map fun s => F.encode d (s • F.generator d) }) []).map Prod.fst =
      PMF.pure true := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hcor_nodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup :=
    hcor_nd.map_on fun a ha b hb hab => by
      simpa [ZMod.val_natCast_of_lt (hcor_val a ha).2, ZMod.val_natCast_of_lt (hcor_val b hb).2]
        using congrArg ZMod.val hab
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r _ rfl hi_val hi]
  have hwH : (PrimeOrderGroupFamily.dotProductNat (F.order d)
      ((corrupt d).map fun node =>
        PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (corrupt d) node (iStar d))
      ((corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val) : ZMod (F.order d)) =
      (Shamir.Polynomial.sharingPolynomial k (Shamir.Polynomial.tailPolynomial t r)).eval
        (iStar d : ZMod (F.order d)) := by
    rw [filterMap_shareAt_val_of_valid F d k r hcor_val, PrimeOrderGroupFamily.dotProductNat_cast,
      List.zip_map', List.map_map]
    simpa only [Function.comp_def, ZMod.natCast_zmod_val] using
      (PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hcor_nodup
        ((Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k t r).trans_le
          (by exact_mod_cast hlt)) (iStar d)).symm
  simp only [F.smul_encode, hwH, beq_self_eq_true]
  exact PMF.map_const _ _

private theorem prob_lagrangeCombine_eq_target_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    (iStar : ℕ) (rest : List (ℕ × F.Carrier d)) (target : List Bool)
    (hi_not : (iStar : ZMod (F.order d)) ∉
      (rest.map Prod.fst).map (Nat.cast : ℕ → ZMod (F.order d))) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun γ =>
      PMF.pure (F.encode d (F.lagrangeCombine d iStar
        ((0, (γ : ZMod (F.order d)) • F.generator d) :: rest)) == target)) true ≤
      ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hw0 := lagrangeWeightNat_cons_zero_ne_zero (F.order d) (rest.map Prod.fst) iStar hi_not
  simpa only [Fintype.card_units, ZMod.card] using
    PMF.uniformOfFintype_bind_pure_apply_true_le (α := (ZMod (F.order d))ˣ) fun γ₁ h₁ γ₂ h₂ => by
      have h := F.encode_injective d ((beq_iff_eq.mp h₁).trans (beq_iff_eq.mp h₂).symm)
      simp only [PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons,
        smul_smul] at h
      exact Units.ext (mul_left_cancel₀ hw0 (F.smul_generator_injective d (add_right_cancel h)))

private theorem prob_overThreshold_ideal_at_le (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d)
    (hi_not : iStar d ∉ corrupt d) (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let validCorrupt := (corrupt d).filter fun l => decide (1 ≤ l ∧ l < F.order d)
    let σ := (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val
    let inp : ThresholdPRFWordInput F :=
      { secParam := n
        groupParameters := d
        corruptShares := σ
        verificationKeys := (parties d).filterMap fun i =>
          (shareAt F d k r i).map fun s => F.encode d (s • F.generator d) }
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      return ((β : ZMod (F.order d)) • F.generator d, (γ : ZMod (F.order d)) • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) validCorrupt σ randPair)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) []).map Prod.fst) true ≤
      ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro validCorrupt σ inp randPair
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties validCorrupt iStar _ d σ randPair inp rfl
      hi_val hi]
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_on_support _ fun (β : (ZMod (F.order d))ˣ) _ => ?_
  simp only [encode_unit_smul_generator_beq_zero F d β, Bool.false_eq_true, ↓reduceIte]
  exact prob_lagrangeCombine_eq_target_le F d (iStar d) _ _ fun hmem => by
    obtain ⟨lc, hzip, hce⟩ := List.mem_map.mp (by simpa only [List.map_map] using hmem)
    have ⟨hc, hlt⟩ := List.mem_filter.mp (List.of_mem_zip hzip).1
    exact hi_not ((by simpa [ZMod.val_natCast_of_lt (decide_eq_true_eq.mp hlt).2,
      ZMod.val_natCast_of_lt hi_val.2] using congrArg ZMod.val hce : lc.1 = iStar d) ▸ hc)

/-- Expected inverse reduced group order `E_{d ← setup n}[1 / (F.order d - 1)]` as an `NNReal`. -/
@[expose] noncomputable def expectedInvPredOrder (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ) : ℝ≥0 :=
  (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal

/-- **Over-threshold coalition break**: whenever a validated duplicate-free coalition `corrupt d`
strictly exceeds `threshold d` and there is a validated honest party `iStar d ∈ parties d` outside
`corrupt d`, the `2`-query adversary `thresholdPRFOverThresholdDistinguisher` achieves
distinguishing advantage at least `1 - expectedInvPredOrder F setup n` (`≥ 1 / 2`). -/
theorem one_sub_expected_inv_pred_order_le_advantage_thresholdPRFWord_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hover : ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧
      (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
      (corrupt d).Nodup ∧
      1 ≤ iStar d ∧ iStar d < F.order d ∧
      iStar d ∈ parties d ∧ iStar d ∉ corrupt d) :
    1 - expectedInvPredOrder F setup n ≤
      Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := by
  have hreal : thresholdPRFWordRealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n = PMF.pure true :=
    PMF.bind_eq_pure_of_forall_mem_support fun d hd =>
      PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun r _ =>
          let ⟨hlt, hcv, hcn, h1, hlti, him, _⟩ := hover d hd
          map_fst_runWith_overThreshold_real_eq_pure F parties corrupt iStar n d hlt hcv hcn
            ⟨h1, hlti⟩ him (k : ZMod (F.order d)) r
  have hideal : thresholdPRFWordIdealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n true ≤
      ∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [thresholdPRFWordIdealGame, PMF.bind_apply]
    refine PMF.tsum_mul_mono_support _ fun d hd => PMF.bind_apply_le_on_support _ fun k _ =>
      PMF.bind_apply_le_on_support _ fun r _ => ?_
    obtain ⟨_, _, _, h1, hlti, him, hinot⟩ := hover d hd
    simpa only using prob_overThreshold_ideal_at_le F parties corrupt iStar n d
      ⟨h1, hlti⟩ him hinot (k : ZMod (F.order d)) r
  have hne_top : (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
      (ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.sub_pos_of_lt (F.prime_order d).one_lt))
      zero_le).trans_eq (by simp [PMF.tsum_coe])
  rw [expectedInvPredOrder, hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left (ENNReal.toNNReal_mono hne_top hideal) 1

/-- **Asymptotic over-threshold coalition refutation**: if a validated duplicate-free coalition
`corrupt d` strictly exceeds `threshold d` with a polynomial-time validated honest node
`iStar d ∈ parties d` outside `corrupt d`, word-level threshold DDH-PRF security fails against
uniform strict oracle-PPT adversaries (`advantage ≥ 1 / 2` everywhere). -/
theorem not_indistinguishable_thresholdPRFWord_of_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ)
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hover : ∀ n, ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧
      (∀ x ∈ corrupt d, 1 ≤ x ∧ x < F.order d) ∧
      (corrupt d).Nodup ∧
      1 ≤ iStar d ∧ iStar d < F.order d ∧
      iStar d ∈ parties d ∧ iStar d ∉ corrupt d) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F setup parties threshold corrupt)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  have hneg := hind (thresholdPRFOverThresholdDistinguisher F iStar corrupt)
    (isOraclePPT_thresholdPRFOverThresholdDistinguisher F hiStar hcorrupt)
  have hge : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage
      (thresholdPRFWordRealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := fun n => by
    have htsum : ∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
        ∑' d, setup n d * (2 : ℝ≥0∞)⁻¹ := by
      refine tsum_le_tsum fun d => ?_
      by_cases hd : setup n d = 0
      · simp [hd]
      · obtain ⟨hlt, hcv, _, h1, hlti, _, hinot⟩ := hover n d ((PMF.mem_support_iff _ _).mpr hd)
        obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (by omega : 0 < (corrupt d).length)
        have hcvc := hcv c hc
        have hne : iStar d ≠ c := fun h => hinot (h ▸ hc)
        exact mul_le_mul_of_nonneg_left
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast (by omega : 2 ≤ F.order d - 1))) zero_le
    have hle2 : ∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
      htsum.trans (by simp [ENNReal.tsum_mul_right, PMF.tsum_coe])
    have hinv : expectedInvPredOrder F setup n ≤ 1 / 2 := by
      have hle := ENNReal.toNNReal_mono (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤) hle2
      refine hle.trans_eq ?_
      ennreal_to_nnreal
      norm_num
    have h12 : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    exact h12.symm ▸ (tsub_le_tsub_left hinv 1).trans
      (one_sub_expected_inv_pred_order_le_advantage_thresholdPRFWord_overThreshold
        F setup parties corrupt threshold iStar n (hover n))
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

/-! ### Zero-hash distinguisher and unconditional zero-advantage witness -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary testing whether `.hash []` and
`.partialEval (iStar d, [])` both equal the identity encoding `F.encode d 0`. Because both games
now draw hash outputs from `G \ {0}`, this distinguisher outputs `false` identically and has exact
advantage `0`. -/
noncomputable def thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) : ThresholdPRFWordAdversary F := fun inp => do
  let d := inp.groupParameters
  let cap := F.elemLenBound d
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
  let zeroWord := F.encode d 0
  return (hWord == zeroWord && pWord == zeroWord)

private theorem thresholdPRFZeroHashDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) :
    thresholdPRFZeroHashDistinguisher F iStar =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let zeroWord := F.encode inp.groupParameters 0
        hWord == zeroWord && pWord == zeroWord) :=
  rfl

/-- `thresholdPRFZeroHashDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (thresholdPRFZeroHashDistinguisher F iStar inp) 2 := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFZeroHashDistinguisher` whenever `iStar`
is computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} (hiStar : ComputableInPolyTime iStar F.encDesc encNat) :
    (thresholdPRFZeroHashDistinguisher F iStar).IsOraclePPT := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  realize_ppt

/-- **Zero-hash attack elimination**: because both `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame` sample hash outputs uniformly from `G \ {0}`,
`thresholdPRFZeroHashDistinguisher` outputs `false` identically in both games and therefore has
exact distinguishing advantage `0` for every setup, party list, threshold, and corruption set. -/
theorem advantage_thresholdPRFWord_zeroHash_eq_zero (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (parties corrupt : F.Desc → List ℕ)
    (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ) :
    Game.advantage
      (thresholdPRFWordRealGame F setup parties threshold corrupt
        (thresholdPRFZeroHashDistinguisher F iStar) n)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt
        (thresholdPRFZeroHashDistinguisher F iStar) n) = 0 := by
  have hreal : thresholdPRFWordRealGame F setup parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n = PMF.pure false := by
    rw [thresholdPRFWordRealGame]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    simp only [thresholdPRFZeroHashDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      thresholdPRFRealOracle, memoize, List.lookup_nil, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq, PMF.bind_bind,
      PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun (β : (ZMod (F.order d))ˣ) _ => ?_
    rw [List.take_of_length_le (F.length_encode_le_elemLenBound _ _),
      encode_unit_smul_generator_beq_zero F d β]
    simp only [Bool.false_and, PMF.bind_const]
  have hideal : thresholdPRFWordIdealGame F setup parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n = PMF.pure false := by
    rw [thresholdPRFWordIdealGame]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    simp only [thresholdPRFZeroHashDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      thresholdPRFPairSimOracle, memoize, List.lookup_nil, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq, PMF.bind_bind,
      PMF.pure_bind]
    refine PMF.bind_eq_pure_of_forall_mem_support fun (β : (ZMod (F.order d))ˣ) _ =>
      PMF.bind_eq_pure_of_forall_mem_support fun (_ : (ZMod (F.order d))ˣ) _ => ?_
    rw [List.take_of_length_le (F.length_encode_le_elemLenBound _ _),
      encode_unit_smul_generator_beq_zero F d β]
    simp only [Bool.false_and, PMF.bind_const]
  rw [hreal, hideal, Game.advantage_self]

/-! ### Fixed-group generator-hash lower-bound witness under valid corruptions -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary against fixed-group
`thresholdPRFWordRealGame`: queries `.hash []` and `.partialEval` at `iStar d`, extracts the
verification key `vkStar` for `iStar d` from `inp.verificationKeys`, and tests whether
`H([]) = g` and the partial evaluation equals `vkStar`. This occurs with probability
`(F.order d - 1)⁻¹` in `thresholdPRFWordRealGame` and at most `(F.order d - 1)⁻²` in
`thresholdPRFWordIdealGame`. -/
noncomputable def thresholdPRFGenHashDistinguisher (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ) : ThresholdPRFWordAdversary F :=
  fun inp => do
    let d := inp.groupParameters
    let cap := F.elemLenBound d
    let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
    let pWord ← List.take cap <$> ProbOracleComp.query
      (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
    let validParties := (parties d).filter fun i => decide (1 ≤ i ∧ i < F.order d)
    let vkStar := ((validParties.zip inp.verificationKeys).lookup (iStar d)).getD []
    return (hWord == F.encode d (F.generator d) && pWord == vkStar)

private theorem thresholdPRFGenHashDistinguisher_eq (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ) :
    thresholdPRFGenHashDistinguisher F parties iStar =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let d := inp.groupParameters
        let validParties := (parties d).filter fun i => decide (1 ≤ i ∧ i < F.order d)
        let vkStar := ((validParties.zip inp.verificationKeys).lookup (iStar d)).getD []
        hWord == F.encode d (F.generator d) && pWord == vkStar) :=
  rfl

/-- `thresholdPRFGenHashDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFGenHashDistinguisher (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (thresholdPRFGenHashDistinguisher F parties iStar inp) 2 := by
  rw [thresholdPRFGenHashDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFGenHashDistinguisher` whenever
`parties` and `iStar` are computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFGenHashDistinguisher (F : PrimeOrderGroupFamily)
    {parties : F.Desc → List ℕ} {iStar : F.Desc → ℕ}
    (hparties : ComputableInPolyTime parties F.encDesc (encList encNat))
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat) :
    (thresholdPRFGenHashDistinguisher F parties iStar).IsOraclePPT := by
  rw [thresholdPRFGenHashDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  have _ := F.computableInPolyTime_order
  realize_ppt

private theorem encode_unit_smul_eq_generator_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α : (ZMod (F.order d))ˣ) :
    (F.encode d ((α : ZMod (F.order d)) • F.generator d) == F.encode d (F.generator d)) = true ↔
      α = 1 := by
  rw [beq_iff_eq, (F.encode_injective d).eq_iff]
  conv_lhs =>
    rhs
    rw [← one_smul (ZMod (F.order d)) (F.generator d)]
  rw [(F.smul_generator_injective d).eq_iff]
  exact Units.val_eq_one

private theorem lookup_zip_validParties_vk (F : PrimeOrderGroupFamily) (d : F.Desc) {t : ℕ}
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) (ps : List ℕ) {iStar : ℕ}
    (hi_val : 1 ≤ iStar ∧ iStar < F.order d) (hi : iStar ∈ ps) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (((ps.filter fun i => decide (1 ≤ i ∧ i < F.order d)).zip
      (ps.filterMap fun i => (shareAt F d k r i).map fun s =>
        F.encode d (s • F.generator d))).lookup iStar).getD [] =
      F.encode d (((Shamir.Polynomial.sharingPolynomial k
        (Shamir.Polynomial.tailPolynomial t r)).eval (iStar : ZMod (F.order d))) •
          F.generator d) := by
  induction ps with
  | nil => cases hi
  | cons a tl ih =>
    by_cases ha : 1 ≤ a ∧ a < F.order d
    · rw [List.filter_cons, List.filterMap_cons, shareAt_of_valid F d k r ha, Option.map_some]
      simp only [decide_eq_true ha, ↓reduceIte, List.zip_cons_cons, List.lookup_cons]
      by_cases hia : iStar = a
      · subst hia
        simp
      · simpa only [beq_false_of_ne hia] using ih (List.mem_cons.mp hi |>.resolve_left hia)
    · rw [List.filter_cons, List.filterMap_cons, shareAt_eq_none_of_not_valid F d k r ha,
        Option.map_none]
      simp only [decide_eq_false ha, Bool.false_eq_true, ↓reduceIte]
      exact ih (List.mem_cons.mp hi |>.resolve_left fun h => ha (h ▸ hi_val))

private theorem prob_genHash_real_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (d : F.Desc) {t : ℕ}
    (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d) (n : ℕ)
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    ((ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFGenHashDistinguisher F parties iStar
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val
          verificationKeys := (parties d).filterMap fun i =>
            (shareAt F d k r i).map fun s => F.encode d (s • F.generator d) }) []).map Prod.fst)
        true = ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [thresholdPRFGenHashDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r _ rfl hi_val hi]
  dsimp only
  rw [lookup_zip_validParties_vk F d k r (parties d) hi_val hi]
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card]
  rw [tsum_eq_single (1 : (ZMod (F.order d))ˣ) fun α hα => by
    simp [Bool.eq_false_iff.mpr fun h => hα ((encode_unit_smul_eq_generator_iff F d α).mp h)]]
  simp

private theorem prob_genHash_ideal_at_le (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (d : F.Desc) {t : ℕ}
    (hi_val : 1 ≤ iStar d ∧ iStar d < F.order d) (hi : iStar d ∈ parties d)
    (hi_not : iStar d ∉ corrupt d)
    (n : ℕ) (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    letI : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    let validCorrupt := (corrupt d).filter fun l => decide (1 ≤ l ∧ l < F.order d)
    let σ := (corrupt d).filterMap fun l => (shareAt F d k r l).map ZMod.val
    let inp : ThresholdPRFWordInput F :=
      { secParam := n
        groupParameters := d
        corruptShares := σ
        verificationKeys := (parties d).filterMap fun i =>
          (shareAt F d k r i).map fun s => F.encode d (s • F.generator d) }
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      return ((β : ZMod (F.order d)) • F.generator d, (γ : ZMod (F.order d)) • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) validCorrupt σ randPair)
      (thresholdPRFGenHashDistinguisher F parties iStar inp) []).map Prod.fst) true ≤
      ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro validCorrupt σ inp randPair
  rw [thresholdPRFGenHashDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties validCorrupt iStar _ d σ randPair inp rfl
      hi_val hi]
  dsimp only [inp]
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_units,
    ZMod.card]
  rw [tsum_eq_single (1 : (ZMod (F.order d))ˣ) fun β hβ => by
    simp [Bool.eq_false_iff.mpr fun h => hβ ((encode_unit_smul_eq_generator_iff F d β).mp h)]]
  simp only [Units.val_one, one_smul, beq_self_eq_true, Bool.true_and,
    show (F.encode d (F.generator d) == F.encode d 0) = false from
      beq_false_of_ne fun h => F.generator_ne_zero d (F.encode_injective d h),
    Bool.false_eq_true, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  simpa only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card] using
    prob_lagrangeCombine_eq_target_le F d (iStar d) _ _ fun hmem => by
      obtain ⟨lc, hzip, hce⟩ := List.mem_map.mp (by simpa only [List.map_map] using hmem)
      have ⟨hc, hlt⟩ := List.mem_filter.mp (List.of_mem_zip hzip).1
      exact hi_not ((by simpa [ZMod.val_natCast_of_lt (decide_eq_true_eq.mp hlt).2,
        ZMod.val_natCast_of_lt hi_val.2] using congrArg ZMod.val hce : lc.1 = iStar d) ▸ hc)

/-- **Fixed-group generator-hash lower bound**: on any fixed group `d₀` with validated honest party
`iStar d₀ ∈ parties d₀` outside `corrupt d₀`, the `2`-query strict PPT adversary
`thresholdPRFGenHashDistinguisher` achieves distinguishing advantage at least
`((F.order d₀ - 2 : ℕ) : ℝ≥0) / ((F.order d₀ - 1 : ℕ) : ℝ≥0) ^ 2` between
`thresholdPRFWordRealGame` and `thresholdPRFWordIdealGame`. -/
theorem advantage_thresholdPRFWord_genHash_pure_ge (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hi_val : 1 ≤ iStar d₀ ∧ iStar d₀ < F.order d₀) (hi : iStar d₀ ∈ parties d₀)
    (hi_not : iStar d₀ ∉ corrupt d₀) :
    ((F.order d₀ - 2 : ℕ) : ℝ≥0) / ((F.order d₀ - 1 : ℕ) : ℝ≥0) ^ 2 ≤
      Game.advantage
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFGenHashDistinguisher F parties iStar) n)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFGenHashDistinguisher F parties iStar) n) := by
  have hreal : thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFGenHashDistinguisher F parties iStar) n true =
      ((F.order d₀ - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordRealGame, PMF.pure_bind, PMF.bind_apply]
    simp_rw [prob_genHash_real_at F parties corrupt iStar d₀ hi_val hi n,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hideal : thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFGenHashDistinguisher F parties iStar) n true ≤
      ((F.order d₀ - 1 : ℕ) : ℝ≥0∞)⁻¹ * ((F.order d₀ - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [thresholdPRFWordIdealGame, PMF.pure_bind]
    refine PMF.bind_apply_le_on_support _ fun k _ => PMF.bind_apply_le_on_support _ fun r _ => ?_
    simpa only using prob_genHash_ideal_at_le F parties corrupt iStar d₀ hi_val hi hi_not n
      (k : ZMod (F.order d₀)) r
  have hq2 : 2 ≤ F.order d₀ := (F.prime_order d₀).two_le
  have hne : (((F.order d₀ - 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hid_r : ((thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFGenHashDistinguisher F parties iStar) n true).toNNReal : ℝ) ≤
      ((F.order d₀ - 1 : ℕ) : ℝ)⁻¹ * ((F.order d₀ - 1 : ℕ) : ℝ)⁻¹ := by
    have hnn := ENNReal.toNNReal_mono (ENNReal.mul_ne_top hne hne) hideal
    rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast] at hnn
    simpa only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hnn
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.succProbability, Game.succProbability,
    hreal, show (((F.order d₀ - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal = ((F.order d₀ - 1 : ℕ) : ℝ≥0)⁻¹ by
      ennreal_to_nnreal]
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast]
  rw [show ((F.order d₀ - 2 : ℕ) : ℝ) / ((F.order d₀ - 1 : ℕ) : ℝ) ^ 2 =
      ((F.order d₀ - 1 : ℕ) : ℝ)⁻¹ - ((F.order d₀ - 1 : ℕ) : ℝ)⁻¹ * ((F.order d₀ - 1 : ℕ) : ℝ)⁻¹ by
    have hmpos : (0 : ℝ) < (F.order d₀ - 1 : ℕ) := by exact_mod_cast (by omega : 0 < F.order d₀ - 1)
    have hsub : ((F.order d₀ - 2 : ℕ) : ℝ) = ((F.order d₀ - 1 : ℕ) : ℝ) - 1 := by
      have : ((F.order d₀ - 2 : ℕ) : ℝ) + 1 = ((F.order d₀ - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (F.order d₀ - 2) + 1 = F.order d₀ - 1)
      linarith
    rw [hsub]
    field_simp [hmpos.ne']]
  exact (sub_le_sub_left hid_r _).trans (le_abs_self _)

/-- **Asymptotic fixed-group refutation under valid corruptions**: for any fixed odd-prime group
`d₀` (`2 < F.order d₀`) with fixed validated honest party `iStar ∈ parties d₀` outside
`corrupt d₀`, word-level threshold DDH-PRF security cannot hold unconditionally without scaling
`F.order d₀` (`advantage ≥ ((F.order d₀ - 2 : ℕ) : ℝ≥0) / ((F.order d₀ - 1 : ℕ) : ℝ≥0) ^ 2 > 0`).
-/
theorem not_indistinguishable_thresholdPRFWord_of_fixedGroup
    (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : ℕ)
    (hq3 : 2 < F.order d₀)
    (hi_val : 1 ≤ iStar ∧ iStar < F.order d₀) (hi : iStar ∈ parties d₀)
    (hi_not : iStar ∉ corrupt d₀) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  let psConst : F.Desc → List ℕ := fun _ => parties d₀
  have hneg := hind (thresholdPRFGenHashDistinguisher F psConst fun _ => iStar)
    (isOraclePPT_thresholdPRFGenHashDistinguisher F (ComputableInPolyTime.const (parties d₀))
      (ComputableInPolyTime.const iStar))
  have hpos : (0 : ℝ≥0) < ((F.order d₀ - 2 : ℕ) : ℝ≥0) / ((F.order d₀ - 1 : ℕ) : ℝ≥0) ^ 2 :=
    div_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
  refine not_negligible_const hpos.ne' (negligible_of_le hneg fun n => ?_)
  have hge := advantage_thresholdPRFWord_genHash_pure_ge F d₀ psConst corrupt threshold
    (fun _ => iStar) n hi_val hi hi_not
  simpa only [thresholdPRFWordRealGame, thresholdPRFWordIdealGame, PMF.pure_bind, psConst] using hge

end Cslib.Crypto.Protocols.ThresholdPRF
