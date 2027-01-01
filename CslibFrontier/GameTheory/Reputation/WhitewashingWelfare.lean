/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.MixedStrategy
public import CslibFrontier.GameTheory.Reputation.RepeatedPD
public import CslibFrontier.MachineLearning.ReinforcementLearning.MDP
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Whitewashing, Random-Matching Reputation, and Pay-Your-Dues Welfare Optimality

Extends `CslibFrontier.GameTheory.Reputation.RepeatedPD` with full infinite-horizon strategic
foundations and welfare optimality results for Sections 27.2–27.3.1 and Exercises 27.4–27.5 of
Eric Friedman, Paul Resnick, and Rahul Sami, *"Manipulation-Resistant Reputation Systems"*,
Chapter 27 of *Algorithmic Game Theory* [FriedmanResnickSami2007, pp. 680–683, 697], following
[FriedmanResnick2001].

## Model and source mapping

* **Finite-period punishment (`grimK`, `isSPNE_grimK_iff`, §27.2, p. 681):** on the two-player
  public-history repeated Prisoner's Dilemma of `RepeatedPD`, `k`-period `(D, D)` punishment
  followed by return to `(C, C)` is an SPNE if and only if `1 + δ ^ (k + 1) ≤ 2 * δ` (never
  possible for `k ≤ 1`, and strictly more demanding than Grim's `1 / 2 ≤ δ` for every finite `k`).
* **Finite-state stationary Markov repeated-game framework:** uses `StationaryMDP`,
  `mdpContPayoff`, `IsOptimalPolicy`, and `isOptimalPolicy_iff_noOneShotDev` from
  `CslibFrontier.MachineLearning.ReinforcementLearning.MDP` for pre-match optimality against
  positive-probability partner types, and adds `postMatchContPayoff`, `IsPostMatchOptimalPolicy`,
  and `isPostMatchOptimalPolicy_stationary_iff` to require optimality at every history, state, and
  realized partner type (including zero-probability off-path partner types). All five MDP models
  below characterize single-agent best response against an exogenous i.i.d. mean-field partner
  distribution rather than a full multi-agent population SPNE.
* **Random-matching population games (§27.2, p. 681; Exercise 27.5, p. 697):**
  * **Reputational-Grim (`repGrimMDP`, `isPostMatchOptimalPolicy_repGrim_iff`,
    `isOptimalPolicy_repGrim_iff`):** with shared reputations including off-path bad partners and
    standing-preserving punishment, single-agent post-match (and pre-match) optimality against the
    on-path partner distribution holds if and only if `1 / 2 ≤ δ`.
  * **Personalized-Grim (`persGrimMDP`, `isPostMatchOptimalPolicy_persGrim_iff`,
    `isOptimalPolicy_persGrim_iff`):** tracks the full `N`-partner standing vector `Fin N → Bool`
    under uniform `1 / N` matching across `Fin N` Personalized-Grim partners (`N ≥ 1`), with
    single-agent optimality over all history-dependent policies if and only if `N / (N + 1) ≤ δ`.
* **Infinite-horizon whitewashing games (§27.3-27.3.1, pp. 682-683; Exercise 27.4, p. 697):**
  * **Free whitewashing breaks Reputational-Grim (`not_isOptimalPolicy_freeWhitewashGrim`):** with
    zero registration fee, Reputational-Grim fails for every `0 ≤ δ < 1`.
  * **Entry-fee Reputational-Grim (`entryFeeMDP`, `isPostMatchOptimalPolicy_entryFee_iff`,
    `isOptimalPolicy_entryFee_iff`):** with off-path bad partners and standing-preserving
    punishment, single-agent post-match (and pre-match) optimality over all history-dependent
    whitewashing policies holds if and only if `1 / 2 ≤ δ ∧ 1 / δ ≤ f`.
  * **Static-model exclusion flaw (`excludePostInitialMDP`,
    `isPostMatchOptimalPolicy_excludePostInitial_iff`, `isOptimalPolicy_excludePostInitial_iff`,
    `mdpContPayoff_excludePostInitial`, §27.3.1, p. 683):** without exogenous arrivals, permanently
    defecting against post-initial newcomers (including off-path excluded partners with
    standing-preserving punishment) is single-agent post-match optimal iff `1 / 2 ≤ δ` and yields
    continuation payoff `1` on the compliant path (`s = true`, welfare `2`) and `0` once excluded
    (`s = false`).
  * **Dynamic turnover and execution-noise Pay-Your-Dues (`pydDynamicMDP`,
    `isPostMatchOptimalPolicy_pydDynamic_iff`, `isOptimalPolicy_pydDynamic_iff`, §27.3-27.3.1,
    pp. 682-683):** over all three partner standings `ReputationStanding` (`newcomer` with weight
    `q ∈ [0, 1)`, `goodVeteran` with weight `1 - q`, and off-path `badVeteran` with weight `0`)
    and accidental-defection probability `ε ∈ [0, 1)`, single-agent post-match (and pre-match)
    optimality holds iff `1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)`, specializing to `1 / 2 ≤ δ` at
    `q = 0, ε = 0`.
* **Social cost of cheap pseudonyms and Pay-Your-Dues welfare optimality (§27.3–27.3.1,
  pp. 682–683; [FriedmanResnick2001]):**
  * **Transition-consistent stationary newcomer share (`pydDynamicMDP_nextNewcomerProb`,
    `stationaryNewcomerShare`, `stationaryNewcomerShare_bounds_and_eq`,
    `eq_stationaryNewcomerShare_of_balance`):** under `pydDynamicMDP`'s transition kernel with
    exogenous turnover `α ∈ [0, 1)` and execution noise `ε ∈ [0, 1)`, a surviving good veteran
    slips to newcomer only when matched with another good veteran, giving exact stationary balance
    `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` with unique solution
    `stationaryNewcomerShare α ε ∈ [0, 1)` bounded above by `α + (1 - α) * ε`.
  * **Dynamic MDP to 1-round probation bridge
    (`isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC`):**
    at zero noise (`ε = 0`), `pydDynamicMDP` optimality holds iff
    `(1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0` iff `AnonymousNewcomerNorm.purePYD`
    satisfies `IsWhitewashIC q δ`.
  * **Mixed-norm welfare-loss identity and upper bound
    (`AnonymousNewcomerNorm.welfare_loss_identity`,
    `AnonymousNewcomerNorm.socialWelfare_le_of_isWhitewashIC`,
    `AnonymousNewcomerNorm.socialWelfare_eq_bound_iff`,
    `AnonymousNewcomerNorm.partialPYD_attains_welfare_bound`):** every whitewashing-deterrent
    1-round stationary anonymous-newcomer norm (`IsWhitewashIC q δ`, requiring `0 < δ`) with
    newcomer fraction `q ∈ (0, 1)` satisfies `W ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ)`, with
    equality iff `(vet, vet)` and `(new, new)` achieve full cooperation `2`, `(new, vet)` puts
    zero mass on `(D, C)` and `(D, D)`, and whitewashing IC binds tightly
    (`N.vetStagePayoff q - N.newStagePayoff q = 1 / δ`).
  * **Unique optimality of pure Pay-Your-Dues
    (`PureAnonymousNewcomerNorm.socialWelfare_le_pyd_and_eq_iff`):** for `0 < q < 1` and
    `1 / (2 - q) ≤ δ < 1`, pure PYD uniquely maximizes social welfare among all pure 1-round
    anonymous-newcomer norms deterring whitewashing, attaining `2 - 2 * q * (1 - q)`.

## Main definitions

* `Cslib.GameTheory.Reputation.grimKState`, `grimK`
* `Cslib.GameTheory.Reputation.postMatchContPayoff`, `IsPostMatchOptimalPolicy`
* `Cslib.GameTheory.Reputation.repGrimMDP`, `persGrimMDP`, `entryFeeMDP`,
  `excludePostInitialMDP`, `pydDynamicMDP`
* `Cslib.GameTheory.Reputation.stationaryNewcomerShare`, `pydSocialWelfare`,
  `AnonymousNewcomerNorm`, `PureAnonymousNewcomerNorm`

## Main results

* `Cslib.GameTheory.Reputation.isSPNE_grimK_iff`: finite `k`-period punishment two-player SPNE
  threshold `1 + δ ^ (k + 1) ≤ 2 * δ`.
* `Cslib.GameTheory.Reputation.isPostMatchOptimalPolicy_stationary_iff`: stationary one-shot
  characterization of single-agent post-match optimality across all partner types (including
  zero-probability off-path partners).
* `Cslib.GameTheory.Reputation.isPostMatchOptimalPolicy_repGrim_iff`,
  `isOptimalPolicy_repGrim_iff`, `isPostMatchOptimalPolicy_persGrim_iff`, and
  `isOptimalPolicy_persGrim_iff`: single-agent stationary-MDP optimality characterizations for
  Reputational-Grim (`1 / 2 ≤ δ`, including off-path bad partners) and `N`-partner
  Personalized-Grim (`N / (N + 1) ≤ δ`).
* `Cslib.GameTheory.Reputation.not_isOptimalPolicy_freeWhitewashGrim`,
  `isPostMatchOptimalPolicy_entryFee_iff`, `isOptimalPolicy_entryFee_iff`,
  `mdpContPayoff_excludePostInitial`, `isPostMatchOptimalPolicy_excludePostInitial_iff`, and
  `isOptimalPolicy_excludePostInitial_iff`: free whitewashing breakdown, single-agent entry-fee
  threshold `1 / 2 ≤ δ ∧ 1 / δ ≤ f`, and post-initial exclusion continuation payoff
  `if s then 1 else 0` (`1` on compliant state `true`) with single-agent optimality threshold
  `1 / 2 ≤ δ` across both on-path and off-path partner types.
* `Cslib.GameTheory.Reputation.isPostMatchOptimalPolicy_pydDynamic_iff` and
  `isOptimalPolicy_pydDynamic_iff`: single-agent Pay-Your-Dues optimality threshold
  `1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)` across all `ReputationStanding` partner types with
  turnover `q` and execution noise `ε`.
* `Cslib.GameTheory.Reputation.pydDynamicMDP_nextNewcomerProb`,
  `stationaryNewcomerShare_bounds_and_eq`, `eq_stationaryNewcomerShare_of_balance`:
  exact stationary newcomer-share fixed point of `pydDynamicMDP`'s transition dynamics.
* `Cslib.GameTheory.Reputation.isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC`,
  `AnonymousNewcomerNorm.socialWelfare_le_of_isWhitewashIC`, and
  `PureAnonymousNewcomerNorm.socialWelfare_le_pyd_and_eq_iff`: MDP-to-probation bridge and
  social-welfare optimality of Pay-Your-Dues among 1-round stationary anonymous-newcomer norms.

## References

* [E. Friedman, P. Resnick, and R. Sami, *Manipulation-Resistant Reputation
  Systems*][FriedmanResnickSami2007]
* [E. J. Friedman and P. Resnick, *The Social Cost of Cheap Pseudonyms*][FriedmanResnick2001]
-/

public section

open Finset

namespace Cslib.GameTheory.Reputation

open Cslib.GameTheory Cslib.MachineLearning.ReinforcementLearning

/-! ### Finite-period punishment (`grimK`, §27.2, p. 681) -/

/-- Remaining punishment rounds after public history `h` under `k`-period punishment
[FriedmanResnickSami2007, §27.2, p. 681]. State `0` is the cooperative phase; any defection in
state `0` triggers `k` rounds of `(D, D)` punishment (`k, k - 1, ..., 1`), after which cooperation
resumes. -/
@[expose] def grimKState (k : ℕ) (h : PDHistory) : ℕ :=
  h.foldl (fun m r =>
    match m with
    | 0 => if r.act₁ = .cooperate ∧ r.act₂ = .cooperate then 0 else k
    | m' + 1 => m') 0

/-- **`k`-period punishment strategy** ("less grim" trigger, [FriedmanResnickSami2007, §27.2,
p. 681]): cooperate in state `0` and defect during the `k` punishment rounds. -/
@[expose] def grimK (k : ℕ) : PDStrategy :=
  fun h => if grimKState k h = 0 then .cooperate else .defect

private theorem grimKState_snoc (k : ℕ) (h : PDHistory) (r : PDRound) :
    grimKState k (h ++ [r]) =
      match grimKState k h with
      | 0 => if r.act₁ = .cooperate ∧ r.act₂ = .cooperate then 0 else k
      | m' + 1 => m' := by
  simp [grimKState, List.foldl_append]

private theorem grimKState_map_swap (k : ℕ) (h : PDHistory) :
    grimKState k (h.map PDRound.swap) = grimKState k h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h r ih =>
    rw [List.map_append, List.map_singleton, grimKState_snoc, grimKState_snoc, ih]
    cases grimKState k h with
    | zero =>
      rcases r with ⟨a₁, a₂⟩
      cases a₁ <;> cases a₂ <;> simp [PDRound.swap]
    | succ m => rfl

private theorem contPayoff_grimK_of_bellman {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ)
    (F : PDHistory → ℝ)
    (hbdd : ∀ h', |F h'| ≤ 2)
    (hbell : ∀ h', F h' = (1 - δ) * pdPayoff (grimK k h') (grimK k h') +
      δ * F (h' ++ [⟨grimK k h', grimK k h'⟩]))
    (h : PDHistory) : F h = δ ^ grimKState k h := by
  have hbd (n : ℕ) : ∀ h' : PDHistory, |F h' - δ ^ grimKState k h'| ≤ 3 * δ ^ n := by
    induction n with
    | zero =>
      intro h'
      have h1 := hbdd h'
      have h2 : |δ ^ grimKState k h'| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hδ₀ _)]
        exact pow_le_one₀ hδ₀ hδ₁.le
      have htri := abs_sub (F h') (δ ^ grimKState k h')
      simp only [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro h'
      rw [hbell h', pow_succ']
      have hrew : (1 - δ) * pdPayoff (grimK k h') (grimK k h') +
          δ * F (h' ++ [⟨grimK k h', grimK k h'⟩]) - δ ^ grimKState k h' =
          δ * (F (h' ++ [⟨grimK k h', grimK k h'⟩]) -
            δ ^ grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩])) := by
        cases hm : grimKState k h' with
        | zero =>
          have hact : grimK k h' = .cooperate := by simp [grimK, hm]
          have hnext : grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩]) = 0 := by
            rw [grimKState_snoc, hm, hact]; simp
          rw [hnext, hact, pdPayoff, pow_zero]; ring
        | succ m =>
          have hact : grimK k h' = .defect := by simp [grimK, hm]
          have hnext : grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩]) = m := by
            rw [grimKState_snoc, hm]
          rw [hnext, hact, pdPayoff, pow_succ']; ring
      rw [hrew, abs_mul, abs_of_nonneg hδ₀]
      nlinarith [ih (h' ++ [⟨grimK k h', grimK k h'⟩])]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_le_mul_pow hδ₀ hδ₁ fun n => hbd n h))

private theorem contPayoff₁_grimK {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) (h : PDHistory) :
    contPayoff₁ δ (grimK k) (grimK k) h = δ ^ grimKState k h :=
  contPayoff_grimK_of_bellman hδ₀ hδ₁ k (contPayoff₁ δ (grimK k) (grimK k))
    (abs_contPayoff₁_le_two hδ₀ hδ₁ (grimK k) (grimK k))
    (contPayoff₁_bellman hδ₀ hδ₁ (grimK k) (grimK k)) h

private theorem contPayoff₂_grimK {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) (h : PDHistory) :
    contPayoff₂ δ (grimK k) (grimK k) h = δ ^ grimKState k h :=
  contPayoff_grimK_of_bellman hδ₀ hδ₁ k (contPayoff₂ δ (grimK k) (grimK k))
    (abs_contPayoff₂_le_two hδ₀ hδ₁ (grimK k) (grimK k))
    (contPayoff₂_bellman hδ₀ hδ₁ (grimK k) (grimK k)) h

/-- **`k`-period punishment SPNE characterization** ([FriedmanResnickSami2007, §27.2, p. 681]):
for `0 ≤ δ < 1`, `(grimK k, grimK k)` is an SPNE if and only if `1 + δ ^ (k + 1) ≤ 2 * δ`. -/
theorem isSPNE_grimK_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) :
    IsSPNE δ (grimK k) (grimK k) ↔ 1 + δ ^ (k + 1) ≤ 2 * δ := by
  rw [isSPNE_iff_noOneShotDev]
  refine ⟨fun h => ?_, fun hδ => ?_⟩
  · have hosd := h.2.1 [] .defect
    rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, grimKState_snoc] at hosd
    simp only [grimK, grimKState, List.foldl_nil, ↓reduceIte, reduceCtorEq, false_and,
      pdPayoff, pow_zero] at hosd
    rw [pow_succ']
    linarith
  · have hone (h : PDHistory) (a : PDAction) :
        (1 - δ) * pdPayoff a (grimK k h) +
            δ * contPayoff₁ δ (grimK k) (grimK k) (h ++ [⟨a, grimK k h⟩]) ≤
          contPayoff₁ δ (grimK k) (grimK k) h := by
      rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, grimKState_snoc]
      cases hm : grimKState k h with
      | zero =>
        cases a
        · simp [grimK, hm, pdPayoff]
        · simp only [grimK, hm, ↓reduceIte, reduceCtorEq, false_and, pdPayoff, pow_zero]
          rw [← pow_succ']
          linarith
      | succ m =>
        cases a <;>
          simp only [grimK, hm, Nat.succ_ne_zero, ↓reduceIte, pdPayoff, pow_succ'] <;>
          linarith
    refine ⟨⟨hδ₀, hδ₁⟩, hone, fun h b => ?_⟩
    have hsym := hone (h.map PDRound.swap) b
    have hact : grimK k (h.map PDRound.swap) = grimK k h := by
      simp [grimK, grimKState_map_swap]
    have hswap_hist :
        grimKState k (h.map PDRound.swap ++ [⟨b, grimK k h⟩]) =
          grimKState k (h ++ [⟨grimK k h, b⟩]) := by
      rw [grimKState_snoc, grimKState_snoc, grimKState_map_swap]
      cases grimKState k h with
      | zero => cases b <;> cases grimK k h <;> rfl
      | succ m => rfl
    rw [contPayoff₂_grimK hδ₀ hδ₁, contPayoff₂_grimK hδ₀ hδ₁]
    rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, hact, hswap_hist,
      grimKState_map_swap] at hsym
    exact hsym

/-- Any finite punishment length `k` requires a strictly higher discount factor than Grim's
`1 / 2` ([FriedmanResnickSami2007, §27.2, p. 681]). -/
theorem half_lt_of_isSPNE_grimK {δ : ℝ} {k : ℕ}
    (h : IsSPNE δ (grimK k) (grimK k)) : 1 / 2 < δ := by
  obtain ⟨hδ₀, hδ₁⟩ := ((isSPNE_iff_noOneShotDev _ _).mp h).1
  have hle := (isSPNE_grimK_iff hδ₀ hδ₁ k).mp h
  have hpos : 0 < δ := by
    by_contra hle0
    have h0 : δ = 0 := le_antisymm (not_lt.mp hle0) hδ₀
    subst h0
    simp only [zero_pow (Nat.succ_ne_zero k), add_zero, mul_zero] at hle
    linarith
  have hpow : 0 < δ ^ (k + 1) := pow_pos hpos (k + 1)
  linarith

/-- One-period punishment (`k = 1`) is never an SPNE for any `0 ≤ δ < 1` on NRTV's payoffs. -/
theorem not_isSPNE_grimK_one {δ : ℝ} :
    ¬ IsSPNE δ (grimK 1) (grimK 1) := by
  intro h
  obtain ⟨hδ₀, hδ₁⟩ := ((isSPNE_iff_noOneShotDev _ _).mp h).1
  have h := (isSPNE_grimK_iff hδ₀ hδ₁ 1).mp h
  simp only [Nat.reduceAdd] at h
  nlinarith [h, sq_pos_of_pos (sub_pos.mpr hδ₁)]

/-! ### Post-match optimality across all realized partner types -/

/-- Realized post-match continuation payoff in a stationary MDP after finite history `h`, current
state `s`, and observed partner type `p`, under deterministic history-dependent policy `π`. Unlike
`StationaryMDP.mdpContPayoff` (which averages over `M.partnerDist` before the match), this
evaluates the realized `(s, p)` encounter directly, including zero-probability off-path partner
types `M.partnerDist p = 0`. -/
@[expose] noncomputable def postMatchContPayoff {S P A : Type*} [Fintype S] [Fintype P]
    (M : StationaryMDP S P A) (γ : ℝ) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) (p : P) : ℝ :=
  M.bellmanVal γ s p (π h s p) (M.mdpContPayoff γ π (h ++ [(s, p)]))

/-- **Post-match optimality** for a single-agent stationary repeated-game MDP: no deterministic
history-dependent policy `π'` strictly improves `postMatchContPayoff` at any finite history `h`,
state `s`, and realized partner type `p`, including zero-probability off-path partner types
`M.partnerDist p = 0`. This characterizes single-agent post-match best response against an
exogenous i.i.d. mean-field partner distribution rather than a full multi-agent population SPNE. -/
@[expose] def IsPostMatchOptimalPolicy {S P A : Type*} [Fintype S] [Fintype P]
    (M : StationaryMDP S P A) (γ : ℝ) (π : MDPPolicy S P A) : Prop :=
  ∀ (h : List (S × P)) (s : S) (p : P) (π' : MDPPolicy S P A),
    postMatchContPayoff M γ π' h s p ≤ postMatchContPayoff M γ π h s p

/-- Post-match optimality across all partner types implies pre-match `StationaryMDP.IsOptimalPolicy`
(averaging over `M.partnerDist`). -/
theorem IsPostMatchOptimalPolicy.isOptimalPolicy {S P A : Type*} [Fintype S] [Fintype P]
    {M : StationaryMDP S P A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {π : MDPPolicy S P A}
    (hpost : IsPostMatchOptimalPolicy M γ π) : M.IsOptimalPolicy γ π := by
  intro h s π'
  rw [M.mdpContPayoff_bellman hγ₀ hγ₁ π' h s, M.mdpContPayoff_bellman hγ₀ hγ₁ π h s]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hpost h s p π') (M.isMixedStrategy_partnerDist.nonneg p)

/-- Stationary one-shot characterization of `IsPostMatchOptimalPolicy`: when `V` satisfies the
stationary Bellman equation for `act`, `stationaryPolicy act` is post-match optimal across all
histories, states, and partner types (without requiring `0 < M.partnerDist p`) if and only if no
stage action `a` improves `M.bellmanVal γ s p · V` at any `(s, p)`. -/
theorem isPostMatchOptimalPolicy_stationary_iff {S P A : Type*} [Fintype S] [Fintype P]
    {M : StationaryMDP S P A} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {act : S → P → A} {V : S → ℝ}
    (hV : ∀ s : S, V s = ∑ p : P, M.partnerDist p *
      ((1 - γ) * M.stagePayoff s p (act s p) +
        γ * ∑ s' : S, M.nextDist s p (act s p) s' * V s')) :
    IsPostMatchOptimalPolicy M γ (stationaryPolicy act) ↔
      ∀ (s : S) (p : P) (a : A),
        M.bellmanVal γ s p a V ≤ M.bellmanVal γ s p (act s p) V := by
  have hval (h : List (S × P)) : M.mdpContPayoff γ (stationaryPolicy act) h = V :=
    funext fun s' => M.mdpContPayoff_stationary_eq hγ₀ hγ₁ hV h s'
  constructor
  · intro hpost s p a
    classical
    let π' : MDPPolicy S P A := fun h' s' p' =>
      if h' = [] ∧ s' = s ∧ p' = p then a else act s' p'
    have hexp (t : ℕ) : ∀ (h' : List (S × P)) (s' : S), h' ≠ [] →
        M.expectedStagePayoff π' t h' s' =
          M.expectedStagePayoff (stationaryPolicy act) t h' s' := by
      induction t with
      | zero =>
        intro h' s' hne
        simp [StationaryMDP.expectedStagePayoff, π', hne]
      | succ t ih =>
        intro h' s' hne
        simp only [StationaryMDP.expectedStagePayoff, π', hne, false_and, ↓reduceIte,
          stationaryPolicy_apply]
        refine sum_congr rfl fun p' _ => congrArg _ <| sum_congr rfl fun s'' _ =>
          congrArg _ (ih _ s'' (by simp))
    have htail : M.mdpContPayoff γ π' [(s, p)] = V := by
      rw [← hval [(s, p)]]
      funext s'
      exact congrArg (discountedPayoff γ) (funext fun t => hexp t [(s, p)] s' (by simp))
    have hdev := hpost [] s p π'
    simpa only [postMatchContPayoff, List.nil_append, π', true_and, ↓reduceIte,
      stationaryPolicy_apply, htail, hval] using hdev
  · intro hbell
    have hopt : M.IsOptimalPolicy γ (stationaryPolicy act) :=
      (M.isOptimalPolicy_stationary_iff hγ₀ hγ₁ hV).2 fun s p a _ => hbell s p a
    intro h s p π'
    simp only [postMatchContPayoff, stationaryPolicy_apply, hval]
    exact (M.bellmanVal_mono hγ₀ s p (π' h s p) fun s' => by
      simpa only [hval] using hopt (h ++ [(s, p)]) s' π').trans (hbell s p (π' h s p))

/-! ### Random-matching population games: Reputational-Grim and Personalized-Grim -/

/-- Single-agent random-matching MDP for **Reputational-Grim** ([FriedmanResnickSami2007, §27.2,
p. 681]): `s : Bool` is the player's public standing (`true` = good, `false` = bad) and `p : Bool`
is the matched partner's public standing (`true` = good with on-path probability `1`, `false` =
off-path bad with probability `0`). A partner cooperates iff `s && p`; transitions enforce
standing-preserving punishment (`s && (!p || decide (a = .cooperate))`), so defecting against a
bad partner preserves good standing. -/
@[expose] def repGrimMDP : StationaryMDP Bool Bool PDAction where
  partnerDist
    | true => 1
    | false => 0
  isMixedStrategy_partnerDist :=
    isMixedStrategy_iff.mpr ⟨fun p => by cases p <;> norm_num, by simp⟩
  stagePayoff s p a := pdPayoff a (if s && p then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s p a s' := if s' = (s && (!p || decide (a = .cooperate))) then 1 else 0
  isMixedStrategy_nextDist s p a := by
    simpa only [← Pi.single_apply] using
      isMixedStrategy_single (s && (!p || decide (a = .cooperate)))

/-- Reputational-Grim stationary rule: cooperate when both self and partner are in good standing
(`true, true`), and defect otherwise [FriedmanResnickSami2007, §27.2, p. 681]. -/
@[expose] def repGrimAct : Bool → Bool → PDAction
  | true, true => .cooperate
  | _, _ => .defect

private theorem repGrim_bellman (δ : ℝ) (s : Bool) :
    (if s then (1 : ℝ) else 0) = ∑ p : Bool, repGrimMDP.partnerDist p *
      ((1 - δ) * repGrimMDP.stagePayoff s p (repGrimAct s p) +
        δ * ∑ s' : Bool,
          repGrimMDP.nextDist s p (repGrimAct s p) s' * (if s' then (1 : ℝ) else 0)) := by
  cases s <;> simp [repGrimMDP, repGrimAct, pdPayoff]

/-- **Single-agent post-match optimality characterization of Reputational-Grim**
([FriedmanResnickSami2007, §27.2, p. 681]): against the exogenous on-path partner distribution
extended with off-path bad partners (`p = false`) and standing-preserving punishment,
Reputational-Grim is post-match optimal across all histories, states, and partner standings if and
only if `1 / 2 ≤ δ`. -/
theorem isPostMatchOptimalPolicy_repGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPostMatchOptimalPolicy repGrimMDP δ (stationaryPolicy repGrimAct) ↔ 1 / 2 ≤ δ := by
  rw [isPostMatchOptimalPolicy_stationary_iff hδ₀ hδ₁ (repGrim_bellman δ)]
  refine ⟨fun h => ?_, fun hδ s p a => ?_⟩
  · have hdev := h true true .defect
    simp only [StationaryMDP.bellmanVal, repGrimMDP, repGrimAct, pdPayoff, Fintype.sum_bool] at hdev
    norm_num at hdev
    linarith
  · cases s <;> cases p <;> cases a <;>
      simp only [StationaryMDP.bellmanVal, repGrimMDP, repGrimAct, pdPayoff, Fintype.sum_bool] <;>
      norm_num <;> linarith

/-- **Single-agent stationary-MDP optimality characterization of Reputational-Grim**
([FriedmanResnickSami2007, §27.2, p. 681]): against positive-probability on-path partners
(`p = true`), Reputational-Grim is optimal over all deterministic history-dependent policies if and
only if `1 / 2 ≤ δ` (strengthened to all partner standings including off-path bad partners by
`isPostMatchOptimalPolicy_repGrim_iff`). -/
theorem isOptimalPolicy_repGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    repGrimMDP.IsOptimalPolicy δ (stationaryPolicy repGrimAct) ↔ 1 / 2 ≤ δ := by
  refine ⟨fun h => ?_, fun hδ =>
    ((isPostMatchOptimalPolicy_repGrim_iff hδ₀ hδ₁).2 hδ).isOptimalPolicy hδ₀ hδ₁⟩
  have hdev := (repGrimMDP.isOptimalPolicy_stationary_iff hδ₀ hδ₁ (repGrim_bellman δ)).1 h
    true true .defect (by simp [repGrimMDP])
  simp only [repGrimMDP, repGrimAct, pdPayoff, Fintype.sum_bool] at hdev
  norm_num at hdev
  linarith

/-- Full `N`-partner random-matching MDP for **Personalized-Grim** against `N` partners (`1 ≤ N`,
[FriedmanResnickSami2007, §27.2, p. 681; Exercise 27.5, p. 697]): state `s : Fin N → Bool` tracks
the player's independent pairwise standing with every partner `j : Fin N` (`true` = cooperative,
`false` = permanent punishment), and each round matches a partner `j : Fin N` uniformly with
probability `1 / N`. Choosing action `a` against partner `j` yields `pdPayoff a (if s j then C else
D)` and updates only coordinate `j` to `s j && decide (a = .cooperate)`. -/
@[expose] noncomputable def persGrimMDP {N : ℕ} (hN : 1 ≤ N) :
    StationaryMDP (Fin N → Bool) (Fin N) PDAction where
  partnerDist _ := 1 / (N : ℝ)
  isMixedStrategy_partnerDist := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine isMixedStrategy_iff.mpr ⟨fun _ => by positivity, ?_⟩
    simp [hNpos.ne']
  stagePayoff s j a := pdPayoff a (if s j then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s j a s' :=
    if s' = Function.update s j (s j && decide (a = .cooperate)) then 1 else 0
  isMixedStrategy_nextDist s j a := by
    simpa only [← Pi.single_apply] using
      isMixedStrategy_single (Function.update s j (s j && decide (a = .cooperate)))

/-- Personalized-Grim stationary rule against `N` partners: cooperate with partner `j` while the
pairwise `j`-standing is good (`s j = true`) and defect against partner `j` once broken
(`s j = false`) [FriedmanResnickSami2007, §27.2, p. 681; Exercise 27.5, p. 697]. -/
@[expose] def persGrimAct {N : ℕ} (s : Fin N → Bool) (j : Fin N) : PDAction :=
  if s j then .cooperate else .defect

private noncomputable def persGrimVal {N : ℕ} (s : Fin N → Bool) : ℝ :=
  ((univ.filter fun j : Fin N => s j).card : ℝ) / (N : ℝ)

private theorem persGrimVal_update_false {N : ℕ} {s : Fin N → Bool} {j : Fin N}
    (hs : s j = true) :
    persGrimVal (Function.update s j false) = persGrimVal s - 1 / (N : ℝ) := by
  have hj : j ∈ univ.filter fun k : Fin N => s k := mem_filter.mpr ⟨mem_univ j, hs⟩
  have hfilt : (univ.filter fun k : Fin N => Function.update s j false k) =
      (univ.filter fun k : Fin N => s k).erase j := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
  have hpos : 1 ≤ (univ.filter fun k : Fin N => s k).card := card_pos.mpr ⟨j, hj⟩
  simp only [persGrimVal, hfilt, card_erase_of_mem hj, Nat.cast_sub hpos, Nat.cast_one, sub_div]

private theorem persGrim_bellman {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) (s : Fin N → Bool) :
    persGrimVal s = ∑ j : Fin N, (persGrimMDP hN).partnerDist j *
      ((1 - δ) * (persGrimMDP hN).stagePayoff s j (persGrimAct s j) +
        δ * ∑ s' : Fin N → Bool,
          (persGrimMDP hN).nextDist s j (persGrimAct s j) s' * persGrimVal s') := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (j : Fin N) :
      (1 - δ) * (persGrimMDP hN).stagePayoff s j (persGrimAct s j) +
        δ * ∑ s' : Fin N → Bool,
          (persGrimMDP hN).nextDist s j (persGrimAct s j) s' * persGrimVal s' =
      (1 - δ) * (if s j then (1 : ℝ) else 0) + δ * persGrimVal s := by
    have hupd : Function.update s j (s j && decide (persGrimAct s j = .cooperate)) = s := by
      cases hs : s j <;> simp [persGrimAct, hs]
    have hst : (persGrimMDP hN).stagePayoff s j (persGrimAct s j) =
        if s j then (1 : ℝ) else 0 := by
      cases hs : s j <;> simp [persGrimMDP, persGrimAct, hs, pdPayoff]
    rw [hst]
    simp [persGrimMDP, hupd]
  simp_rw [hterm]
  simp only [persGrimMDP, ← mul_sum, sum_add_distrib, ← mul_sum, sum_boole, sum_const,
    card_fin, nsmul_eq_mul, persGrimVal]
  field_simp [hNpos.ne']
  ring

/-- **Exercise 27.5 (single-agent post-match optimality against `N` Personalized-Grim partners)**
([FriedmanResnickSami2007, §27.2, p. 681; Exercise 27.5, p. 697]): in the full `N`-partner state
space `Fin N → Bool` (`1 ≤ N`), `stationaryPolicy persGrimAct` is post-match optimal over all
deterministic history-dependent policies against `N` Personalized-Grim partners if and only if
`(N : ℝ) / (N + 1) ≤ δ`. -/
theorem isPostMatchOptimalPolicy_persGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    IsPostMatchOptimalPolicy (persGrimMDP hN) δ (stationaryPolicy persGrimAct) ↔
      (N : ℝ) / ((N : ℝ) + 1) ≤ δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum (x : Fin N → Bool) :
      (∑ s' : Fin N → Bool, (if s' = x then (1 : ℝ) else 0) * persGrimVal s') = persGrimVal x := by
    simp
  rw [isPostMatchOptimalPolicy_stationary_iff hδ₀ hδ₁ (persGrim_bellman hN)]
  refine ⟨fun h => ?_, fun hδ s j a => ?_⟩
  · let allGood : Fin N → Bool := fun _ => true
    let j0 : Fin N := ⟨0, hN⟩
    have hdev := h allGood j0 .defect
    have hupd : Function.update allGood j0 true = allGood := by simp [allGood]
    simp only [StationaryMDP.bellmanVal, persGrimMDP, persGrimAct, allGood, pdPayoff, ↓reduceIte,
      Bool.true_and, decide_true, decide_false, reduceCtorEq, hsum, hupd] at hdev
    rw [persGrimVal_update_false (s := allGood) (j := j0) rfl] at hdev
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hdev hNpos.le
    field_simp [hNpos.ne'] at hmul
    nlinarith
  · cases hs : s j with
    | false =>
      have hupd : Function.update s j false = s := by simp [hs]
      cases a <;>
        simp only [StationaryMDP.bellmanVal, persGrimMDP, persGrimAct, hs, pdPayoff, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, hsum, hupd]
      · linarith
      · exact le_rfl
    | true =>
      have hupd : Function.update s j true = s := by simp [hs]
      cases a with
      | cooperate => simp [persGrimAct, hs]
      | defect =>
        simp only [StationaryMDP.bellmanVal, persGrimMDP, persGrimAct, hs, pdPayoff, Bool.true_and,
          ↓reduceIte, decide_true, decide_false, reduceCtorEq, hsum, hupd,
          persGrimVal_update_false hs]
        rw [div_le_iff₀ (by positivity)] at hδ
        have hrew : (1 - δ) * 1 + δ * persGrimVal s -
            ((1 - δ) * 2 + δ * (persGrimVal s - 1 / (N : ℝ))) =
            (δ * ((N : ℝ) + 1) - (N : ℝ)) / (N : ℝ) := by
          field_simp [hNpos.ne']
          ring
        linarith [div_nonneg (show 0 ≤ δ * ((N : ℝ) + 1) - (N : ℝ) by linarith) hNpos.le]

/-- **Exercise 27.5 (single-agent stationary-MDP optimality against `N` Personalized-Grim
partners)** ([FriedmanResnickSami2007, §27.2, p. 681; Exercise 27.5, p. 697]): in the full
`N`-partner state space `Fin N → Bool` (`1 ≤ N`, where every partner `j : Fin N` has positive
matching probability `1 / N`), `stationaryPolicy persGrimAct` is optimal over all deterministic
history-dependent policies if and only if `(N : ℝ) / (N + 1) ≤ δ`. -/
theorem isOptimalPolicy_persGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {N : ℕ} (hN : 1 ≤ N) :
    (persGrimMDP hN).IsOptimalPolicy δ (stationaryPolicy persGrimAct) ↔
      (N : ℝ) / ((N : ℝ) + 1) ≤ δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun h => ?_, fun hδ =>
    ((isPostMatchOptimalPolicy_persGrim_iff hδ₀ hδ₁ hN).2 hδ).isOptimalPolicy hδ₀ hδ₁⟩
  have hosd := ((persGrimMDP hN).isOptimalPolicy_stationary_iff hδ₀ hδ₁ (persGrim_bellman hN)).1 h
  exact (isPostMatchOptimalPolicy_persGrim_iff hδ₀ hδ₁ hN).1
    ((isPostMatchOptimalPolicy_stationary_iff hδ₀ hδ₁ (persGrim_bellman hN)).2
      fun s j a => hosd s j a (by simp [persGrimMDP, hNpos]))

/-! ### Infinite-horizon whitewashing repeated games: Entry Fees & Static Flaw (§27.3-27.3.1) -/

/-- State of a player in the entry-fee Reputational-Grim game [FriedmanResnickSami2007, §27.3,
p. 682]: `entering` (paying upfront registration fee `f` this period, treated as good), `good`
(veteran in good standing), and `bad` (defector). -/
inductive EntryStanding : Type
  | entering
  | good
  | bad
  deriving DecidableEq, Repr

instance : Nonempty EntryStanding := ⟨.entering⟩

instance : Fintype EntryStanding where
  elems := {.entering, .good, .bad}
  complete := fun x => by cases x <;> simp

/-- Action in a whitewashing repeated game: stage Prisoner's Dilemma action together with a choice
`whitewash : Bool` to discard the current pseudonym and re-register for next period. -/
structure WhitewashAction where
  /-- Stage-game Prisoner's Dilemma action. -/
  act : PDAction
  /-- Whether to whitewash (re-register as a fresh identity) at the end of the round. -/
  whitewash : Bool
  deriving DecidableEq, Repr

/-- Single-agent whitewashing MDP with registration fee `f` under Reputational-Grim
([FriedmanResnickSami2007, §27.3, p. 682]): `p : Bool` records the partner's public standing
(`true` = good on-path with probability `1`, `false` = off-path bad with probability `0`). An
`entering` player pays `f`, `entering`/`good` players face `C` from good partners and `D` from bad
partners, `bad` players face `D`, whitewashing transitions to `entering`, and defecting against a
bad partner preserves good standing. -/
@[expose] def entryFeeMDP (f : ℝ) : StationaryMDP EntryStanding Bool WhitewashAction where
  partnerDist
    | true => 1
    | false => 0
  isMixedStrategy_partnerDist :=
    isMixedStrategy_iff.mpr ⟨fun p => by cases p <;> norm_num, by simp⟩
  stagePayoff s p a :=
    match s with
    | .entering => pdPayoff a.act (if p then .cooperate else .defect) - f
    | .good => pdPayoff a.act (if p then .cooperate else .defect)
    | .bad => pdPayoff a.act .defect
  payoffBound := 2 + |f|
  abs_stagePayoff_le s p a := by
    cases s
    · calc |pdPayoff a.act (if p then .cooperate else .defect) - f|
          ≤ |pdPayoff a.act (if p then .cooperate else .defect)| + |f| := abs_sub _ _
        _ ≤ 2 + |f| := add_le_add (abs_pdPayoff_le_two _ _) le_rfl
    · linarith [abs_pdPayoff_le_two a.act (if p then .cooperate else .defect), abs_nonneg f]
    · linarith [abs_pdPayoff_le_two a.act .defect, abs_nonneg f]
  nextDist s p a s' :=
    let next : EntryStanding :=
      if a.whitewash then .entering
      else if s ≠ .bad ∧ (!p ∨ a.act = .cooperate) then .good
      else .bad
    if s' = next then 1 else 0
  isMixedStrategy_nextDist s p a := by
    simpa only [← Pi.single_apply] using isMixedStrategy_single
      (if a.whitewash then EntryStanding.entering
        else if s ≠ .bad ∧ (!p ∨ a.act = .cooperate) then .good else .bad)

/-- Reputational-Grim policy with optimal bad-standing whitewashing choice under registration fee
`f` and discount factor `δ`: cooperate without whitewashing against good partners at `entering` and
`good`, defect without whitewashing against off-path bad partners, and at `bad` defect and
whitewash iff re-entry value `1 - (1 - δ) * f` is positive. -/
@[expose] noncomputable def entryFeeAct (δ f : ℝ) : EntryStanding → Bool → WhitewashAction
  | .entering, true => ⟨.cooperate, false⟩
  | .entering, false => ⟨.defect, false⟩
  | .good, true => ⟨.cooperate, false⟩
  | .good, false => ⟨.defect, false⟩
  | .bad, _ => ⟨.defect, decide (0 < 1 - (1 - δ) * f)⟩

private noncomputable def entryFeeVal (δ f : ℝ) : EntryStanding → ℝ
  | .entering => 1 - (1 - δ) * f
  | .good => 1
  | .bad => δ * max 0 (1 - (1 - δ) * f)

private theorem entryFee_bellman (δ f : ℝ) (s : EntryStanding) :
    entryFeeVal δ f s = ∑ p : Bool, (entryFeeMDP f).partnerDist p *
      ((1 - δ) * (entryFeeMDP f).stagePayoff s p (entryFeeAct δ f s p) +
        δ * ∑ s' : EntryStanding,
          (entryFeeMDP f).nextDist s p (entryFeeAct δ f s p) s' * entryFeeVal δ f s') := by
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * entryFeeVal δ f s') =
        entryFeeVal δ f x := fun x => by simp
  cases s with
  | entering | good =>
    simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_bool, one_mul, zero_mul,
      add_zero, pdPayoff, ↓reduceIte, Bool.false_eq_true, ne_eq, reduceCtorEq, not_false_eq_true,
      or_true, and_self]
    simp only [entryFeeVal]
    ring
  | bad =>
    simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_bool, one_mul, zero_mul,
      add_zero, pdPayoff, mul_zero, zero_add]
    by_cases hpos : 0 < 1 - (1 - δ) * f
    · simp [hpos, entryFeeVal, max_eq_right hpos.le]
    · simp [hpos, entryFeeVal, max_eq_left (not_lt.mp hpos)]

/-- **Whitewashing breaks Reputational-Grim without fees** ([FriedmanResnickSami2007, §27.3,
p. 682]): when `f = 0`, Reputational-Grim fails optimality for every `0 ≤ δ < 1`. -/
theorem not_isOptimalPolicy_freeWhitewashGrim {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ¬ (entryFeeMDP 0).IsOptimalPolicy δ (stationaryPolicy (entryFeeAct δ 0)) := by
  rw [(entryFeeMDP 0).isOptimalPolicy_stationary_iff hδ₀ hδ₁ (entryFee_bellman δ 0)]
  intro h
  have hdev := h .good true ⟨.defect, true⟩ (by simp [entryFeeMDP])
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * entryFeeVal δ 0 s') =
        entryFeeVal δ 0 x := fun x => by simp
  simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true,
    ne_eq, reduceCtorEq, not_false_eq_true, or_true, and_self] at hdev
  simp only [entryFeeVal, mul_zero, sub_zero] at hdev
  linarith

/-- **Single-agent post-match optimality characterization of entry-fee Reputational-Grim**
([FriedmanResnickSami2007, §27.3, p. 682]; [FriedmanResnick2001]): for `0 < δ < 1`, against the
on-path good-partner distribution extended with off-path bad partners and standing-preserving
punishment, `stationaryPolicy (entryFeeAct δ f)` is post-match optimal across all histories,
states, and partner standings if and only if `1 / 2 ≤ δ ∧ 1 / δ ≤ f`. -/
theorem isPostMatchOptimalPolicy_entryFee_iff {δ f : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    IsPostMatchOptimalPolicy (entryFeeMDP f) δ (stationaryPolicy (entryFeeAct δ f)) ↔
      1 / 2 ≤ δ ∧ 1 / δ ≤ f := by
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * entryFeeVal δ f s') =
        entryFeeVal δ f x := fun x => by simp
  rw [isPostMatchOptimalPolicy_stationary_iff hδ₀.le hδ₁ (entryFee_bellman δ f)]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hδ, hf⟩ s p ⟨act, w⟩ => ?_⟩
  · have hnoWW := h .good true ⟨.defect, false⟩
    simp only [StationaryMDP.bellmanVal, entryFeeMDP, entryFeeAct, hsum, pdPayoff,
      ↓reduceIte, Bool.false_eq_true, ne_eq, reduceCtorEq, not_false_eq_true, Bool.not_true,
      false_or, or_true, and_self, and_false] at hnoWW
    simp only [entryFeeVal] at hnoWW
    have h0 : 0 ≤ max 0 (1 - (1 - δ) * f) := le_max_left _ _
    linarith [mul_nonneg hδ₀.le (mul_nonneg hδ₀.le h0)]
  · have hWW := h .good true ⟨.defect, true⟩
    simp only [StationaryMDP.bellmanVal, entryFeeMDP, entryFeeAct, hsum, pdPayoff,
      ↓reduceIte, Bool.false_eq_true, ne_eq, reduceCtorEq, not_false_eq_true, or_true,
      and_self] at hWW
    simp only [entryFeeVal] at hWW
    rw [div_le_iff₀ hδ₀]
    nlinarith
  · have hδf : 1 ≤ f * δ := (div_le_iff₀ hδ₀).mp hf
    have hf_pos : 0 < f := by nlinarith
    have hvEnt_le : 1 - (1 - δ) * f ≤ 1 := by nlinarith
    have hnoWW_bound : (1 - δ) * 2 + δ * (δ * max 0 (1 - (1 - δ) * f)) ≤ (1 - δ) * 1 + δ * 1 := by
      rcases le_total 0 (1 - (1 - δ) * f) with h0 | h0
      · rw [max_eq_right h0]
        have hvEnt_bound : δ * (1 - (1 - δ) * f) ≤ 2 * δ - 1 := by nlinarith
        nlinarith
      · rw [max_eq_left h0]
        linarith
    cases s with
    | entering | good =>
      cases p <;> cases act <;> cases w <;>
        simp only [StationaryMDP.bellmanVal, entryFeeMDP, entryFeeAct, hsum, pdPayoff,
          ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, ne_eq, reduceCtorEq,
          not_false_eq_true, true_or, false_or, or_true, and_self, and_false] <;>
        simp only [entryFeeVal] <;>
        nlinarith [hnoWW_bound]
    | bad =>
      by_cases hpos : 0 < 1 - (1 - δ) * f
      · have hmul : δ * (δ * (1 - (1 - δ) * f)) ≤ δ * (1 - (1 - δ) * f) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos.le hδ₁.le) hδ₀.le
        cases p <;> cases act <;> cases w <;>
          simp only [StationaryMDP.bellmanVal, entryFeeMDP, entryFeeAct, hsum, pdPayoff,
            hpos, decide_true, ↓reduceIte, Bool.false_eq_true, ne_eq, reduceCtorEq,
            not_true_eq_false, false_and] <;>
          simp only [entryFeeVal, max_eq_right hpos.le] <;>
          linarith
      · cases p <;> cases act <;> cases w <;>
          simp only [StationaryMDP.bellmanVal, entryFeeMDP, entryFeeAct, hsum, pdPayoff,
            hpos, decide_false, ↓reduceIte, Bool.false_eq_true, ne_eq, reduceCtorEq,
            not_true_eq_false, false_and] <;>
          simp only [entryFeeVal, max_eq_left (not_lt.mp hpos)] <;>
          nlinarith [not_lt.mp hpos]

/-- **Single-agent stationary-MDP optimality characterization of entry-fee Reputational-Grim**
([FriedmanResnickSami2007, §27.3, p. 682]; [FriedmanResnick2001]): for `0 < δ < 1`, against
positive-probability on-path good partners, Reputational-Grim with registration fee `f` is optimal
over all deterministic history-dependent whitewashing policies if and only if
`1 / 2 ≤ δ ∧ 1 / δ ≤ f` (strengthened to all partner standings including off-path bad partners by
`isPostMatchOptimalPolicy_entryFee_iff`). -/
theorem isOptimalPolicy_entryFee_iff {δ f : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (entryFeeMDP f).IsOptimalPolicy δ (stationaryPolicy (entryFeeAct δ f)) ↔
      1 / 2 ≤ δ ∧ 1 / δ ≤ f := by
  refine ⟨fun h => ?_, fun hcond =>
    ((isPostMatchOptimalPolicy_entryFee_iff hδ₀ hδ₁).2 hcond).isOptimalPolicy hδ₀.le hδ₁⟩
  have hosd :=
    ((entryFeeMDP f).isOptimalPolicy_stationary_iff hδ₀.le hδ₁ (entryFee_bellman δ f)).1 h
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * entryFeeVal δ f s') =
        entryFeeVal δ f x := fun x => by simp
  refine ⟨?_, ?_⟩
  · have hnoWW := hosd .good true ⟨.defect, false⟩ (by simp [entryFeeMDP])
    simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true,
      ne_eq, reduceCtorEq, not_false_eq_true, Bool.not_true, false_or, or_true, and_self,
      and_false] at hnoWW
    simp only [entryFeeVal] at hnoWW
    have h0 : 0 ≤ max 0 (1 - (1 - δ) * f) := le_max_left _ _
    linarith [mul_nonneg hδ₀.le (mul_nonneg hδ₀.le h0)]
  · have hWW := hosd .good true ⟨.defect, true⟩ (by simp [entryFeeMDP])
    simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true,
      ne_eq, reduceCtorEq, not_false_eq_true, or_true, and_self] at hWW
    simp only [entryFeeVal] at hWW
    rw [div_le_iff₀ hδ₀]
    nlinarith

/-- Static-model flaw of §27.3.1 ([FriedmanResnickSami2007, §27.3.1, p. 683]): without exogenous
arrivals, any newcomer after period `0` is provably a whitewasher, so permanently defecting
against post-period-`0` arrivals (`s = false`) while cooperating among original compliant players
(`s = true`) deters both defection and whitewashing with zero welfare loss. Partner type `p : Bool`
includes both on-path compliant partners (`true`, weight `1`) and off-path excluded partners
(`false`, weight `0`) with standing-preserving punishment. -/
@[expose] def excludePostInitialMDP : StationaryMDP Bool Bool WhitewashAction where
  partnerDist
    | true => 1
    | false => 0
  isMixedStrategy_partnerDist :=
    isMixedStrategy_iff.mpr ⟨fun p => by cases p <;> norm_num, by simp⟩
  stagePayoff s p a := pdPayoff a.act (if s && p then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s p a s' :=
    if s' = (!a.whitewash && s && (!p || decide (a.act = .cooperate))) then 1 else 0
  isMixedStrategy_nextDist s p a := by
    simpa only [← Pi.single_apply] using
      isMixedStrategy_single (!a.whitewash && s && (!p || decide (a.act = .cooperate)))

/-- Stationary policy for the static post-initial exclusion norm: cooperate without whitewashing
when both self and partner are original compliant players (`true, true`), and defect without
whitewashing otherwise. -/
@[expose] def excludePostInitialAct : Bool → Bool → WhitewashAction
  | true, true => ⟨.cooperate, false⟩
  | _, _ => ⟨.defect, false⟩

private theorem excludePostInitial_bellman (δ : ℝ) (s : Bool) :
    (if s then (1 : ℝ) else 0) = ∑ p : Bool, excludePostInitialMDP.partnerDist p *
      ((1 - δ) * excludePostInitialMDP.stagePayoff s p (excludePostInitialAct s p) +
        δ * ∑ s' : Bool,
          excludePostInitialMDP.nextDist s p (excludePostInitialAct s p) s' *
            (if s' then (1 : ℝ) else 0)) := by
  cases s <;> simp [excludePostInitialMDP, excludePostInitialAct, pdPayoff]

/-- **Equilibrium payoff under post-initial exclusion** ([FriedmanResnickSami2007, §27.3.1,
p. 683]): starting from state `s` after any finite history `h`, permanent exclusion yields
discounted payoff `1` on the compliant path (`s = true`, welfare `2`) and `0` once excluded
(`s = false`). -/
theorem mdpContPayoff_excludePostInitial {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (h : List (Bool × Bool)) (s : Bool) :
    excludePostInitialMDP.mdpContPayoff δ (stationaryPolicy excludePostInitialAct) h s =
      if s then 1 else 0 :=
  excludePostInitialMDP.mdpContPayoff_stationary_eq hδ₀ hδ₁ (excludePostInitial_bellman δ) h s

/-- **Static-model flaw (post-match optimality)** ([FriedmanResnickSami2007, §27.3.1, p. 683]):
without exogenous newcomers, permanent exclusion of post-initial arrivals is single-agent
post-match optimal across all histories, states, and partner standings (including off-path excluded
partners) if and only if `1 / 2 ≤ δ`. -/
theorem isPostMatchOptimalPolicy_excludePostInitial_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    IsPostMatchOptimalPolicy excludePostInitialMDP δ (stationaryPolicy excludePostInitialAct) ↔
      1 / 2 ≤ δ := by
  rw [isPostMatchOptimalPolicy_stationary_iff hδ₀ hδ₁ (excludePostInitial_bellman δ)]
  refine ⟨fun h => ?_, fun hδ s p ⟨act, w⟩ => ?_⟩
  · have hdev := h true true ⟨.defect, true⟩
    simp only [StationaryMDP.bellmanVal, excludePostInitialMDP, excludePostInitialAct, pdPayoff,
      Fintype.sum_bool] at hdev
    norm_num at hdev
    linarith
  · cases s <;> cases p <;> cases act <;> cases w <;>
      simp only [StationaryMDP.bellmanVal, excludePostInitialMDP, excludePostInitialAct, pdPayoff,
        Fintype.sum_bool] <;>
      norm_num <;> linarith

/-- **Static-model flaw (pre-match stationary-MDP optimality)** ([FriedmanResnickSami2007, §27.3.1,
p. 683]): without exogenous newcomers, permanent exclusion of post-initial arrivals is single-agent
optimal against positive-probability on-path partners iff `1 / 2 ≤ δ` (with equilibrium payoff
proved in `mdpContPayoff_excludePostInitial` and off-path post-match optimality in
`isPostMatchOptimalPolicy_excludePostInitial_iff`). -/
theorem isOptimalPolicy_excludePostInitial_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    excludePostInitialMDP.IsOptimalPolicy δ (stationaryPolicy excludePostInitialAct) ↔
      1 / 2 ≤ δ := by
  refine ⟨fun h => ?_, fun hδ =>
    ((isPostMatchOptimalPolicy_excludePostInitial_iff hδ₀ hδ₁).2 hδ).isOptimalPolicy hδ₀ hδ₁⟩
  have hdev := (excludePostInitialMDP.isOptimalPolicy_stationary_iff hδ₀ hδ₁
    (excludePostInitial_bellman δ)).1 h true true ⟨.defect, true⟩ (by simp [excludePostInitialMDP])
  simp only [excludePostInitialMDP, excludePostInitialAct, pdPayoff, Fintype.sum_bool] at hdev
  norm_num at hdev
  linarith

/-! ### Dynamic turnover & accidental-defection noise Pay-Your-Dues (§27.3-27.3.1, Ex. 27.4) -/

instance : Nonempty ReputationStanding := ⟨.newcomer⟩

instance : Fintype ReputationStanding where
  elems := {.newcomer, .goodVeteran, .badVeteran}
  complete := fun s => by cases s <;> simp

/-- Expand a finite sum over `ReputationStanding` into its three constructors. -/
theorem sum_reputationStanding (f : ReputationStanding → ℝ) :
    (∑ p : ReputationStanding, f p) = f .newcomer + f .goodVeteran + f .badVeteran := by
  change ∑ p ∈ ({.newcomer, .goodVeteran, .badVeteran} : Finset ReputationStanding), f p = _
  simp [add_assoc]

private theorem sum_two_mul {X : Type*} [Fintype X] [DecidableEq X] {a b : X} (hab : a ≠ b)
    (c₁ c₂ : ℝ) (f : X → ℝ) :
    ∑ x : X, (if x = a then c₁ else if x = b then c₂ else 0) * f x = c₁ * f a + c₂ * f b := by
  rw [← add_sum_erase _ _ (mem_univ a), ite_eq_left rfl]
  congr 1
  rw [sum_congr rfl fun x hx => by rw [ite_eq_right (mem_erase.mp hx).1]]
  simp [hab.symm]

private theorem isMixedStrategy_two {X : Type*} [Fintype X] [DecidableEq X] {a b : X}
    (hab : a ≠ b) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsMixedStrategy (fun x : X => if x = a then 1 - ε else if x = b then ε else 0) :=
  isMixedStrategy_iff.mpr ⟨fun x => by split_ifs <;> linarith, by
    simpa only [mul_one, sub_add_cancel] using sum_two_mul hab (1 - ε) ε (fun _ => 1)⟩

/-- Dynamic turnover and execution-noise **Pay-Your-Dues (`PYD`)** single-agent repeated-game MDP
([FriedmanResnickSami2007, §27.3-27.3.1, pp. 682-683; Exercise 27.4, p. 697]): partner standing
`p : ReputationStanding` is drawn from `(q, 1 - q, 0)` on `(.newcomer, .goodVeteran, .badVeteran)`
for newcomer fraction `q ∈ [0, 1)`. Partners intend `pydAction p s`; any intended `C` accidentally
slips to `D` with probability `ε ∈ [0, 1)`, resetting a compliant player to `.newcomer`, whereas
prescribed punishment `D` (including against off-path `.badVeteran` partners) preserves/earns
`.goodVeteran` standing. -/
@[expose] def pydDynamicMDP {q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    StationaryMDP ReputationStanding ReputationStanding WhitewashAction where
  partnerDist
    | .newcomer => q
    | .goodVeteran => 1 - q
    | .badVeteran => 0
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr
    ⟨fun p => by cases p <;> linarith, by rw [sum_reputationStanding]; ring⟩
  stagePayoff s p a :=
    let partnerCoopProb : ℝ := if pydAction p s = .cooperate then 1 - ε else 0
    let selfCoopProb : ℝ := if a.act = .cooperate then 1 - ε else 0
    2 * partnerCoopProb - selfCoopProb
  payoffBound := 2
  abs_stagePayoff_le s p a := by
    cases s <;> cases p <;> cases a.act <;>
      simp only [pydAction, ↓reduceIte, reduceCtorEq, mul_zero, sub_zero, zero_sub] <;>
      rw [abs_le] <;> constructor <;> linarith
  nextDist s p a s' :=
    if a.whitewash then (if s' = .newcomer then 1 else 0)
    else if s = .badVeteran then (if s' = .badVeteran then 1 else 0)
    else match pydAction s p with
    | .cooperate =>
      if a.act = .cooperate then
        (if s' = .goodVeteran then 1 - ε else if s' = .newcomer then ε else 0)
      else (if s' = .badVeteran then 1 else 0)
    | .defect =>
      if a.act = .defect then (if s' = .goodVeteran then 1 else 0)
      else (if s' = .badVeteran then 1 - ε else if s' = .goodVeteran then ε else 0)
  isMixedStrategy_nextDist s p a := by
    cases a.whitewash <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases s <;> cases p <;> cases a.act <;>
        simp only [pydAction, ↓reduceIte, reduceCtorEq]
      all_goals
        first
        | exact isMixedStrategy_two (by decide) hε₀ hε₁
        | simpa only [← Pi.single_apply] using isMixedStrategy_single ReputationStanding.badVeteran
        | simpa only [← Pi.single_apply] using isMixedStrategy_single ReputationStanding.goodVeteran
    · simpa only [← Pi.single_apply] using isMixedStrategy_single ReputationStanding.newcomer

/-- Stationary Pay-Your-Dues policy across all `ReputationStanding` partner types with whitewashing
from `.badVeteran` ([FriedmanResnickSami2007, §27.3-27.3.1, pp. 682-683]): follow `pydAction s p`
without whitewashing when `.newcomer` or `.goodVeteran`, and defect + whitewash when
`.badVeteran`. -/
@[expose] def pydDynamicAct (s p : ReputationStanding) : WhitewashAction :=
  ⟨pydAction s p, decide (s = .badVeteran)⟩

/-- Exact stationary `goodVeteran` continuation value under dynamic PYD with newcomer fraction `q`
and accidental-defection probability `ε`. -/
@[expose] noncomputable def pydVetValue (δ q ε : ℝ) : ℝ :=
  ((1 + q) * (1 - ε) * (1 - δ * ε) + δ * (1 - q) * ε * (2 * q - 1) * (1 - ε)) /
    (1 - δ * q * ε)

/-- Exact stationary `newcomer` continuation value under dynamic PYD with newcomer fraction `q`
and accidental-defection probability `ε`. -/
@[expose] noncomputable def pydNewValue (δ q ε : ℝ) : ℝ :=
  ((2 * q - 1) * (1 - ε) * (1 - δ * (1 - (1 - q) * ε)) +
    δ * (1 - ε) * (1 + q) * (1 - ε)) / (1 - δ * q * ε)

/-- Exact continuation-value gap `pydVetValue - pydNewValue` in the dynamic turnover + noise PYD
model. -/
theorem pydVetValue_sub_pydNewValue (δ q ε : ℝ) :
    pydVetValue δ q ε - pydNewValue δ q ε = (1 - δ) * (2 - q) * (1 - ε) / (1 - δ * q * ε) := by
  simp only [pydVetValue, pydNewValue, ← sub_div]
  congr 1
  ring

private noncomputable def pydDynamicVal (δ q ε : ℝ) : ReputationStanding → ℝ
  | .goodVeteran => pydVetValue δ q ε
  | .newcomer => pydNewValue δ q ε
  | .badVeteran => δ * pydNewValue δ q ε

private theorem pydDynamic_bellman {δ q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hden : 1 - δ * q * ε ≠ 0) (s : ReputationStanding) :
    pydDynamicVal δ q ε s = ∑ p : ReputationStanding,
      (pydDynamicMDP hq₀ hq₁ hε₀ hε₁).partnerDist p *
        ((1 - δ) * (pydDynamicMDP hq₀ hq₁ hε₀ hε₁).stagePayoff s p (pydDynamicAct s p) +
          δ * ∑ s' : ReputationStanding,
            (pydDynamicMDP hq₀ hq₁ hε₀ hε₁).nextDist s p (pydDynamicAct s p) s' *
              pydDynamicVal δ q ε s') := by
  cases s <;>
    simp only [pydDynamicMDP, pydDynamicAct, pydAction, sum_reputationStanding, Bool.false_eq_true,
      ↓reduceIte, decide_true, decide_false, reduceCtorEq, zero_mul, one_mul, add_zero,
      zero_add] <;>
    simp only [pydDynamicVal, pydVetValue, pydNewValue] <;>
    grind

/-- **Single-agent post-match optimality characterization of dynamic Pay-Your-Dues**
([FriedmanResnickSami2007, §27.3-27.3.1, pp. 682-683; Exercise 27.4, p. 697]): for `0 < δ < 1`,
newcomer fraction `0 ≤ q < 1`, and execution noise `0 ≤ ε < 1`, `stationaryPolicy pydDynamicAct`
is post-match optimal across all histories, states, and all three `ReputationStanding` partner
types (including zero-probability `.newcomer` at `q = 0` and off-path `.badVeteran`) if and only if
`1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)`. At `q = 0, ε = 0`, this reduces to `1 / 2 ≤ δ`. -/
theorem isPostMatchOptimalPolicy_pydDynamic_iff {δ q ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    IsPostMatchOptimalPolicy (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le) δ
        (stationaryPolicy pydDynamicAct) ↔
      1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε) := by
  have hden_pos : 0 < 1 - δ * q * ε := by nlinarith [mul_nonneg hq₀ hε₀]
  rw [isPostMatchOptimalPolicy_stationary_iff hδ₀.le hδ₁
    (pydDynamic_bellman hq₀ hq₁.le hε₀ hε₁.le hden_pos.ne')]
  have hgap := pydVetValue_sub_pydNewValue δ q ε
  have hgap_nonneg : 0 ≤ pydVetValue δ q ε - pydNewValue δ q ε := by
    rw [hgap]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hden_pos.le
  refine ⟨fun h => ?_, fun hthresh s p ⟨act, w⟩ => ?_⟩
  · have hdev := h .goodVeteran .goodVeteran ⟨.defect, true⟩
    simp only [StationaryMDP.bellmanVal, pydDynamicMDP, pydDynamicAct, pydAction,
      sum_reputationStanding, Bool.false_eq_true, ↓reduceIte, decide_false, reduceCtorEq,
      zero_mul, one_mul, add_zero, pydDynamicVal] at hdev
    have h1 : 1 - δ ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) :=
      le_of_mul_le_mul_left (by linarith : (1 - ε) * (1 - δ) ≤ _) (by linarith)
    rw [hgap, mul_div_assoc', le_div_iff₀ hden_pos] at h1
    nlinarith
  · have hic : 1 - δ ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) := by
      rw [hgap, mul_div_assoc', le_div_iff₀ hden_pos]
      nlinarith
    have hVnew_nonneg : 0 ≤ pydNewValue δ q ε := by
      have hbell : (1 - δ) * pydNewValue δ q ε =
          (1 - δ) * ((2 * q - 1) * (1 - ε)) +
            δ * (1 - ε) * (pydVetValue δ q ε - pydNewValue δ q ε) := by
        simp only [pydVetValue, pydNewValue]
        field_simp [hden_pos.ne']
        ring
      have hge : (1 - δ) * (2 * q * (1 - ε)) ≤ (1 - δ) * pydNewValue δ q ε := by
        rw [hbell]
        nlinarith [mul_le_mul_of_nonneg_left hic (by linarith : 0 ≤ 1 - ε)]
      exact nonneg_of_mul_nonneg_right
        ((by positivity : 0 ≤ (1 - δ) * (2 * q * (1 - ε))).trans hge) (by linarith)
    have h1 : (1 - ε) * (1 - δ) ≤ (1 - ε) * (δ * (pydVetValue δ q ε - pydNewValue δ q ε)) :=
      mul_le_mul_of_nonneg_left hic (by linarith)
    have hbad_le_new : δ * pydNewValue δ q ε ≤ pydNewValue δ q ε := by nlinarith
    have hbad_le_vet : δ * pydNewValue δ q ε ≤ pydVetValue δ q ε := hbad_le_new.trans (by linarith)
    have h4 : δ * ((1 - ε) * (δ * pydNewValue δ q ε)) ≤ δ * ((1 - ε) * pydVetValue δ q ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad_le_vet (by linarith)) hδ₀.le
    have h7 : 0 ≤ δ * ((1 - ε) * (pydVetValue δ q ε - pydNewValue δ q ε)) :=
      mul_nonneg hδ₀.le (mul_nonneg (by linarith) hgap_nonneg)
    cases s <;> cases p <;> cases act <;> cases w <;>
      simp only [StationaryMDP.bellmanVal, pydDynamicMDP, pydDynamicAct, pydAction,
        sum_reputationStanding, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false,
        reduceCtorEq, zero_mul, one_mul, add_zero, zero_add, pydDynamicVal] <;>
      nlinarith

/-- **Single-agent stationary-MDP optimality characterization of dynamic Pay-Your-Dues**
([FriedmanResnickSami2007, §27.3-27.3.1, pp. 682-683; Exercise 27.4, p. 697]): for `0 < δ < 1`,
newcomer fraction `0 ≤ q < 1`, and execution noise `0 ≤ ε < 1`, `stationaryPolicy pydDynamicAct`
is optimal against positive-probability on-path partner types if and only if
`1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)` (strengthened to all partner standings including
zero-probability `.newcomer` at `q = 0` and off-path `.badVeteran` by
`isPostMatchOptimalPolicy_pydDynamic_iff`). -/
theorem isOptimalPolicy_pydDynamic_iff {δ q ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).IsOptimalPolicy δ (stationaryPolicy pydDynamicAct) ↔
      1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε) := by
  have hden_pos : 0 < 1 - δ * q * ε := by nlinarith [mul_nonneg hq₀ hε₀]
  refine ⟨fun h => ?_, fun hthresh =>
    ((isPostMatchOptimalPolicy_pydDynamic_iff hδ₀ hδ₁ hq₀ hq₁ hε₀ hε₁).2 hthresh).isOptimalPolicy
      hδ₀.le hδ₁⟩
  have hosd := ((pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).isOptimalPolicy_stationary_iff hδ₀.le hδ₁
    (pydDynamic_bellman hq₀ hq₁.le hε₀ hε₁.le hden_pos.ne')).1 h
  have hdev := hosd .goodVeteran .goodVeteran ⟨.defect, true⟩ (by simp [pydDynamicMDP]; linarith)
  simp only [pydDynamicMDP, pydDynamicAct, pydAction, sum_reputationStanding, Bool.false_eq_true,
    ↓reduceIte, decide_false, reduceCtorEq, zero_mul, one_mul, add_zero, pydDynamicVal] at hdev
  have h1 : 1 - δ ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) :=
    le_of_mul_le_mul_left (by linarith : (1 - ε) * (1 - δ) ≤ _) (by linarith)
  rw [pydVetValue_sub_pydNewValue, mul_div_assoc', le_div_iff₀ hden_pos] at h1
  nlinarith

/-! ### Stationary newcomer share and Friedman-Resnick optimality (§27.3.1, p. 683) -/

/-- Expected newcomer-transition probability of a stationary `(q, 1 - q)` population of
`(newcomer, goodVeteran)` players under `pydDynamicMDP` and `pydDynamicAct`:
newcomers always intend `C` against on-path partners and slip to `.newcomer` with probability `ε`,
whereas good veterans intend `D` against newcomers (staying `.goodVeteran` with probability `1`)
and intend `C` only against good veterans (slipping with probability `(1 - q) * ε`), giving total
surviving-player newcomer rate `q * ε + (1 - q) ^ 2 * ε`. -/
theorem pydDynamicMDP_nextNewcomerProb {q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let M := pydDynamicMDP hq₀ hq₁ hε₀ hε₁
    q * (∑ p : ReputationStanding, M.partnerDist p *
        M.nextDist .newcomer p (pydDynamicAct .newcomer p) .newcomer) +
      (1 - q) * (∑ p : ReputationStanding, M.partnerDist p *
        M.nextDist .goodVeteran p (pydDynamicAct .goodVeteran p) .newcomer) =
      q * ε + (1 - q) ^ 2 * ε := by
  simp only [pydDynamicMDP, pydDynamicAct, pydAction, sum_reputationStanding, Bool.false_eq_true,
    ↓reduceIte, decide_false, reduceCtorEq]
  ring

/-- Unique stationary newcomer share `q ∈ [0, 1)` solving the transition-consistent balance
equation `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` for exogenous arrival rate `α ∈ [0, 1)`
and execution-noise probability `ε ∈ [0, 1)` under `pydDynamicMDP`
([FriedmanResnickSami2007, §27.3.1, p. 683]). -/
noncomputable def stationaryNewcomerShare (α ε : ℝ) : ℝ :=
  let c := (1 - α) * ε
  if c = 0 then α
  else ((1 + c) - Real.sqrt ((1 - c) ^ 2 + 4 * c * (1 - α) * (1 - ε))) / (2 * c)

/-- Existence, bounds, and exact balance for `stationaryNewcomerShare α ε`: for `0 ≤ α < 1` and
`0 ≤ ε < 1`, `q = stationaryNewcomerShare α ε` lies in `[0, 1)`, satisfies the exact
`pydDynamicMDP` stationary newcomer balance `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)`, and
satisfies `q ≤ α + (1 - α) * ε`. -/
theorem stationaryNewcomerShare_bounds_and_eq {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let q := stationaryNewcomerShare α ε
    0 ≤ q ∧ q < 1 ∧
      q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) ∧
      q ≤ α + (1 - α) * ε := by
  dsimp only [stationaryNewcomerShare]
  set c : ℝ := (1 - α) * ε with hc_def
  have hc₀ : 0 ≤ c := mul_nonneg (by linarith) hε₀
  have hc₁ : c < 1 := by nlinarith
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    have hε0 : ε = 0 := (mul_eq_zero.mp hc).resolve_left (by linarith)
    subst hε0
    refine ⟨hα₀, hα₁, ?_, by linarith⟩
    ring
  · rw [ite_eq_right hc]
    have hc_pos : 0 < c := lt_of_le_of_ne hc₀ (Ne.symm hc)
    set Δ : ℝ := (1 - c) ^ 2 + 4 * c * (1 - α) * (1 - ε)
    have hΔ_eq : Δ = (1 + c) ^ 2 - 4 * c * (α + c) := by
      dsimp only [Δ, c]; ring
    have hΔ_pos : 0 < Δ := by
      have h1 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
      have h2 : 0 < 4 * c * (1 - α) * (1 - ε) := by positivity
      linarith
    have hsqrt_gt : 1 - c < Real.sqrt Δ := by
      rw [Real.lt_sqrt (by linarith)]
      have h2 : 0 < 4 * c * (1 - α) * (1 - ε) := by positivity
      linarith
    have hsqrt_lt : Real.sqrt Δ < 1 + c := by
      rw [Real.sqrt_lt' (by linarith), hΔ_eq]
      have hpos : 0 < 4 * c * (α + c) := by positivity
      linarith
    set q : ℝ := ((1 + c) - Real.sqrt Δ) / (2 * c)
    have hq₀ : 0 ≤ q := div_nonneg (by linarith) (by positivity)
    have hq₁ : q < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hq_sq : c * q ^ 2 - (1 + c) * q + (α + c) = 0 := by
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      have h2c : (2 * c : ℝ) ≠ 0 := by positivity
      dsimp only [q]
      field_simp [h2c]
      have hexp :
          (1 + c - Real.sqrt Δ) * (1 + c - Real.sqrt Δ - (1 + c) * 2) + c * 2 ^ 2 * (α + c) =
            Real.sqrt Δ ^ 2 - ((1 + c) ^ 2 - 4 * c * (α + c)) := by ring
      rw [hexp, hsq, hΔ_eq]
      ring
    have hbal : q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) := by
      have hr : α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) - q =
          c * q ^ 2 - (1 + c) * q + (α + c) := by
        rw [hc_def]; ring
      linarith
    have hle : q ≤ α + (1 - α) * ε := by
      have hprod : 0 ≤ (1 - α) * (q * (1 - q) * ε) :=
        mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hq₀ (by linarith)) hε₀)
      have hdiff : α + (1 - α) * ε - (α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)) =
          (1 - α) * (q * (1 - q) * ε) := by ring
      linarith
    exact ⟨hq₀, hq₁, hbal, hle⟩

/-- Uniqueness on `(-∞, 1]` of the stationary newcomer share solving `pydDynamicMDP`'s balance
equation: any `q ≤ 1` with `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` equals
`stationaryNewcomerShare α ε`. -/
theorem eq_stationaryNewcomerShare_of_balance {α ε q : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hq₁ : q ≤ 1)
    (hbal : q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)) :
    q = stationaryNewcomerShare α ε := by
  obtain ⟨hq'₀, hq'₁, hbal', -⟩ := stationaryNewcomerShare_bounds_and_eq hα₀ hα₁ hε₀ hε₁
  set q' := stationaryNewcomerShare α ε
  set c : ℝ := (1 - α) * ε
  have hc₁ : c < 1 := by nlinarith
  have hfac : (q - q') * (c * (q + q') - (1 + c)) = 0 := by
    have h1 : c * q ^ 2 - (1 + c) * q + (α + c) = 0 := by
      have : α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) - q =
          c * q ^ 2 - (1 + c) * q + (α + c) := by dsimp only [c]; ring
      linarith
    have h2 : c * q' ^ 2 - (1 + c) * q' + (α + c) = 0 := by
      have : α + (1 - α) * (q' * ε + (1 - q') ^ 2 * ε) - q' =
          c * q' ^ 2 - (1 + c) * q' + (α + c) := by dsimp only [c]; ring
      linarith
    have hid : (q - q') * (c * (q + q') - (1 + c)) =
        (c * q ^ 2 - (1 + c) * q + (α + c)) - (c * q' ^ 2 - (1 + c) * q' + (α + c)) := by ring
    rw [hid, h1, h2, sub_self]
  have hneg : c * (q + q') - (1 + c) < 0 := by
    have hc₀ : 0 ≤ c := mul_nonneg (by linarith) hε₀
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hneg.ne)

/-- Stationary expected per-pair social welfare under Pay-Your-Dues at newcomer fraction `q` and
execution-noise probability `ε` [FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]. -/
@[expose] def pydSocialWelfare (q ε : ℝ) : ℝ :=
  (2 - 2 * q * (1 - q)) * (1 - ε)

/-- A general mixed **1-round stationary anonymous-newcomer norm** at newcomer fraction `q ∈ (0, 1)`
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]):
* `wVV ∈ [0, 2]` and `wNN ∈ [0, 2]` are expected per-pair welfares in symmetric `(veteran, veteran)`
  and `(newcomer, newcomer)` encounters;
* `(pCC, pCD, pDC, pDD)` is a probability distribution over `(a_new, a_vet)` stage outcomes in
  `(newcomer, veteran)` encounters (`pCD` is the Pay-Your-Dues outcome where the newcomer cooperates
  and the veteran defects). -/
structure AnonymousNewcomerNorm where
  /-- Expected pair welfare in `(veteran, veteran)` interactions (`≤ 2`). -/
  wVV : ℝ
  /-- Nonnegativity of `(veteran, veteran)` welfare. -/
  wVV_nonneg : 0 ≤ wVV
  /-- Maximum feasible pair welfare `2` in `(veteran, veteran)` interactions. -/
  wVV_le_two : wVV ≤ 2
  /-- Expected pair welfare in `(newcomer, newcomer)` interactions (`≤ 2`). -/
  wNN : ℝ
  /-- Nonnegativity of `(newcomer, newcomer)` welfare. -/
  wNN_nonneg : 0 ≤ wNN
  /-- Maximum feasible pair welfare `2` in `(newcomer, newcomer)` interactions. -/
  wNN_le_two : wNN ≤ 2
  /-- Probability of `(C, C)` in a `(newcomer, veteran)` encounter. -/
  pCC : ℝ
  /-- Probability of `(C, D)` (newcomer cooperates, veteran defects: PYD) in `(newcomer, veteran)`
  encounters. -/
  pCD : ℝ
  /-- Probability of `(D, C)` (newcomer defects, veteran cooperates) in `(newcomer, veteran)`. -/
  pDC : ℝ
  /-- Probability of `(D, D)` in a `(newcomer, veteran)` encounter. -/
  pDD : ℝ
  /-- Nonnegativity of `pCC`. -/
  pCC_nonneg : 0 ≤ pCC
  /-- Nonnegativity of `pCD`. -/
  pCD_nonneg : 0 ≤ pCD
  /-- Nonnegativity of `pDC`. -/
  pDC_nonneg : 0 ≤ pDC
  /-- Nonnegativity of `pDD`. -/
  pDD_nonneg : 0 ≤ pDD
  /-- `(newcomer, veteran)` outcome probabilities sum to `1`. -/
  sum_nv_eq_one : pCC + pCD + pDC + pDD = 1

namespace AnonymousNewcomerNorm

/-- Expected stage payoff of a veteran in a `(newcomer, veteran)` encounter. -/
@[expose] def vetPayoffNV (N : AnonymousNewcomerNorm) : ℝ :=
  N.pCC + 2 * N.pCD - N.pDC

/-- Expected stage payoff of a newcomer in a `(newcomer, veteran)` encounter. -/
@[expose] def newPayoffNV (N : AnonymousNewcomerNorm) : ℝ :=
  N.pCC - N.pCD + 2 * N.pDC

/-- Expected pair welfare in a `(newcomer, veteran)` encounter. -/
@[expose] def welfareNV (N : AnonymousNewcomerNorm) : ℝ :=
  2 * N.pCC + N.pCD + N.pDC

/-- Expected per-round stage payoff of a veteran at newcomer share `q`. -/
@[expose] noncomputable def vetStagePayoff (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  (1 - q) * (N.wVV / 2) + q * N.vetPayoffNV

/-- Expected per-round stage payoff of a newcomer at newcomer share `q`. -/
@[expose] noncomputable def newStagePayoff (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  q * (N.wNN / 2) + (1 - q) * N.newPayoffNV

/-- Stationary expected per-pair social welfare at newcomer share `q`. -/
@[expose] def socialWelfare (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  (1 - q) ^ 2 * N.wVV + q ^ 2 * N.wNN + 2 * q * (1 - q) * N.welfareNV

/-- Whitewashing deterrence condition for a 1-round probation stationary norm at discount factor
`δ`: `0 < δ` and `1 ≤ δ * (u_vet - u_new)` (equivalently, `0 < δ` and `1 / δ ≤ u_vet - u_new`,
i.e. `V_vet - V_new = (1 - δ) * (u_vet - u_new) ≥ (1 - δ) / δ`). Requiring `0 < δ` in
division-free form rejects myopic (`δ = 0`, where `1 / 0 = 0`) and negative (`δ < 0`) discount
factors. -/
@[expose] def IsWhitewashIC (N : AnonymousNewcomerNorm) (q δ : ℝ) : Prop :=
  0 < δ ∧ 1 ≤ δ * (N.vetStagePayoff q - N.newStagePayoff q)

/-- Pure Pay-Your-Dues represented as a stationary anonymous-newcomer norm (`wVV = 2`, `wNN = 2`,
`pCD = 1`). -/
@[expose] def purePYD : AnonymousNewcomerNorm where
  wVV := 2
  wVV_nonneg := by norm_num
  wVV_le_two := le_rfl
  wNN := 2
  wNN_nonneg := by norm_num
  wNN_le_two := le_rfl
  pCC := 0
  pCD := 1
  pDC := 0
  pDD := 0
  pCC_nonneg := le_rfl
  pCD_nonneg := zero_le_one
  pDC_nonneg := le_rfl
  pDD_nonneg := le_rfl
  sum_nv_eq_one := by norm_num

/-- Randomized Pay-Your-Dues norm mixing `(C, D)` with probability `r ∈ [0, 1]` and `(C, C)` with
probability `1 - r` on `(newcomer, veteran)` encounters, while sustaining full cooperation `2` on
`(veteran, veteran)` and `(newcomer, newcomer)` encounters. -/
@[expose] def partialPYD {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : AnonymousNewcomerNorm where
  wVV := 2
  wVV_nonneg := by norm_num
  wVV_le_two := le_rfl
  wNN := 2
  wNN_nonneg := by norm_num
  wNN_le_two := le_rfl
  pCC := 1 - r
  pCD := r
  pDC := 0
  pDD := 0
  pCC_nonneg := by linarith
  pCD_nonneg := hr₀
  pDC_nonneg := le_rfl
  pDD_nonneg := le_rfl
  sum_nv_eq_one := by ring

theorem purePYD_socialWelfare (q : ℝ) :
    purePYD.socialWelfare q = pydSocialWelfare q 0 := by
  simp only [socialWelfare, purePYD, welfareNV, pydSocialWelfare]
  ring

theorem purePYD_isWhitewashIC_iff {q δ : ℝ} :
    purePYD.IsWhitewashIC q δ ↔ 0 < δ ∧ 1 ≤ δ * (2 - q) := by
  have hgap : purePYD.vetStagePayoff q - purePYD.newStagePayoff q = 2 - q := by
    simp only [vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, purePYD]
    ring
  rw [IsWhitewashIC, hgap]

/-- **Bridge between dynamic `pydDynamicMDP` optimality and 1-round stationary `IsWhitewashIC`**
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]):
at zero execution noise (`ε = 0`), `pydDynamicMDP` optimality is equivalent to the continuation
value-gap lower bound `(1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0` and to
`AnonymousNewcomerNorm.purePYD.IsWhitewashIC q δ`. -/
theorem _root_.Cslib.GameTheory.Reputation.isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC
    {δ q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (pydDynamicMDP hq₀ hq₁.le le_rfl zero_le_one).IsOptimalPolicy δ
      (stationaryPolicy pydDynamicAct) ↔
      ((1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0 ∧ purePYD.IsWhitewashIC q δ) := by
  rw [isOptimalPolicy_pydDynamic_iff hδ₀ hδ₁ hq₀ hq₁ le_rfl zero_lt_one,
    pydVetValue_sub_pydNewValue, purePYD_isWhitewashIC_iff, div_le_iff₀ hδ₀]
  have h1 : (1 - δ) * (2 - q) * (1 - 0) / (1 - δ * q * 0) = (1 - δ) * (2 - q) := by ring
  rw [h1]
  constructor
  · intro h
    have h2 : 1 ≤ δ * (2 - q) := by linarith
    refine ⟨?_, hδ₀, h2⟩
    nlinarith
  · rintro ⟨_, _, h2⟩
    linarith

/-- **Exact Friedman–Resnick welfare-loss identity** ([FriedmanResnickSami2007, §27.3–27.3.1,
pp. 682–683]; [FriedmanResnick2001]): for every stationary anonymous-newcomer norm `N`,
`(2 - q) * (2 - W) - 2 * q * (1 - q) * (u_vet - u_new) =
  2 * (1 - q) ^ 2 * (2 - wVV) + q ^ 2 * (2 - wNN) + 6 * q * (1 - q) * (pDC + pDD)`. -/
theorem welfare_loss_identity (N : AnonymousNewcomerNorm) (q : ℝ) :
    (2 - q) * (2 - N.socialWelfare q) -
        2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q) =
      2 * (1 - q) ^ 2 * (2 - N.wVV) + q ^ 2 * (2 - N.wNN) +
        6 * q * (1 - q) * (N.pDC + N.pDD) := by
  have hp : N.pCC = 1 - N.pCD - N.pDC - N.pDD := by linarith [N.sum_nv_eq_one]
  simp only [socialWelfare, vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, welfareNV, hp]
  ring

private theorem welfare_loss_terms_nonneg (N : AnonymousNewcomerNorm) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 ≤ 2 * (1 - q) ^ 2 * (2 - N.wVV) ∧
      0 ≤ q ^ 2 * (2 - N.wNN) ∧
      0 ≤ 6 * q * (1 - q) * (N.pDC + N.pDD) := by
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  exact ⟨by nlinarith [sq_nonneg (1 - q), N.wVV_le_two],
    by nlinarith [sq_nonneg q, N.wNN_le_two],
    by nlinarith [N.pDC_nonneg, N.pDD_nonneg]⟩

/-- **Mixed-norm social-welfare upper bound** ([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683];
[FriedmanResnick2001]): every whitewashing-deterrent 1-round stationary anonymous-newcomer norm at
newcomer share `0 < q < 1` satisfies
`N.socialWelfare q ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ)`. -/
theorem socialWelfare_le_of_isWhitewashIC (N : AnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hIC : N.IsWhitewashIC q δ) :
    N.socialWelfare q ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ) := by
  obtain ⟨hδ₀, hIC'⟩ := hIC
  have h2q : 0 < 2 - q := by linarith
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  obtain ⟨h1, h2, h3⟩ := N.welfare_loss_terms_nonneg hq₀ hq₁
  have hid := N.welfare_loss_identity q
  have hdiv : 2 * q * (1 - q) / ((2 - q) * δ) ≤ 2 - N.socialWelfare q := by
    rw [div_le_iff₀ (mul_pos h2q hδ₀)]
    have hloss : 2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q) ≤
        (2 - q) * (2 - N.socialWelfare q) := by linarith
    have hmul : 2 * q * (1 - q) ≤
        2 * q * (1 - q) * (δ * (N.vetStagePayoff q - N.newStagePayoff q)) := by nlinarith
    have hlossδ := mul_le_mul_of_nonneg_right hloss hδ₀.le
    have hrearr :
        2 * q * (1 - q) * (δ * (N.vetStagePayoff q - N.newStagePayoff q)) =
          2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q) * δ := by ring
    linarith
  linarith

/-- **Equality characterization of the mixed-norm welfare frontier**: a whitewashing-deterrent norm
achieves the upper bound `2 - 2 * q * (1 - q) / ((2 - q) * δ)` iff `(vet, vet)` and `(new, new)`
achieve full welfare `2`, `(new, vet)` places zero mass on `(D, C)` and `(D, D)` (i.e., randomized
Pay-Your-Dues), and the whitewashing constraint binds tightly. -/
theorem socialWelfare_eq_bound_iff (N : AnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hIC : N.IsWhitewashIC q δ) :
    N.socialWelfare q = 2 - 2 * q * (1 - q) / ((2 - q) * δ) ↔
      N.wVV = 2 ∧ N.wNN = 2 ∧ N.pDC = 0 ∧ N.pDD = 0 ∧
        N.vetStagePayoff q - N.newStagePayoff q = 1 / δ := by
  obtain ⟨hδ₀, hIC'⟩ := hIC
  have hIC_div : 1 / δ ≤ N.vetStagePayoff q - N.newStagePayoff q :=
    (div_le_iff₀ hδ₀).mpr (by linarith)
  have h2q : 0 < 2 - q := by linarith
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  have hid := N.welfare_loss_identity q
  constructor
  · intro heq
    have hloss_eq : (2 - q) * (2 - N.socialWelfare q) = 2 * q * (1 - q) * (1 / δ) := by
      rw [heq]; field_simp [h2q.ne', hδ₀.ne']; ring
    obtain ⟨h1, h2, h3⟩ := N.welfare_loss_terms_nonneg hq₀ hq₁
    have h4 : 0 ≤ 2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hIC_div)
    have hsum0 :
        2 * (1 - q) ^ 2 * (2 - N.wVV) + q ^ 2 * (2 - N.wNN) +
          6 * q * (1 - q) * (N.pDC + N.pDD) +
          2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) = 0 := by
      linarith
    have hz1 : 2 * (1 - q) ^ 2 * (2 - N.wVV) = 0 := by linarith
    have hz2 : q ^ 2 * (2 - N.wNN) = 0 := by linarith
    have hz3 : 6 * q * (1 - q) * (N.pDC + N.pDD) = 0 := by linarith
    have hz4 : 2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) = 0 := by
      linarith
    have hwVV : N.wVV = 2 := by
      have hpos : 0 < 2 * (1 - q) ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hz1).resolve_left hpos.ne']
    have hwNN : N.wNN = 2 := by
      have hpos : 0 < q ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hz2).resolve_left hpos.ne']
    have hDCDD : N.pDC + N.pDD = 0 :=
      (mul_eq_zero.mp hz3).resolve_left (by nlinarith)
    have hpDC : N.pDC = 0 := by linarith [N.pDC_nonneg, N.pDD_nonneg]
    have hpDD : N.pDD = 0 := by linarith [N.pDC_nonneg, N.pDD_nonneg]
    have hgap : N.vetStagePayoff q - N.newStagePayoff q = 1 / δ := by
      linarith [(mul_eq_zero.mp hz4).resolve_left (by nlinarith)]
    exact ⟨hwVV, hwNN, hpDC, hpDD, hgap⟩
  · rintro ⟨hwVV, hwNN, hpDC, hpDD, hgap⟩
    rw [hwVV, hwNN, hpDC, hpDD, hgap] at hid
    have hloss : (2 - q) * (2 - N.socialWelfare q) = 2 * q * (1 - q) * (1 / δ) := by linarith
    have hdiv : 2 - N.socialWelfare q = 2 * q * (1 - q) / ((2 - q) * δ) := by
      rw [eq_div_iff (mul_pos h2q hδ₀).ne']
      have hmul := congrArg (· * δ) hloss
      have hrew : 2 * q * (1 - q) * (1 / δ) * δ = 2 * q * (1 - q) := by field_simp [hδ₀.ne']
      rw [hrew] at hmul
      linarith
    linarith

/-- Attainability of the mixed-norm welfare frontier: whenever `1 ≤ δ * (2 - q)`, setting
`r = 1 / (δ * (2 - q)) ∈ (0, 1]` in `partialPYD` achieves exact whitewashing IC and exact maximum
social welfare `2 - 2 * q * (1 - q) / ((2 - q) * δ)`. -/
theorem partialPYD_attains_welfare_bound {q δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hfeas : 1 ≤ δ * (2 - q)) :
    let r : ℝ := 1 / (δ * (2 - q))
    have hr₀ : 0 ≤ r := div_nonneg zero_le_one (by linarith)
    have hr₁ : r ≤ 1 := (div_le_one (by linarith)).mpr hfeas
    (partialPYD hr₀ hr₁).IsWhitewashIC q δ ∧
      (partialPYD hr₀ hr₁).socialWelfare q = 2 - 2 * q * (1 - q) / ((2 - q) * δ) := by
  intro r hr₀ hr₁
  have h2q : 0 < 2 - q := by linarith
  have hδ₀ : 0 < δ := by nlinarith
  have hgap : (partialPYD hr₀ hr₁).vetStagePayoff q - (partialPYD hr₀ hr₁).newStagePayoff q =
      1 / δ := by
    simp only [partialPYD, vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, r]
    field_simp [hδ₀.ne', h2q.ne']
    ring
  have hIC : (partialPYD hr₀ hr₁).IsWhitewashIC q δ :=
    ⟨hδ₀, by rw [hgap, mul_one_div_cancel hδ₀.ne']⟩
  refine ⟨hIC, ((partialPYD hr₀ hr₁).socialWelfare_eq_bound_iff hq₀ hq₁ hIC).mpr ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, hgap⟩

end AnonymousNewcomerNorm

/-- A **pure deterministic 1-round stationary anonymous-newcomer norm**, prescribing a single pure
stage action pair `(a_new, a_vet)` for `(newcomer, veteran)` encounters and symmetric pure welfares
for `(veteran, veteran)` and `(newcomer, newcomer)` encounters
[FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]. -/
structure PureAnonymousNewcomerNorm where
  /-- Pure stage action played in symmetric `(veteran, veteran)` interactions. -/
  actVV : PDAction
  /-- Pure stage action played in symmetric `(newcomer, newcomer)` interactions. -/
  actNN : PDAction
  /-- Pure stage action played by the newcomer against a veteran. -/
  actNew : PDAction
  /-- Pure stage action played by the veteran against a newcomer. -/
  actVet : PDAction
  deriving DecidableEq, Repr

namespace PureAnonymousNewcomerNorm

/-- Pure Pay-Your-Dues norm: `(C, C)` among veterans, `(C, C)` among newcomers, and `(C, D)`
(newcomer cooperates, veteran defects) between newcomer and veteran
[FriedmanResnickSami2007, §27.3, p. 682]. -/
@[expose] def pyd : PureAnonymousNewcomerNorm :=
  ⟨.cooperate, .cooperate, .cooperate, .defect⟩

/-- Embed a pure norm into `AnonymousNewcomerNorm`. -/
@[expose] def toNorm (P : PureAnonymousNewcomerNorm) : AnonymousNewcomerNorm where
  wVV := pdWelfare P.actVV P.actVV
  wVV_nonneg := by cases P.actVV <;> norm_num [pdWelfare, pdPayoff]
  wVV_le_two := pdWelfare_le_two _ _
  wNN := pdWelfare P.actNN P.actNN
  wNN_nonneg := by cases P.actNN <;> norm_num [pdWelfare, pdPayoff]
  wNN_le_two := pdWelfare_le_two _ _
  pCC := if P.actNew = .cooperate ∧ P.actVet = .cooperate then 1 else 0
  pCD := if P.actNew = .cooperate ∧ P.actVet = .defect then 1 else 0
  pDC := if P.actNew = .defect ∧ P.actVet = .cooperate then 1 else 0
  pDD := if P.actNew = .defect ∧ P.actVet = .defect then 1 else 0
  pCC_nonneg := by split_ifs <;> norm_num
  pCD_nonneg := by split_ifs <;> norm_num
  pDC_nonneg := by split_ifs <;> norm_num
  pDD_nonneg := by split_ifs <;> norm_num
  sum_nv_eq_one := by cases P.actNew <;> cases P.actVet <;> norm_num

/-- **Unique social-welfare maximality of pure Pay-Your-Dues** ([FriedmanResnickSami2007,
§27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]): for any newcomer fraction `0 < q < 1` and
discount factor `δ < 1`, every whitewashing-deterrent pure 1-round stationary norm satisfies
`P.toNorm.socialWelfare q ≤ pydSocialWelfare q 0`, with equality **if and only if** `P = pyd`. -/
theorem socialWelfare_le_pyd_and_eq_iff (P : PureAnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hδ₁ : δ < 1)
    (hIC : P.toNorm.IsWhitewashIC q δ) :
    P.toNorm.socialWelfare q ≤ pydSocialWelfare q 0 ∧
      (P.toNorm.socialWelfare q = pydSocialWelfare q 0 ↔ P = pyd) := by
  obtain ⟨hδ₀, hIC'⟩ := hIC
  have hmust_nv : P.actNew = .cooperate ∧ P.actVet = .defect := by
    rcases P with ⟨aVV, aNN, aNew, aVet⟩
    simp only [toNorm, AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
      AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV] at hIC'
    cases aNew <;> cases aVet
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
          reduceCtorEq] at hIC' <;> nlinarith
    · exact ⟨rfl, rfl⟩
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, false_and,
          reduceCtorEq] at hIC' <;> nlinarith
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
          reduceCtorEq] at hIC' <;> nlinarith
  rcases P with ⟨aVV, aNN, aNew, aVet⟩
  rcases hmust_nv with ⟨rfl, rfl⟩
  have hle : (PureAnonymousNewcomerNorm.mk aVV aNN .cooperate .defect).toNorm.socialWelfare q ≤
      pydSocialWelfare q 0 := by
    cases aVV <;> cases aNN <;>
      simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
        pydSocialWelfare, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
        reduceCtorEq] <;> nlinarith [sq_pos_of_pos hq₀, sq_pos_of_pos (sub_pos.mpr hq₁)]
  refine ⟨hle, ⟨fun heq => ?_, fun h => by
    rw [h]
    simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      pydSocialWelfare, pyd, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
      reduceCtorEq]
    ring⟩⟩
  cases aVV <;> cases aNN <;>
    simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      pydSocialWelfare, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
      reduceCtorEq] at heq
  · rfl
  all_goals nlinarith [sq_pos_of_pos hq₀, sq_pos_of_pos (sub_pos.mpr hq₁)]

end PureAnonymousNewcomerNorm

end Cslib.GameTheory.Reputation
