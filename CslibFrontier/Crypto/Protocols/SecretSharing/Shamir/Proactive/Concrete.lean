/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Mobile-Adversary Games and Attacks for Proactive Shamir Secret Sharing

This module wraps the exact-`PMF` proactive share-refreshing experiments from
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive` in resource-indexed
`Game.IndistinguishableWithin` security bounds over arbitrary `Within` predicates, together with
matching exact `= 1` distinguishing attacks when either:

1. **Same-epoch `(t + 1)`-corruption break:** an adversary corrupts at least `t + 1` parties in a
   single epoch `e₀` (`advantage_proactiveMobile_sameEpoch` and
   `advantage_proactiveMobileParty_sameEpoch`).
2. **Unrefreshed cross-epoch break:** without zero-share refreshing (`unrefreshedCrossEpochGame`),
   even two unauthorized coalitions `I₀, I₁` (`|I₀|, |I₁| ≤ t`) whose union `I₀ ∪ I₁` has size at
   least `t + 1` distinguish secrets with advantage `= 1` (`advantage_unrefreshedCrossEpoch`),
   whereas a single refresh makes the same two coalitions `0`-advantage indistinguishable
   (`refreshPair_indistinguishableWithin`).

## Scope

This module inherits the model boundaries of
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive` (a standalone leaf development
toward `#5684` with no `register_result` entry):

* **Oblivious fixed corruption schedule `I`:** per-epoch coalitions `I n : Fin (E n + 1) → Finset
  (Party n)` are fixed in advance of share sampling; adaptive corruptions chosen from prior epoch
  views are not modeled.
* **Non-adaptive deterministic `advZero`:** in `proactiveMobilePartyGame`, non-honest parties
  contribute deterministic zero-polynomial randomnesses `advZero`, while one honest party `h n e`
  samples fresh uniform randomness per refresh step.
* **No inter-party refresh messages or update-phase corruptions:** views expose only the epoch
  share vectors; inter-party refresh sub-share messages and update-phase corruptions straddling
  adjacent epochs are omitted.
* **No VSS, complaint, or recovery subprotocols:** all parties distribute valid degree-`≤ t`
  zero-sharings; verifiable secret sharing and accusation/recovery handling are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.MobileAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobileGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobilePartyGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveEpochReconstructDistinguisher`:
  multi-epoch mobile-adversary games and single-epoch `(t + 1)`-party distinguisher.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.TwoEpochAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPairGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.unrefreshedCrossEpochGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.unrefreshedCrossEpochDistinguisher`:
  two-epoch refreshed vs. unrefreshed games and cross-epoch union distinguisher.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobilePartyGame_eq_proactiveMobileGame`:
  exact distributional equality of multiparty and centralized proactive mobile games.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobile_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobileParty_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPair_indistinguishableWithin`:
  `0`-advantage concrete privacy for per-epoch coalitions of size at most `t`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobile_sameEpoch`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobileParty_sameEpoch`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_unrefreshedCrossEpoch`:
  exact `= 1` distinguishing attacks for same-epoch `t + 1` or unrefreshed cross-epoch `I₀ ∪ I₁`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.Shamir

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section MobileGames

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Cross-epoch mobile distinguisher observing `(I n e).restrict (epochShares ... e)` for every
epoch `e : Fin (E n + 1)`. -/
abbrev MobileAdversary (F Party : ℕ → Type*) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n)) :=
  ∀ n, (∀ e : Fin (E n + 1), I n e → F n) → ProbComp Bool

/-- Concrete mobile-adversary indistinguishability game wrapping `mobileAdversaryView`. -/
@[expose] noncomputable def proactiveMobileGame (params : ∀ n, Params (F n) (Party n))
    (E : ℕ → ℕ) (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) : Game :=
  (ProbComp.eval (mobileAdversaryView (params n) (E n) (I n) (a n))).bind fun v =>
    ProbComp.eval (D n v)

/-- Concrete multiparty mobile-adversary game with one honest refreshing party `h n e` per step
and arbitrary deterministic zero-polynomials `advZero n` from other parties. -/
@[expose] noncomputable def proactiveMobilePartyGame [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) : Game :=
  (ProbComp.eval
    (mobilePartyAdversaryView (params n) (E n) (I n) (h n) (advZero n) (a n))).bind fun v =>
      ProbComp.eval (D n v)

/-- `proactiveMobilePartyGame` is distributionally identical to `proactiveMobileGame` for every
distinguisher `D` and security parameter `n`. -/
theorem proactiveMobilePartyGame_eq_proactiveMobileGame [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) :
    proactiveMobilePartyGame params E I h advZero a D n =
      proactiveMobileGame params E I a D n := by
  simp only [proactiveMobilePartyGame, proactiveMobileGame,
    eval_mobilePartyAdversaryView_eq_mobileAdversaryView]

/-- **Concrete mobile-adversary privacy:** when every epoch's corrupted coalition has size at most
`(params n).threshold`, `proactiveMobileGame` has `0` distinguishing advantage across arbitrary
`Within`, even if `⋃ e, I n e = Finset.univ`. -/
theorem proactiveMobile_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (hI : ∀ n e, (I n e).card ≤ (params n).threshold) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop) :
    Game.IndistinguishableWithin (proactiveMobileGame params E I a₀)
      (proactiveMobileGame params E I a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist : proactiveMobileGame params E I a₀ D n = proactiveMobileGame params E I a₁ D n := by
    simp only [proactiveMobileGame,
      eval_mobileAdversaryView_eq (params n) (E n) (I n) (hI n) (a₀ n) (a₁ n)]
  rw [hdist, Game.advantage_self]

/-- **Concrete multiparty mobile-adversary privacy:** with a single honest party per refresh step
and arbitrary deterministic zero-polynomials `advZero`, `proactiveMobilePartyGame` achieves `0`
distinguishing advantage across arbitrary `Within` whenever `∀ n e, (I n e).card ≤ threshold`. -/
theorem proactiveMobileParty_indistinguishableWithin {Resource : Type*}
    [∀ n, DecidableEq (Party n)] (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (hI : ∀ n e, (I n e).card ≤ (params n).threshold)
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobileAdversary F Party E I → Prop) :
    Game.IndistinguishableWithin (proactiveMobilePartyGame params E I h advZero a₀)
      (proactiveMobilePartyGame params E I h advZero a₁) Within (fun _ _ => 0) := by
  intro n r D hD
  rw [proactiveMobilePartyGame_eq_proactiveMobileGame,
    proactiveMobilePartyGame_eq_proactiveMobileGame]
  exact proactiveMobile_indistinguishableWithin params E I hI a₀ a₁ Within n r D hD

/-- Deterministic single-epoch `(t + 1)`-corruption distinguisher reconstructing from epoch `e₀`. -/
@[expose] noncomputable def proactiveEpochReconstructDistinguisher [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ : ∀ n, F n) : MobileAdversary F Party E I :=
  fun n v =>
    pure (decide (reconstruct (params n) (I n (e₀ n)) (v (e₀ n)) = a₀ n))

/-- **Same-epoch `(t + 1)`-corruption break (`mobileAdversaryView`, `= 1` advantage):** if any
epoch `e₀ n` contains at least `(params n).threshold + 1` corrupt parties and `a₀ n ≠ a₁ n`,
`proactiveEpochReconstructDistinguisher` achieves exact advantage `1`. -/
theorem advantage_proactiveMobile_sameEpoch [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n)
    {n : ℕ} (hI : (params n).threshold + 1 ≤ (I n (e₀ n)).card) (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (proactiveMobileGame params E I a₀
        (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n)
      (proactiveMobileGame params E I a₁
        (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n) = 1 := by
  have hsupp (a : ∀ n, F n) : ∀ b ∈ (proactiveMobileGame params E I a
      (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n).support,
      b = decide (a n = a₀ n) := fun b hb => by
    supp_cases hb [proactiveMobileGame, mobileAdversaryView,
      proactiveEpochReconstructDistinguisher] with ⟨_, ⟨r₀, δ, rfl⟩, rfl⟩
    simp only [epochShares, reconstruct_share_eq_secret (params n) _ (a n) hI]
  exact Game.advantage_eq_one_of_support (by simp [hne.symm]) (hsupp a₀) (hsupp a₁)

/-- **Same-epoch `(t + 1)`-corruption break (`mobilePartyAdversaryView`, `= 1` advantage):**
same-epoch `t + 1` corruption equally gives exact advantage `1` in the multiparty game. -/
theorem advantage_proactiveMobileParty_sameEpoch
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n)
    {n : ℕ} (hI : (params n).threshold + 1 ≤ (I n (e₀ n)).card) (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (proactiveMobilePartyGame params E I h advZero a₀
        (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n)
      (proactiveMobilePartyGame params E I h advZero a₁
        (proactiveEpochReconstructDistinguisher params E I e₀ a₀) n) = 1 := by
  rw [proactiveMobilePartyGame_eq_proactiveMobileGame,
    proactiveMobilePartyGame_eq_proactiveMobileGame]
  exact advantage_proactiveMobile_sameEpoch params E I e₀ a₀ a₁ hI hne

end MobileGames

section RefreshVsUnrefreshed

variable {F Party : ℕ → Type*}
variable [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]

/-- Distinguisher observing pre-refresh shares on `I₀ n` and post-refresh shares on `I₁ n`. -/
abbrev TwoEpochAdversary (F Party : ℕ → Type*) (I₀ I₁ : ∀ n, Finset (Party n)) :=
  ∀ n, (I₀ n → F n) × (I₁ n → F n) → ProbComp Bool

/-- Two-epoch game **with** zero-share refresh (`r_ref`) between `I₀` and `I₁`. -/
@[expose] noncomputable def refreshPairGame (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n)) (a : ∀ n, F n)
    (D : TwoEpochAdversary F Party I₀ I₁) (n : ℕ) : Game :=
  ((PMF.uniformOfFintype (Randomness (params n))).bind fun r₀ =>
    (PMF.uniformOfFintype (Randomness (params n))).map fun r_ref =>
      ((I₀ n).restrict (share (params n) r₀ (a n)),
       (I₁ n).restrict (refreshShare (params n) (share (params n) r₀ (a n)) r_ref))).bind fun v =>
    ProbComp.eval (D n v)

/-- Two-epoch game **without** zero-share refresh (`δ = 0`, repeating `share (params n) r₀`). -/
@[expose] noncomputable def unrefreshedCrossEpochGame (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n)) (a : ∀ n, F n)
    (D : TwoEpochAdversary F Party I₀ I₁) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Randomness (params n))).bind fun r₀ =>
    ProbComp.eval (D n ((I₀ n).restrict (share (params n) r₀ (a n)),
      (I₁ n).restrict (share (params n) r₀ (a n))))

/-- **Refreshed two-epoch privacy:** when `|I₀ n| ≤ t` and `|I₁ n| ≤ t` (even when `I₀ ∪ I₁` is
authorized), a single uniform zero-share refresh makes `refreshPairGame` `0`-advantage
indistinguishable across arbitrary `Within`. -/
theorem refreshPair_indistinguishableWithin {Resource : Type*}
    (params : ∀ n, Params (F n) (Party n))
    (I₀ I₁ : ∀ n, Finset (Party n))
    (hI₀ : ∀ n, (I₀ n).card ≤ (params n).threshold)
    (hI₁ : ∀ n, (I₁ n).card ≤ (params n).threshold)
    (a₀ a₁ : ∀ n, F n) (Within : ℕ → Resource → TwoEpochAdversary F Party I₀ I₁ → Prop) :
    Game.IndistinguishableWithin (refreshPairGame params I₀ I₁ a₀)
      (refreshPairGame params I₀ I₁ a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  classical
  have hdist : refreshPairGame params I₀ I₁ a₀ D n = refreshPairGame params I₀ I₁ a₁ D n := by
    simp only [refreshPairGame,
      refreshPair_coalitionView_eq_uniform (params n) (a₀ n) (I₀ n) (I₁ n) (hI₀ n) (hI₁ n),
      refreshPair_coalitionView_eq_uniform (params n) (a₁ n) (I₀ n) (I₁ n) (hI₀ n) (hI₁ n)]
  rw [hdist, Game.advantage_self]

/-- Mobile cross-epoch distinguisher combining unrefreshed views from `I₀ n` and `I₁ n` onto
`I₀ n ∪ I₁ n` and reconstructing the secret. -/
@[expose] noncomputable def unrefreshedCrossEpochDistinguisher
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (I₀ I₁ : ∀ n, Finset (Party n))
    (a₀ : ∀ n, F n) : TwoEpochAdversary F Party I₀ I₁ :=
  fun n v =>
    let combined : (I₀ n ∪ I₁ n : Finset (Party n)) → F n := fun i =>
      if hi₀ : i.val ∈ I₀ n then v.fst ⟨i.val, hi₀⟩
      else v.snd ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi₀⟩
    pure (decide (reconstruct (params n) (I₀ n ∪ I₁ n) combined = a₀ n))

/-- **Unrefreshed cross-epoch break (`= 1` advantage):** without refreshing, two individually
unauthorized coalitions `I₀ n, I₁ n` whose union `I₀ n ∪ I₁ n` has size at least `t + 1`
distinguish distinct secrets `a₀ n ≠ a₁ n` with exact advantage `1`. -/
theorem advantage_unrefreshedCrossEpoch
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (I₀ I₁ : ∀ n, Finset (Party n))
    (a₀ a₁ : ∀ n, F n) {n : ℕ} (hU : (params n).threshold + 1 ≤ (I₀ n ∪ I₁ n).card)
    (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (unrefreshedCrossEpochGame params I₀ I₁ a₀
        (unrefreshedCrossEpochDistinguisher params I₀ I₁ a₀) n)
      (unrefreshedCrossEpochGame params I₀ I₁ a₁
        (unrefreshedCrossEpochDistinguisher params I₀ I₁ a₀) n) = 1 := by
  have hsupp (a : ∀ n, F n) : ∀ b ∈ (unrefreshedCrossEpochGame params I₀ I₁ a
      (unrefreshedCrossEpochDistinguisher params I₀ I₁ a₀) n).support,
      b = decide (a n = a₀ n) := fun b hb => by
    supp_cases hb [unrefreshedCrossEpochGame, unrefreshedCrossEpochDistinguisher] with ⟨r₀, rfl⟩
    simp [Finset.restrict, reconstruct_share_eq_secret (params n) r₀ (a n) hU]
  exact Game.advantage_eq_one_of_support (by simp [hne.symm]) (hsupp a₀) (hsupp a₁)

end RefreshVsUnrefreshed

end Cslib.Crypto.Protocols.SecretSharing.Shamir
