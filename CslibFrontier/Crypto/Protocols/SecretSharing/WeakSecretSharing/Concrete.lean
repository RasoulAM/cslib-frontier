/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.WeakSecretSharing
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Threshold-Violation Attacks for Weak Secret Sharing (`n > 3t`)

This module lifts the conditional honest-dealer validity, conditional committed-secret weak
binding, and `t`-threshold Shamir-share privacy of
`CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean` into resource-indexed
concrete security theorems (`Game.IndistinguishableWithin` and `Game.SuccWithin`) together with
exact threshold-violation attacks (`t + 1 ≤ corrupt.card` or `honestCore.card ≤ t`):

## Scope

* **Conditional deterministic `n > 3t` reconstruction layer:** Following
  `CslibFrontier/Crypto/Protocols/SecretSharing/WeakSecretSharing.lean`, `wssValidity_succWithin`
  and `wssWeakBinding_succWithin` model only deterministic `n > 3t` reconstruction under a
  supplied dispute set `disputed`, common broadcast `w`, accusation matrix `accuse`, and assumed
  sharing/reconstruction hypotheses (`hw`, `hquiet`, `hcatch`). Full Rabin–Ben-Or (STOC 1989)
  honest-majority WSS (`n ≥ 2t + 1` with interactive IC vectors) remains open (#5684).
* **No interactive verification transcript in privacy:** `sharingPrivacyGame` and
  `wss_privacy_indistinguishableWithin` cover `corrupt`'s Shamir shares paired with a
  deterministic `corruptDispute : (corrupt → F) → Finset Party` map, omitting interactive
  verification subprotocols.
* **Arbitrary `{Within}` predicates and computability:** theorems parameterized by
  `{Resource : Type*}` and `Within` carry no machine-cost certificates, and reconstruction /
  interpolation operators (`wssReconstruct`, `committedSecret`, `interpCoeffs`) are
  `noncomputable`.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.WSS.SharingPrivacyAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.sharingPrivacyGame`: concrete secret-sharing privacy
  adversary observing `corrupt`'s shares and deterministic `corruptDispute`, parameterized by a
  Boolean challenge bit `b`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.shareRecoveryAttack`: explicit Lagrange
  reconstruction distinguisher breaking privacy whenever `t + 1 ≤ corrupt.card`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.WSSValidityAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.wssValidityFailureGame`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.falseAccusationValidityAttack`: randomized honest-share
  validity-failure experiment (`r ← uniformOfFintype`) and universal `t + 1`-corruption
  false-accusation attack.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.WSSBindingAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.wssBindingBreakGame`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.coreEquivocationBindingAttack`: randomized
  broadcast/accusation weak-binding experiment and explicit `Shamir.interpCoeffs` equivocation
  attack when `honestCore.card ≤ t` (covering both `n = 3t` and `corrupt.card = t + 1`).

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.WSS.wss_privacy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.advantage_sharingPrivacyGame_shareRecoveryAttack`:
  unconditional `0`-error `Game.IndistinguishableWithin` privacy against `≤ t` corruptions vs
  exact advantage-`1` recovery attack for `t + 1 ≤ corrupt.card`.
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wssValidity_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.succProbability_wssValidityFailureGame_falseAccusation`:
  `0`-error conditional validity (`3t < n`, `corrupt.card ≤ t`) vs probability-`1` validity break
  whenever `t + 1 ≤ corrupt.card` (for every `t ≥ 0`).
* `Cslib.Crypto.Protocols.SecretSharing.WSS.wssWeakBinding_succWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.coreEquivocationBindingAttack_props`,
  `Cslib.Crypto.Protocols.SecretSharing.WSS.succProbability_wssBindingBreakGame_coreEquivocation`:
  `0`-error conditional weak binding (`3t < n`, `corrupt.card ≤ t`) vs probability-`1` equivocation
  break when `honestCore.card ≤ t` and `2t + 1 ≤ n`.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.WSS

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

/-! ### Concrete `t`-threshold privacy and `t + 1` recovery attack -/

section ConcretePrivacy

/-- Concrete privacy adversary against Shamir-share dealing and deterministic dispute set
selection. -/
structure SharingPrivacyAdversary (F Party : ℕ → Type*) where
  /-- Corrupt coalition `corrupt`. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Deterministic dispute set function of corrupt shares. -/
  corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ)
  /-- Challenge secret when `b = true`. -/
  s₀ : ∀ κ, F κ
  /-- Challenge secret when `b = false`. -/
  s₁ : ∀ κ, F κ
  /-- Randomized Boolean distinguisher on `(corruptShares, disputeSet)`. -/
  distinguish : ∀ κ, ((corrupt κ → F κ) × Finset (Party κ)) → Game

/-- Concrete privacy game for secret `s₀` (`b = true`) vs `s₁` (`b = false`) under uniform
Shamir randomness. -/
noncomputable def sharingPrivacyGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (b : Bool) (adv : SharingPrivacyAdversary F Party) (κ : ℕ) : Game :=
  ((Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
      ((fun c : adv.corrupt κ =>
          share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val),
        adv.corruptDispute κ fun c : adv.corrupt κ =>
          share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val)).bind
    (adv.distinguish κ)

/-- Equation lemma unfolding `sharingPrivacyGame`. -/
@[simp] theorem sharingPrivacyGame_eq {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (b : Bool) (adv : SharingPrivacyAdversary F Party) (κ : ℕ) :
    sharingPrivacyGame params b adv κ =
      ((Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
          ((fun c : adv.corrupt κ =>
              share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val),
            adv.corruptDispute κ fun c : adv.corrupt κ =>
              share (params κ) r (if b then adv.s₀ κ else adv.s₁ κ) c.val)).bind
        (adv.distinguish κ) := by
  rfl

/-- Unconditional `0`-error concrete privacy over any `Within` predicate bounding corrupt coalition
size by `(params κ).threshold`. -/
theorem wss_privacy_indistinguishableWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → SharingPrivacyAdversary F Party → Prop)
    (hc : ∀ κ r adv, Within κ r adv → (adv.corrupt κ).card ≤ (params κ).threshold) :
    Game.IndistinguishableWithin
      (sharingPrivacyGame params true) (sharingPrivacyGame params false) Within (fun _ _ => 0) := by
  intro κ r adv hW
  have hview := wss_sharingView_eq (params κ) (adv.corrupt κ) (hc κ r adv hW)
    (adv.corruptDispute κ) (adv.s₀ κ) (adv.s₁ κ)
  simp only [sharingPrivacyGame, ↓reduceIte, Bool.false_eq_true, hview, Game.advantage_self,
    le_rfl]

/-- Explicit threshold-violation recovery distinguisher using `Shamir.reconstruct` whenever
`(params κ).threshold + 1 ≤ (corrupt κ).card`. -/
@[expose] noncomputable def shareRecoveryAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ))
    (corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ) : SharingPrivacyAdversary F Party where
  corrupt := corrupt
  corruptDispute := corruptDispute
  s₀ := s₀
  s₁ := s₁
  distinguish κ v :=
    let _ := Classical.propDecidable
    PMF.pure (decide (reconstruct (params κ) (corrupt κ) v.1 = s₀ κ))

/-- Exact advantage-`1` privacy attack whenever `(params κ).threshold + 1 ≤ (corrupt κ).card` and
`s₁ κ ≠ s₀ κ`. -/
theorem advantage_sharingPrivacyGame_shareRecoveryAttack
    {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ))
    (corruptDispute : ∀ κ, (corrupt κ → F κ) → Finset (Party κ))
    (s₀ s₁ : ∀ κ, F κ) {κ : ℕ}
    (hauth : (params κ).threshold + 1 ≤ (corrupt κ).card) (hne : s₁ κ ≠ s₀ κ) :
    Game.advantage
      (sharingPrivacyGame params true
        (shareRecoveryAttack params corrupt corruptDispute s₀ s₁) κ)
      (sharingPrivacyGame params false
        (shareRecoveryAttack params corrupt corruptDispute s₀ s₁) κ) = 1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) (fun b hb => ?_)
  · supp_cases hb [sharingPrivacyGame, shareRecoveryAttack] with ⟨_, ⟨r, rfl⟩, rfl⟩
    simp [reconstruct_share_eq_secret _ _ _ hauth]
  · supp_cases hb [sharingPrivacyGame, shareRecoveryAttack] with ⟨_, ⟨r, rfl⟩, rfl⟩
    simp [reconstruct_share_eq_secret _ _ _ hauth, hne]

end ConcretePrivacy

/-! ### Concrete validity (`3t < n`, `≤ t` corruptions) and `t + 1` false-accusation attack -/

section ConcreteValidity

/-- Concrete honest-dealer validity adversary choosing corrupt parties, public dispute set, secret,
and randomness-dependent common broadcast and accusation matrix. -/
structure WSSValidityAdversary (F Party : ℕ → Type*)
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ)) where
  /-- Corrupt coalition. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Supplied dispute set. -/
  disputed : ∀ κ, Finset (Party κ)
  /-- Dealt secret. -/
  s : ∀ κ, F κ
  /-- Common broadcast as a function of the dealing randomness `r`. -/
  w : ∀ κ, Randomness (params κ) → Party κ → F κ
  /-- Accusation matrix as a function of the dealing randomness `r`. -/
  accuse : ∀ κ, Randomness (params κ) → Party κ → Party κ → Bool

/-- Randomized validity-failure experiment sampling uniform Shamir randomness `r` and checking
whether `acceptsSharing` fails or `wssReconstruct` does not recover `some (adv.s κ)`. -/
noncomputable def wssValidityFailureGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSValidityAdversary F Party params) (κ : ℕ) : Game :=
  let _ := Classical.propDecidable
  (Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
    !decide (acceptsSharing (params κ) (adv.disputed κ) ∧
      wssReconstruct (params κ) (adv.accuse κ r) (adv.w κ r) = some (adv.s κ))

/-- Equation lemma unfolding `wssValidityFailureGame`. -/
@[simp] theorem wssValidityFailureGame_eq {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSValidityAdversary F Party params) (κ : ℕ) :
    wssValidityFailureGame params adv κ =
      let _ := Classical.propDecidable
      (Probability.PMF.uniformOfFintype (Randomness (params κ))).map fun r =>
        !decide (acceptsSharing (params κ) (adv.disputed κ) ∧
          wssReconstruct (params κ) (adv.accuse κ r) (adv.w κ r) = some (adv.s κ)) := by
  rfl

/-- Conditional `0`-error validity bound (`3t < n`) over arbitrary `Within` predicates enforcing
`corrupt.card ≤ t`, `disputed ⊆ corrupt`, and the honest-core broadcast/accusation interface. -/
theorem wssValidity_succWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → WSSValidityAdversary F Party params → Prop)
    (hn : ∀ κ, 3 * (params κ).threshold < Fintype.card (Party κ))
    (hAdmit : ∀ κ r adv, Within κ r adv →
      (adv.corrupt κ).card ≤ (params κ).threshold ∧ adv.disputed κ ⊆ adv.corrupt κ ∧
      ∀ rnd : Randomness (params κ),
        (∀ i ∉ adv.corrupt κ, adv.w κ rnd i = share (params κ) rnd (adv.s κ) i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∉ adv.corrupt κ, adv.accuse κ rnd j i = false) ∧
        (∀ j ∉ adv.corrupt κ, ∀ c ∈ adv.corrupt κ,
          adv.w κ rnd c ≠ share (params κ) rnd (adv.s κ) c → adv.accuse κ rnd j c = true)) :
    Game.SuccWithin (wssValidityFailureGame params) Within (fun _ _ => 0) := by
  intro κ res adv hW
  obtain ⟨hc, hdisp, hspec⟩ := hAdmit κ res adv hW
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [wssValidityFailureGame] with ⟨rnd, rfl⟩
  obtain ⟨hw, hquiet, hcatch⟩ := hspec rnd
  simp [wss_valid (params κ) (hn κ) hc hdisp rnd (adv.s κ) hw hquiet hcatch]

/-- Explicit threshold-violation false-accusation attack where corrupt parties broadcast honest
shares and every corrupt party accuses every party (`accuse κ _ j _ := decide (j ∈ corrupt κ)`),
keeping honest parties silent while shrinking `acceptedParties` to `∅` for any `t ≥ 0` and
`t + 1 ≤ corrupt.card`. -/
@[expose] noncomputable def falseAccusationValidityAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ)) (s : ∀ κ, F κ) :
    WSSValidityAdversary F Party params where
  corrupt := corrupt
  disputed _ := ∅
  s := s
  w κ rnd := share (params κ) rnd (s κ)
  accuse κ _ j _ := decide (j ∈ corrupt κ)

private theorem wssReconstruct_falseAccuse_eq_none {F Party : Type*}
    [Field F] [Fintype Party] [DecidableEq Party]
    (params : Params F Party) {corrupt : Finset Party}
    (hc : params.threshold + 1 ≤ corrupt.card) (w : Party → F) :
    wssReconstruct params (fun j _ => decide (j ∈ corrupt)) w = none := by
  have hacc : acceptedParties params (fun j _ => decide (j ∈ corrupt)) = ∅ := by
    ext i
    simp only [acceptedParties, accuserCount, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_le, decide_eq_true_eq, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    omega
  cases hrec : wssReconstruct params (fun j _ => decide (j ∈ corrupt)) w with
  | none => rfl
  | some s =>
    rw [wssReconstruct, hacc, reconstructFiltered_eq_some_iff, Finset.card_empty] at hrec
    omega

/-- Exact probability-`1` validity failure under `falseAccusationValidityAttack` whenever
`(params κ).threshold + 1 ≤ (corrupt κ).card` (for any `t ≥ 0`). -/
theorem succProbability_wssValidityFailureGame_falseAccusation {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt : ∀ κ, Finset (Party κ)) (s : ∀ κ, F κ) {κ : ℕ}
    (hc : (params κ).threshold + 1 ≤ (corrupt κ).card) :
    Game.succProbability
      (wssValidityFailureGame params (falseAccusationValidityAttack params corrupt s) κ) = 1 := by
  refine Game.succProbability_eq_one_of_support fun b hb => ?_
  supp_cases hb [wssValidityFailureGame, falseAccusationValidityAttack] with ⟨rnd, rfl⟩
  simp [wssReconstruct_falseAccuse_eq_none (params κ) hc (share (params κ) rnd (s κ))]

end ConcreteValidity

/-! ### Concrete weak binding (`3t < n`, `≤ t` corruptions) and equivocation attacks -/

section ConcreteWeakBinding

/-- Concrete weak-binding adversary choosing a corrupt-dealer share vector `v`, dispute set,
corrupt coalition, and randomized reconstruction inputs `(w, accuse)`. -/
structure WSSBindingAdversary (F Party : ℕ → Type*) where
  /-- Corrupt coalition. -/
  corrupt : ∀ κ, Finset (Party κ)
  /-- Supplied dispute set. -/
  disputed : ∀ κ, Finset (Party κ)
  /-- Dealt share vector `v`. -/
  v : ∀ κ, Party κ → F κ
  /-- Randomized broadcast and accusation profile `(w, accuse)`. -/
  strategy : ∀ κ, PMF ((Party κ → F κ) × (Party κ → Party κ → Bool))

/-- Experiment checking whether `wssReconstruct` outputs `some s'` with
`s' ≠ committedSecret params corrupt v disputed`. -/
noncomputable def wssBindingBreakGame {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSBindingAdversary F Party) (κ : ℕ) : Game :=
  (adv.strategy κ).map fun wa =>
    @decide (wssReconstruct (params κ) wa.2 wa.1 ≠
        some (committedSecret (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ)) ∧
      wssReconstruct (params κ) wa.2 wa.1 ≠ none) (Classical.propDecidable _)

/-- Equation lemma unfolding `wssBindingBreakGame`. -/
@[simp] theorem wssBindingBreakGame_eq {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (adv : WSSBindingAdversary F Party) (κ : ℕ) :
    wssBindingBreakGame params adv κ =
      (adv.strategy κ).map fun wa =>
        @decide (wssReconstruct (params κ) wa.2 wa.1 ≠
            some (committedSecret (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ)) ∧
          wssReconstruct (params κ) wa.2 wa.1 ≠ none) (Classical.propDecidable _) := by
  rfl

/-- Conditional `0`-error weak binding (`3t < n`) over arbitrary `Within` enforcing
`corrupt.card ≤ t`, `acceptsSharing`, and honest-core broadcast/silence on support. -/
theorem wssWeakBinding_succWithin {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    {Resource : Type*} (params : ∀ κ, Params (F κ) (Party κ))
    (Within : ℕ → Resource → WSSBindingAdversary F Party → Prop)
    (hn : ∀ κ, 3 * (params κ).threshold < Fintype.card (Party κ))
    (hAdmit : ∀ κ r adv, Within κ r adv →
      (adv.corrupt κ).card ≤ (params κ).threshold ∧
      acceptsSharing (params κ) (adv.disputed κ) ∧
      ∀ wa ∈ (adv.strategy κ).support,
        (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
        (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
          wa.2 j i = false)) :
    Game.SuccWithin (wssBindingBreakGame params) Within (fun _ _ => 0) := by
  intro κ res adv hW
  obtain ⟨hc, hd, hsupp⟩ := hAdmit κ res adv hW
  refine (Game.succProbability_eq_zero_of_support fun b hb => ?_).le
  supp_cases hb [wssBindingBreakGame] with ⟨wa, hwa, rfl⟩
  obtain ⟨hw, hquiet⟩ := hsupp wa hwa
  rcases wss_weak_binding (params κ) (hn κ) hc hd hw hquiet with
    hrec | hrec <;> simp [hrec]

/-- Explicit weak-binding equivocation adversary via `Shamir.interpCoeffs` when
`honestCore.card ≤ params.threshold` and `2 * params.threshold + 1 ≤ n` (triggered both at `n = 3t`
with `corrupt.card = disputed.card = t` and at `corrupt.card = t + 1` with `n = 3t + 1,
disputed.card = t`). Satisfies `HasConsistentCore`, `hw`, and `hquiet` everywhere yet reconstructs
to `s* ≠ committedSecret`. -/
@[expose] noncomputable def coreEquivocationBindingAttack {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold) :
    WSSBindingAdversary F Party where
  corrupt := corrupt
  disputed := disputed
  v κ :=
    share (params κ)
      (interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 0 0) 0
  strategy κ :=
    let r₀ := interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 0 0
    let r₁ := interpCoeffs (params κ) (honestCore (corrupt κ) (disputed κ)) (hcoreLe κ) 1 0
    let c := committedSecret (params κ) (corrupt κ) (share (params κ) r₀ 0) (disputed κ)
    let w := @ite _ (c = 0) (Classical.propDecidable _) (share (params κ) r₁ 1)
      (share (params κ) r₀ 0)
    PMF.pure (w, fun _ _ => false)

/-- Properties and probability-`1` break of `coreEquivocationBindingAttack`: `HasConsistentCore`,
honest-core agreement `hw`, and universal silence `hquiet` all hold, yet `wssReconstruct` outputs
`some s* ≠ some (committedSecret ...)`. -/
theorem coreEquivocationBindingAttack_props {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold)
    {κ : ℕ} (hn2 : 2 * (params κ).threshold + 1 ≤ Fintype.card (Party κ)) :
    let adv := coreEquivocationBindingAttack params corrupt disputed hcoreLe
    HasConsistentCore (params κ) (adv.corrupt κ) (adv.v κ) (adv.disputed κ) ∧
    (∀ wa ∈ (adv.strategy κ).support,
      (∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ), wa.1 i = adv.v κ i) ∧
      (∀ j ∉ adv.corrupt κ, ∀ i ∈ honestCore (adv.corrupt κ) (adv.disputed κ),
        wa.2 j i = false)) ∧
    wssBindingBreakGame params adv κ = PMF.pure true := by
  dsimp only [coreEquivocationBindingAttack]
  set core := honestCore (corrupt κ) (disputed κ)
  set r₀ := interpCoeffs (params κ) core (hcoreLe κ) 0 0
  set r₁ := interpCoeffs (params κ) core (hcoreLe κ) 1 0
  set c := committedSecret (params κ) (corrupt κ) (share (params κ) r₀ 0) (disputed κ)
  have hacc : acceptedParties (params κ) (fun _ _ => false) = Finset.univ := by
    ext i
    simp [acceptedParties, accuserCount]
  have hrec (s : F κ) (r : Randomness (params κ)) :
      wssReconstruct (params κ) (fun _ _ => false) (share (params κ) r s) = some s := by
    rw [wssReconstruct, reconstructFiltered_eq_some_iff, hacc, Finset.card_univ]
    exact ⟨hn2, _, matchesPolyOn_share (params κ) Finset.univ r s,
      by simp [Polynomial.sharingPolynomial_eval]⟩
  refine ⟨⟨_, matchesPolyOn_share (params κ) core r₀ 0⟩, ?_, ?_⟩
  · intro wa hwa
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hwa
    subst hwa
    refine ⟨fun i hi => ?_, fun _ _ _ _ => rfl⟩
    split_ifs
    · exact (share_interpCoeffs (params κ) core (hcoreLe κ) 1 0 ⟨i, hi⟩).trans
        (share_interpCoeffs (params κ) core (hcoreLe κ) 0 0 ⟨i, hi⟩).symm
    · rfl
  · simp only [wssBindingBreakGame, PMF.map, Function.comp_def, PMF.pure_bind]
    congr 1
    rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    split_ifs with hc0
    · rw [hrec 1 r₁]
      exact ⟨by simp [hc0], by simp⟩
    · rw [hrec 0 r₀]
      exact ⟨fun h => hc0 (Option.some_injective _ h).symm, by simp⟩

/-- Exact probability-`1` weak-binding break under `coreEquivocationBindingAttack` whenever
`(honestCore (corrupt κ) (disputed κ)).card ≤ t` and `2 * t + 1 ≤ n`. -/
theorem succProbability_wssBindingBreakGame_coreEquivocation {F Party : ℕ → Type*}
    [∀ κ, Field (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]
    (params : ∀ κ, Params (F κ) (Party κ))
    (corrupt disputed : ∀ κ, Finset (Party κ))
    (hcoreLe : ∀ κ, (honestCore (corrupt κ) (disputed κ)).card ≤ (params κ).threshold)
    {κ : ℕ} (hn2 : 2 * (params κ).threshold + 1 ≤ Fintype.card (Party κ)) :
    Game.succProbability (wssBindingBreakGame params
      (coreEquivocationBindingAttack params corrupt disputed hcoreLe) κ) = 1 :=
  Game.succProbability_eq_one_iff.mpr
    (coreEquivocationBindingAttack_props params corrupt disputed hcoreLe hn2).2.2

end ConcreteWeakBinding

end Cslib.Crypto.Protocols.SecretSharing.WSS
