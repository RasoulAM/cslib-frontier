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
2. **Multiparty update-phase breaks:** in `proactiveMobilePartyGame` (which exposes epoch shares,
   corrupt update-phase coins on `R n e`, and received `partyRefresh` sub-shares on `R n e`),
   violating either honesty of the refreshing party (`h n (k n) ∈ R n (k n)` with
   `|(I n (k n).castSucc ∪ I n (k n).succ)| ≥ t + 1`,
   `advantage_proactiveMobileParty_honestCorrupt`) or the epoch-straddling overlap budget
   (`(propagatedEpochSet (I n) (R n) (e₀ n)).card ≥ t + 1`,
   `advantage_proactiveMobileParty_straddleUpdate`) yields exact distinguishing advantage `= 1`,
   matching `proactiveMobileParty_indistinguishableWithin`.
3. **Unrefreshed cross-epoch break:** without zero-share refreshing (`unrefreshedCrossEpochGame`),
   even two unauthorized coalitions `I₀, I₁` (`|I₀|, |I₁| ≤ t`) whose union `I₀ ∪ I₁` has size at
   least `t + 1` distinguish secrets with advantage `= 1` (`advantage_unrefreshedCrossEpoch`),
   whereas a single refresh makes the same two coalitions `0`-advantage indistinguishable
   (`refreshPair_indistinguishableWithin`).

## Scope

This module inherits the model boundaries of
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Proactive` (a standalone leaf development
toward `#5684` with no `register_result` entry):

* **Oblivious fixed corruption schedules `I` and `R`:** per-epoch coalitions `I n` and
  update-phase coalitions `R n` are fixed in advance of share sampling; adaptive corruptions chosen
  from prior views are not modeled.
* **Non-adaptive deterministic `advZero`:** in `proactiveMobilePartyGame`, non-honest parties
  contribute deterministic zero-polynomial randomnesses `advZero`, while one honest party
  `h n e ∉ R n e` samples fresh uniform randomness per refresh step.
* **Centralized vs. multiparty views:** `proactiveMobileGame` models centralized dealer-assisted
  epoch-share refreshing with no inter-party update messages, whereas `proactiveMobilePartyGame`
  exposes `MobilePartyTranscript` (epoch shares, corrupt update-phase coins, and all received
  `partyRefresh` sub-shares) under the overlap budget
  `(effectiveEpochCorruptions (I n) (R n) e).card ≤ (params n).threshold`.
* **No VSS, complaint, or recovery subprotocols:** all parties distribute valid degree-`≤ t`
  zero-sharings; verifiable secret sharing and accusation/recovery handling are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.MobileAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.MobilePartyAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobileGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobilePartyGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.propagatedEpochSet`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveEpochReconstructDistinguisher`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactivePartyHonestCorruptDistinguisher`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactivePartyStraddleDistinguisher`:
  multi-epoch mobile-adversary games and exact distinguishing attacks.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.TwoEpochAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPairGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.unrefreshedCrossEpochGame`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.unrefreshedCrossEpochDistinguisher`:
  two-epoch refreshed vs. unrefreshed games and cross-epoch union distinguisher.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobilePartyGame_epochOnly_eq`:
  epoch-share-only multiparty distinguishers see the same distribution as `proactiveMobileGame`.
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobile_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.proactiveMobileParty_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.refreshPair_indistinguishableWithin`:
  `0`-advantage concrete privacy (centralized, multiparty with update-phase corruptions, and
  two-epoch refresh).
* `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobile_sameEpoch`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobileParty_sameEpoch`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobileParty_honestCorrupt`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_proactiveMobileParty_straddleUpdate`,
  `Cslib.Crypto.Protocols.SecretSharing.Shamir.advantage_unrefreshedCrossEpoch`:
  exact `= 1` distinguishing attacks for same-epoch `t + 1`, corrupted refreshing party `h ∈ R`,
  update-phase sub-share straddling, and unrefreshed cross-epoch `I₀ ∪ I₁`.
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

/-- Multiparty cross-epoch mobile distinguisher observing the full `MobilePartyTranscript` (epoch
shares on `I n`, corrupt update-phase coins on `R n`, and received `partyRefresh` sub-shares on
`R n`). -/
abbrev MobilePartyAdversary (F Party : ℕ → Type*) [∀ n, Field (F n)] [∀ n, Fintype (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n)) :=
  ∀ n, MobilePartyTranscript (params n) (E n) (I n) (R n) → ProbComp Bool

/-- Concrete centralized mobile-adversary indistinguishability game wrapping `mobileAdversaryView`.
-/
@[expose] noncomputable def proactiveMobileGame (params : ∀ n, Params (F n) (Party n))
    (E : ℕ → ℕ) (I : ∀ n, Fin (E n + 1) → Finset (Party n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) : Game :=
  (ProbComp.eval (mobileAdversaryView (params n) (E n) (I n) (a n))).bind fun v =>
    ProbComp.eval (D n v)

/-- Concrete multiparty mobile-adversary game with epoch corruptions `I`, update-phase corruptions
`R`, one uniform refreshing party `h n e` per step, and arbitrary deterministic zero-polynomials
`advZero n` from other parties. -/
@[expose] noncomputable def proactiveMobilePartyGame [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a : ∀ n, F n)
    (D : MobilePartyAdversary F Party params E I R) (n : ℕ) : Game :=
  (ProbComp.eval
    (mobilePartyAdversaryView (params n) (E n) (I n) (R n) (h n) (advZero n) (a n))).bind fun v =>
      ProbComp.eval (D n v)

/-- A multiparty distinguisher that inspects only `v.epochShare` induces the exact same game as
centralized `proactiveMobileGame`. -/
theorem proactiveMobilePartyGame_epochOnly_eq [∀ n, DecidableEq (Party n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a : ∀ n, F n)
    (D : MobileAdversary F Party E I) (n : ℕ) :
    proactiveMobilePartyGame params E I R h advZero a (fun k v => D k v.epochShare) n =
      proactiveMobileGame params E I a D n := by
  rw [proactiveMobilePartyGame, proactiveMobileGame,
    ← eval_mobilePartyAdversaryView_map_epochShare (params n) (E n) (I n) (R n) (h n) (advZero n),
    PMF.bind_map]
  rfl

/-- **Concrete centralized mobile-adversary privacy:** when every epoch's corrupted coalition has
size at most `(params n).threshold`, `proactiveMobileGame` has `0` distinguishing advantage across
arbitrary `Within`, even if `⋃ e, I n e = Finset.univ`. -/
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

/-- **Concrete multiparty mobile-adversary privacy with update-phase corruptions:** when every
epoch's effective corruption set `effectiveEpochCorruptions (I n) (R n) e` has size at most
`(params n).threshold` and `h n k ∉ R n k` for every refresh step `k`, `proactiveMobilePartyGame`
achieves `0` distinguishing advantage across arbitrary `Within`. -/
theorem proactiveMobileParty_indistinguishableWithin {Resource : Type*}
    [∀ n, DecidableEq (Party n)] (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (hBud : ∀ n e, (effectiveEpochCorruptions (I n) (R n) e).card ≤ (params n).threshold)
    (h : ∀ n, Fin (E n) → Party n) (hh : ∀ n k, h n k ∉ R n k)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n)) (a₀ a₁ : ∀ n, F n)
    (Within : ℕ → Resource → MobilePartyAdversary F Party params E I R → Prop) :
    Game.IndistinguishableWithin (proactiveMobilePartyGame params E I R h advZero a₀)
      (proactiveMobilePartyGame params E I R h advZero a₁) Within (fun _ _ => 0) := by
  intro n _ D _
  have hdist :
      proactiveMobilePartyGame params E I R h advZero a₀ D n =
        proactiveMobilePartyGame params E I R h advZero a₁ D n := by
    simp only [proactiveMobilePartyGame,
      eval_mobilePartyAdversaryView_eq (params n) (E n) (I n) (R n) (hBud n) (h n) (hh n)
        (advZero n) (a₀ n) (a₁ n)]
  rw [hdist, Game.advantage_self]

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
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n)
    {n : ℕ} (hI : (params n).threshold + 1 ≤ (I n (e₀ n)).card) (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (proactiveMobilePartyGame params E I R h advZero a₀
        (fun k v => proactiveEpochReconstructDistinguisher params E I e₀ a₀ k v.epochShare) n)
      (proactiveMobilePartyGame params E I R h advZero a₁
        (fun k v => proactiveEpochReconstructDistinguisher params E I e₀ a₀ k v.epochShare) n) =
      1 := by
  rw [proactiveMobilePartyGame_epochOnly_eq, proactiveMobilePartyGame_epochOnly_eq]
  exact advantage_proactiveMobile_sameEpoch params E I e₀ a₀ a₁ hI hne

/-- Multiparty distinguisher exploiting a corrupted refreshing party `h n (k n) ∈ R n (k n)`: reads
`r_honest (k n)` from `v.refreshCoin (k n)`, reconstructs the full refresh randomness `δ`, shifts
epoch `(k n).succ` shares back to epoch `(k n).castSucc`, and reconstructs on
`I n (k n).castSucc ∪ I n (k n).succ`. -/
@[expose] noncomputable def proactivePartyHonestCorruptDistinguisher
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (k : ∀ n, Fin (E n)) (a₀ : ∀ n, F n) :
    MobilePartyAdversary F Party params E I R :=
  fun n v =>
    if hh : h n (k n) ∈ R n (k n) then
      let r_h := v.refreshCoin (k n) ⟨h n (k n), hh⟩
      let δ := ∑ j : Party n, Function.update (advZero n (k n)) (h n (k n)) r_h j
      let combined : (I n (k n).castSucc ∪ I n (k n).succ : Finset (Party n)) → F n := fun i =>
        if hi₀ : i.val ∈ I n (k n).castSucc then
          v.epochShare (k n).castSucc ⟨i.val, hi₀⟩
        else
          let hi₁ : i.val ∈ I n (k n).succ := (Finset.mem_union.mp i.property).resolve_left hi₀
          v.epochShare (k n).succ ⟨i.val, hi₁⟩ - share (params n) δ 0 i.val
      pure (decide (reconstruct (params n) (I n (k n).castSucc ∪ I n (k n).succ) combined = a₀ n))
    else
      pure false

/-- **Corrupted refreshing-party break (`= 1` advantage):** if the designated refreshing party
`h n (k n)` is corrupted during refresh `k n` (`h n (k n) ∈ R n (k n)`) and the adjacent epoch
coalitions together are authorized (`threshold + 1 ≤ (I n (k n).castSucc ∪ I n (k n).succ).card`),
then `proactivePartyHonestCorruptDistinguisher` achieves exact advantage `1` for any `a₀ n ≠ a₁ n`.
-/
theorem advantage_proactiveMobileParty_honestCorrupt
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (k : ∀ n, Fin (E n)) (a₀ a₁ : ∀ n, F n) {n : ℕ}
    (hh : h n (k n) ∈ R n (k n))
    (hU : (params n).threshold + 1 ≤ (I n (k n).castSucc ∪ I n (k n).succ).card)
    (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (proactiveMobilePartyGame params E I R h advZero a₀
        (proactivePartyHonestCorruptDistinguisher params E I R h advZero k a₀) n)
      (proactiveMobilePartyGame params E I R h advZero a₁
        (proactivePartyHonestCorruptDistinguisher params E I R h advZero k a₀) n) = 1 := by
  have hsupp (a : ∀ n, F n) : ∀ b ∈ (proactiveMobilePartyGame params E I R h advZero a
      (proactivePartyHonestCorruptDistinguisher params E I R h advZero k a₀) n).support,
      b = decide (a n = a₀ n) := fun b hb => by
    supp_cases hb [proactiveMobilePartyGame, mobilePartyAdversaryView,
      proactivePartyHonestCorruptDistinguisher] with ⟨_, ⟨r₀, r_h, rfl⟩, hmem⟩
    simp only [hh, ↓reduceDIte, mkMobilePartyTranscript, Function.update_self, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hmem
    subst hmem
    have hcomb :
        (fun i : (I n (k n).castSucc ∪ I n (k n).succ : Finset (Party n)) =>
          if hi₀ : i.val ∈ I n (k n).castSucc then
            epochShares (params n) (a n) r₀
              (fun e' => ∑ j : Party n, Function.update (advZero n e') (h n e') (r_h e') j)
              (k n).castSucc i.val
          else
            epochShares (params n) (a n) r₀
              (fun e' => ∑ j : Party n, Function.update (advZero n e') (h n e') (r_h e') j)
              (k n).succ i.val -
              share (params n)
                (∑ j : Party n, Function.update (advZero n (k n)) (h n (k n)) (r_h (k n)) j)
                0 i.val) =
        fun i : (I n (k n).castSucc ∪ I n (k n).succ : Finset (Party n)) =>
          epochShares (params n) (a n) r₀
            (fun e' => ∑ j : Party n, Function.update (advZero n e') (h n e') (r_h e') j)
            (k n).castSucc i.val := by
      funext i
      split_ifs
      · rfl
      · rw [epochShares_succ, refreshShare, add_sub_cancel_right]
    rw [hcomb]
    simp only [epochShares, reconstruct_share_eq_secret (params n) _ (a n) hU]
  exact Game.advantage_eq_one_of_support (by simp [hne.symm]) (hsupp a₀) (hsupp a₁)

/-- Epoch-`e₀` share set recoverable by combining `I e₀` with forward-propagated shares from
`I (e₀ - 1) ∩ R (e₀ - 1)` and backward-propagated shares from `R e₀ ∩ I (e₀ + 1)` using received
`partyRefresh` sub-shares. -/
@[expose] def propagatedEpochSet {Party : Type*} [DecidableEq Party] {E : ℕ}
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party) (e₀ : Fin (E + 1)) :
    Finset Party :=
  I e₀ ∪
    (if h : 0 < e₀.val then I ⟨e₀.val - 1, by omega⟩ ∩ R ⟨e₀.val - 1, by omega⟩ else ∅) ∪
    (if h : e₀.val < E then R ⟨e₀.val, h⟩ ∩ I ⟨e₀.val + 1, by omega⟩ else ∅)

/-- Recovers party `i`'s epoch-`e₀` share from a `MobilePartyTranscript`, either directly from
`I e₀`, by forward propagation from `I (e₀ - 1) ∩ R (e₀ - 1)`, or by backward propagation from
`R e₀ ∩ I (e₀ + 1)` using the received `partyRefresh` sub-shares (returning `0` outside
`propagatedEpochSet I R e₀`). -/
@[expose] noncomputable def recoverPropagatedShare {F Party : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] {params : Params F Party} {E : ℕ}
    {I : Fin (E + 1) → Finset Party} {R : Fin E → Finset Party}
    (e₀ : Fin (E + 1)) (v : MobilePartyTranscript params E I R) (i : Party) : F :=
  if hi : i ∈ I e₀ then
    v.epochShare e₀ ⟨i, hi⟩
  else if hprev : ∃ hpos : 0 < e₀.val,
      i ∈ I ⟨e₀.val - 1, by omega⟩ ∩ R ⟨e₀.val - 1, by omega⟩ then
    let k : Fin E := ⟨e₀.val - 1, Nat.sub_lt_right_of_lt_add hprev.1 e₀.isLt⟩
    have hmem : i ∈ I k.castSucc ∩ R k := hprev.2
    v.epochShare k.castSucc ⟨i, (Finset.mem_inter.mp hmem).1⟩ +
      ∑ j : Party, v.refreshSubshare k ⟨i, (Finset.mem_inter.mp hmem).2⟩ j
  else if hnext : ∃ hlt : e₀.val < E,
      i ∈ R ⟨e₀.val, hlt⟩ ∩ I (⟨e₀.val, hlt⟩ : Fin E).succ then
    let k : Fin E := ⟨e₀.val, hnext.1⟩
    have hmem : i ∈ R k ∩ I k.succ := hnext.2
    v.epochShare k.succ ⟨i, (Finset.mem_inter.mp hmem).2⟩ -
      ∑ j : Party, v.refreshSubshare k ⟨i, (Finset.mem_inter.mp hmem).1⟩ j
  else
    0

private theorem recoverPropagatedShare_mk {F Party : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] (params : Params F Party) (E : ℕ)
    (I : Fin (E + 1) → Finset Party) (R : Fin E → Finset Party)
    (h : Fin E → Party) (advZero : Fin E → Party → Randomness params) (a : F)
    (r₀ : Randomness params) (r_honest : Fin E → Randomness params)
    (e₀ : Fin (E + 1)) {i : Party} (hi_mem : i ∈ propagatedEpochSet I R e₀) :
    recoverPropagatedShare e₀
        (mkMobilePartyTranscript params E I R h advZero a r₀ r_honest) i =
      epochShares params a r₀
        (fun e' => ∑ j : Party, Function.update (advZero e') (h e') (r_honest e') j) e₀ i := by
  dsimp only [recoverPropagatedShare]
  split_ifs with hi hprev hnext
  · rfl
  · obtain ⟨hpos, _⟩ := hprev
    have heq : (⟨e₀.val - 1, by omega⟩ : Fin E).succ = e₀ := Fin.ext (by
      simp only [Fin.val_succ]
      omega)
    have hstep := congrFun
      (epochShares_succ params a r₀
        (fun e' => ∑ j : Party, Function.update (advZero e') (h e') (r_honest e') j)
        ⟨e₀.val - 1, by omega⟩) i
    simpa only [mkMobilePartyTranscript, ← share_sum, Finset.sum_const_zero, heq, refreshShare]
      using hstep.symm
  · obtain ⟨hlt, _⟩ := hnext
    have heq : (⟨e₀.val, hlt⟩ : Fin E).castSucc = e₀ := Fin.ext rfl
    have hstep := congrFun
      (epochShares_succ params a r₀
        (fun e' => ∑ j : Party, Function.update (advZero e') (h e') (r_honest e') j)
        ⟨e₀.val, hlt⟩) i
    simp only [mkMobilePartyTranscript, ← share_sum, Finset.sum_const_zero, hstep, refreshShare,
      add_sub_cancel_right, heq]
  · exfalso
    simp only [propagatedEpochSet, Finset.mem_union, hi, false_or] at hi_mem
    rcases hi_mem with hleft | hright
    · split_ifs at hleft with hpos
      · exact hprev ⟨hpos, hleft⟩
      · exact Finset.notMem_empty _ hleft
    · split_ifs at hright with hlt
      · exact hnext ⟨hlt, hright⟩
      · exact Finset.notMem_empty _ hright

/-- Multiparty distinguisher exploiting update-phase sub-shares to propagate shares into epoch
`e₀ n` from adjacent epochs and reconstruct on `propagatedEpochSet (I n) (R n) (e₀ n)`. -/
@[expose] noncomputable def proactivePartyStraddleDistinguisher
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ : ∀ n, F n) :
    MobilePartyAdversary F Party params E I R :=
  fun n v =>
    pure (decide (reconstruct (params n) (propagatedEpochSet (I n) (R n) (e₀ n))
      (fun i => recoverPropagatedShare (e₀ n) v i.val) = a₀ n))

/-- **Update-phase sub-share straddling break (`= 1` advantage):** whenever received `partyRefresh`
sub-shares let the adversary combine direct epoch-`e₀ n` shares with forward-propagated
`I (e₀ - 1) ∩ R (e₀ - 1)` shares and backward-propagated `R e₀ ∩ I (e₀ + 1)` shares into an
authorized set (`threshold + 1 ≤ (propagatedEpochSet (I n) (R n) (e₀ n)).card`),
`proactivePartyStraddleDistinguisher` achieves exact advantage `1` even when `h n k ∉ R n k` and
every single epoch satisfies `|I n e| ≤ threshold`. -/
theorem advantage_proactiveMobileParty_straddleUpdate
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (E : ℕ → ℕ)
    (I : ∀ n, Fin (E n + 1) → Finset (Party n))
    (R : ∀ n, Fin (E n) → Finset (Party n))
    (h : ∀ n, Fin (E n) → Party n)
    (advZero : ∀ n, Fin (E n) → Party n → Randomness (params n))
    (e₀ : ∀ n, Fin (E n + 1)) (a₀ a₁ : ∀ n, F n) {n : ℕ}
    (hP : (params n).threshold + 1 ≤ (propagatedEpochSet (I n) (R n) (e₀ n)).card)
    (hne : a₀ n ≠ a₁ n) :
    Game.advantage
      (proactiveMobilePartyGame params E I R h advZero a₀
        (proactivePartyStraddleDistinguisher params E I R e₀ a₀) n)
      (proactiveMobilePartyGame params E I R h advZero a₁
        (proactivePartyStraddleDistinguisher params E I R e₀ a₀) n) = 1 := by
  have hsupp (a : ∀ n, F n) : ∀ b ∈ (proactiveMobilePartyGame params E I R h advZero a
      (proactivePartyStraddleDistinguisher params E I R e₀ a₀) n).support,
      b = decide (a n = a₀ n) := fun b hb => by
    supp_cases hb [proactiveMobilePartyGame, mobilePartyAdversaryView,
      proactivePartyStraddleDistinguisher] with ⟨_, ⟨r₀, r_h, rfl⟩, rfl⟩
    have hrec :
        (fun i : propagatedEpochSet (I n) (R n) (e₀ n) =>
          recoverPropagatedShare (e₀ n)
            (mkMobilePartyTranscript (params n) (E n) (I n) (R n) (h n) (advZero n) (a n) r₀ r_h)
            i.val) =
        fun i : propagatedEpochSet (I n) (R n) (e₀ n) =>
          epochShares (params n) (a n) r₀
            (fun e' => ∑ j : Party n, Function.update (advZero n e') (h n e') (r_h e') j)
            (e₀ n) i.val :=
      funext fun i =>
        recoverPropagatedShare_mk (params n) (E n) (I n) (R n) (h n) (advZero n) (a n) r₀ r_h
          (e₀ n) i.property
    rw [hrec]
    simp only [epochShares, reconstruct_share_eq_secret (params n) _ (a n) hP]
  exact Game.advantage_eq_one_of_support (by simp [hne.symm]) (hsupp a₀) (hsupp a₁)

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
