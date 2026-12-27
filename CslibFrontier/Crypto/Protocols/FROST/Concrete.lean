/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.FROST
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.SuppCases

/-!
# Game-Level Perfect Nonce Uniformity, SHVZK, and Attack Boundaries for FROST

This module provides game-level packaging (`PMF` equality and `ε = 0` `Game.IndistinguishableWithin`
wrappers) of the exact finite-`PMF` properties of `Cslib.Crypto.Protocols.FROST`
(`map_aggEffectiveNonce_uniform` and `map_realShareTranscript_eq_simShareTranscript`), together with
hypothesis-necessity boundary refutations and an explicit nonce-reuse / disabled-binding recovery
attack (`recoverShare_of_effectiveNonce_eq`) achieving success probability `1`.

## Scope and limitations

All positive results here are exact `PMF` game equalities (`ε = 0`) with no dependence on runtime,
query count, or concrete `{Resource, Within}` constraints. The recovery game characterizes an attack
when nonce binding fails (`e₁ * ρ₁ = e₂ * ρ₂`), not a key-extraction security bound. Computational
EUF-CMA unforgeability and ROM forking extraction are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.FROST.frostAggNonceRealGame` and
  `Cslib.Crypto.Protocols.FROST.frostAggNonceIdealGame`: quorum aggregate effective-nonce
  uniformity experiments when participant `h n` samples a uniform `NoncePair (q n)` and all
  other participants use fixed non-rushing nonces `other n`.
* `Cslib.Crypto.Protocols.FROST.frostShareRealGame` and
  `Cslib.Crypto.Protocols.FROST.frostShareSimGame`: fixed-challenge single-signer SHVZK
  experiments comparing `(commitNonces, partialSign)` under uniform `NoncePair` against
  `simShareTranscript`.
* `Cslib.Crypto.Protocols.FROST.frostShareRecoveryGame`: key-share recovery attack game under two
  partial signatures sharing an effective nonce across distinct challenges.

## Main results

* `Cslib.Crypto.Protocols.FROST.frostAggNonceRealGame_eq_ideal` and
  `Cslib.Crypto.Protocols.FROST.frostAggNonce_indistinguishableWithin`: exact `PMF` game equality
  (and `ε = 0` `Game.IndistinguishableWithin` packaging) whenever honest participant `h n ∈ S n`.
* `Cslib.Crypto.Protocols.FROST.not_frostAggNonce_indistinguishableWithin_noHonest`: boundary
  refutation with advantage `1 - (q n₀ : ℝ≥0)⁻¹` when `h n₀ ∉ S n₀`.
* `Cslib.Crypto.Protocols.FROST.frostShareRealGame_eq_sim` and
  `Cslib.Crypto.Protocols.FROST.frostShareSHVZK_indistinguishableWithin`: exact `PMF` game equality
  (and `ε = 0` `Game.IndistinguishableWithin` packaging) whenever `vk n = share n • g n`.
* `Cslib.Crypto.Protocols.FROST.not_frostShareSHVZK_indistinguishableWithin_badVk`: boundary
  refutation with advantage `1` via `verifyShare` whenever `vk n₀ ≠ share n₀ • g n₀` and
  `c n₀ * lam n₀ ≠ 0` over prime `q n₀`.
* `Cslib.Crypto.Protocols.FROST.not_frostShareUnrecoverable_of_effectiveNonce_eq`: explicit
  key-share recovery attack with success probability `1` under effective-nonce reuse or disabled
  binding (`e = 0` or `ρ = 0`) across distinct challenges.

## References

Follows `CslibFrontier.Crypto.Protocols.FROST` (Komlo and Goldberg, SAC 2020; plain prose citation
without proceedings page or theorem locators).
-/

public section

namespace Cslib.Crypto.Protocols.FROST

open Cslib.Crypto
open Cslib.Probability
open scoped NNReal

section AggNonce

variable {Adversary Resource : Type*} {Party : ℕ → Type} {q : ℕ → ℕ}
variable [∀ n, DecidableEq (Party n)] [∀ n, NeZero (q n)]

/-- Real quorum aggregate effective-nonce game: participant `h n` draws a fresh uniform
`NoncePair (q n)` while all other participants use fixed nonces `other n`. -/
@[expose] noncomputable def frostAggNonceRealGame (S : ∀ n, Finset (Party n)) (h : ∀ n, Party n)
    (other : ∀ n, Party n → NoncePair (q n)) (ρ : ∀ n, Party n → ZMod (q n))
    (eval : Adversary → ∀ n, ZMod (q n) → PMF Bool) (adversary : Adversary) (n : ℕ) : Game := do
  let np ← PMF.uniformOfFintype (NoncePair (q n))
  eval adversary n (aggEffectiveNonce (S n) (Function.update (other n) (h n) np) (ρ n))

/-- Ideal quorum aggregate effective-nonce game: feeds a uniform scalar from `ZMod (q n)` to the
adversary. -/
@[expose] noncomputable def frostAggNonceIdealGame
    (eval : Adversary → ∀ n, ZMod (q n) → PMF Bool) (adversary : Adversary) (n : ℕ) : Game := do
  let r ← PMF.uniformOfFintype (ZMod (q n))
  eval adversary n r

/-- Exact `PMF` game equality between `frostAggNonceRealGame` and `frostAggNonceIdealGame` when
`h n ∈ S n`, lifting `map_aggEffectiveNonce_uniform`. -/
theorem frostAggNonceRealGame_eq_ideal (S : ∀ n, Finset (Party n)) (h : ∀ n, Party n)
    (n : ℕ) (hh : h n ∈ S n) (other : ∀ n, Party n → NoncePair (q n))
    (ρ : ∀ n, Party n → ZMod (q n)) (eval : Adversary → ∀ n, ZMod (q n) → PMF Bool)
    (adversary : Adversary) :
    frostAggNonceRealGame S h other ρ eval adversary n =
      frostAggNonceIdealGame eval adversary n := by
  change (PMF.uniformOfFintype (NoncePair (q n))).bind
      ((eval adversary n) ∘ fun np =>
        aggEffectiveNonce (S n) (Function.update (other n) (h n) np) (ρ n)) =
    frostAggNonceIdealGame eval adversary n
  rw [← PMF.bind_map, map_aggEffectiveNonce_uniform (S n) hh (other n) (ρ n),
    frostAggNonceIdealGame]
  rfl

/-- Game-level packaging of `frostAggNonceRealGame_eq_ideal` as exact zero advantage in
`Game.IndistinguishableWithin` over any `{Resource, Within}`. -/
theorem frostAggNonce_indistinguishableWithin (S : ∀ n, Finset (Party n)) (h : ∀ n, Party n)
    (hh : ∀ n, h n ∈ S n) (other : ∀ n, Party n → NoncePair (q n))
    (ρ : ∀ n, Party n → ZMod (q n)) (eval : Adversary → ∀ n, ZMod (q n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin (frostAggNonceRealGame S h other ρ eval)
      (frostAggNonceIdealGame eval) Within (fun _ _ => 0) := by
  intro n _ adversary _
  rw [frostAggNonceRealGame_eq_ideal S h n (hh n) other ρ eval adversary]
  exact (Game.advantage_self _).le

/-- **No-honest-signer boundary refutation**: if `h n₀ ∉ S n₀`, updating `other n₀` at `h n₀` does
not affect `S n₀`, so `aggEffectiveNonce` collapses to the deterministic constant
`aggEffectiveNonce (S n₀) (other n₀) (ρ n₀)` and the point-test distinguisher achieves advantage
`1 - (q n₀ : ℝ≥0)⁻¹`, refuting `IndistinguishableWithin` for any smaller error budget. -/
theorem not_frostAggNonce_indistinguishableWithin_noHonest
    (S : ∀ n, Finset (Party n)) (h : ∀ n, Party n) (other : ∀ n, Party n → NoncePair (q n))
    (ρ : ∀ n, Party n → ZMod (q n)) (eval : Adversary → ∀ n, ZMod (q n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r : Resource) (adv : Adversary) (hw : Within n₀ r adv) (hnot : h n₀ ∉ S n₀)
    (hε : ε n₀ r < 1 - (q n₀ : ℝ≥0)⁻¹)
    (heval : ∀ x, eval adv n₀ x =
      PMF.pure (decide (x = aggEffectiveNonce (S n₀) (other n₀) (ρ n₀)))) :
    ¬ Game.IndistinguishableWithin (frostAggNonceRealGame S h other ρ eval)
        (frostAggNonceIdealGame eval) Within ε := by
  have hconst : ∀ np : NoncePair (q n₀),
      aggEffectiveNonce (S n₀) (Function.update (other n₀) (h n₀) np) (ρ n₀) =
        aggEffectiveNonce (S n₀) (other n₀) (ρ n₀) := fun np =>
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ h n₀ := fun he => hnot (he ▸ hi)
      simp [Function.update_of_ne hne]
  have hreal : frostAggNonceRealGame S h other ρ eval adv n₀ = PMF.pure true := by
    simp only [frostAggNonceRealGame, hconst, heval, decide_true]
    exact (PMF.uniformOfFintype (NoncePair (q n₀))).bind_const _
  have hideal : frostAggNonceIdealGame eval adv n₀ =
      (PMF.uniformOfFintype (ZMod (q n₀))).map
        (fun x => decide (x = aggEffectiveNonce (S n₀) (other n₀) (ρ n₀))) := by
    rw [frostAggNonceIdealGame, ← PMF.bind_pure_comp]
    congr 1
    funext x
    exact heval x
  have hsp2 : Game.succProbability (frostAggNonceIdealGame eval adv n₀) = (q n₀ : ℝ≥0)⁻¹ := by
    rw [hideal, Game.succProbability]
    simp [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card]
  have hadv : Game.advantage (frostAggNonceRealGame S h other ρ eval adv n₀)
      (frostAggNonceIdealGame eval adv n₀) = 1 - (q n₀ : ℝ≥0)⁻¹ := by
    rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, hsp2]
  exact Game.IndistinguishableWithin.not_of_lt n₀ r adv hw (lt_of_lt_of_eq hε hadv.symm)

end AggNonce

section ShareSHVZK

variable {Adversary Resource : Type*} {G : ℕ → Type} {q : ℕ → ℕ}
variable [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, NeZero (q n)]

/-- Fixed-challenge single-signer SHVZK real game: samples a uniform `NoncePair` and passes
`(commitNonces g np, partialSign np ρ lam share c)` to `eval adversary n`. -/
@[expose] noncomputable def frostShareRealGame (g : ∀ n, G n) (ρ lam share c : ∀ n, ZMod (q n))
    (eval : Adversary → ∀ n, ShareTranscript (G n) (q n) → PMF Bool)
    (adversary : Adversary) (n : ℕ) : Game := do
  let np ← PMF.uniformOfFintype (NoncePair (q n))
  eval adversary n ⟨commitNonces (g n) np, partialSign np (ρ n) (lam n) (share n) (c n)⟩

/-- Fixed-challenge single-signer SHVZK simulator game: samples uniform `(z, e)` and passes
`simShareTranscript g vk ρ lam c z e` to `eval adversary n`. -/
@[expose] noncomputable def frostShareSimGame (g vk : ∀ n, G n) (ρ lam c : ∀ n, ZMod (q n))
    (eval : Adversary → ∀ n, ShareTranscript (G n) (q n) → PMF Bool)
    (adversary : Adversary) (n : ℕ) : Game := do
  let (z, e) ← PMF.uniformOfFintype (ZMod (q n) × ZMod (q n))
  eval adversary n (simShareTranscript (g n) (vk n) (ρ n) (lam n) (c n) z e)

/-- The SHVZK simulator `simShareTranscript` always satisfies `verifyShare` against `vk`. -/
private theorem verifyShare_simShareTranscript {G' : Type*} {q' : ℕ}
    [AddCommGroup G'] [Module (ZMod q') G'] (g vk : G') (ρ lam c z e : ZMod q') :
    verifyShare g (simShareTranscript g vk ρ lam c z e).commit ρ lam c vk
      (simShareTranscript g vk ρ lam c z e).z := by
  simp only [simShareTranscript, verifyShare, boundCommit]
  abel

/-- Exact `PMF` game equality between `frostShareRealGame` and `frostShareSimGame` when
`vk n = share n • g n`, lifting `map_realShareTranscript_eq_simShareTranscript`. -/
theorem frostShareRealGame_eq_sim (g vk : ∀ n, G n)
    (ρ lam share c : ∀ n, ZMod (q n)) (n : ℕ) (hvk : vk n = share n • g n)
    (eval : Adversary → ∀ n, ShareTranscript (G n) (q n) → PMF Bool)
    (adversary : Adversary) :
    frostShareRealGame g ρ lam share c eval adversary n =
      frostShareSimGame g vk ρ lam c eval adversary n := by
  have htrans :=
    map_realShareTranscript_eq_simShareTranscript (g n) (ρ n) (lam n) (share n) (c n)
  rw [← hvk] at htrans
  change (PMF.uniformOfFintype (NoncePair (q n))).bind ((eval adversary n) ∘ fun np =>
        { commit := commitNonces (g n) np,
          z := partialSign np (ρ n) (lam n) (share n) (c n) }) =
    (PMF.uniformOfFintype (ZMod (q n) × ZMod (q n))).bind ((eval adversary n) ∘ fun (z, e) =>
        simShareTranscript (g n) (vk n) (ρ n) (lam n) (c n) z e)
  rw [← PMF.bind_map, ← PMF.bind_map, htrans]

/-- Game-level packaging of `frostShareRealGame_eq_sim` as exact zero advantage in
`Game.IndistinguishableWithin` over any `{Resource, Within}`. -/
theorem frostShareSHVZK_indistinguishableWithin (g vk : ∀ n, G n)
    (ρ lam share c : ∀ n, ZMod (q n)) (hvk : ∀ n, vk n = share n • g n)
    (eval : Adversary → ∀ n, ShareTranscript (G n) (q n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin (frostShareRealGame g ρ lam share c eval)
      (frostShareSimGame g vk ρ lam c eval) Within (fun _ _ => 0) := by
  intro n _ adversary _
  rw [frostShareRealGame_eq_sim g vk ρ lam share c n (hvk n) eval adversary]
  exact (Game.advantage_self _).le

/-- **Wrong-verification-key SHVZK refutation**: over prime `q n₀`, if `vk n₀ ≠ share n₀ • g n₀`
and `c n₀ * lam n₀ ≠ 0`, then testing `verifyShare` rejects every real transcript while accepting
every simulated transcript, achieving advantage `1` and refuting `IndistinguishableWithin` for any
`ε n₀ r < 1`. -/
theorem not_frostShareSHVZK_indistinguishableWithin_badVk
    (g vk : ∀ n, G n) (ρ lam share c : ∀ n, ZMod (q n))
    (eval : Adversary → ∀ n, ShareTranscript (G n) (q n) → PMF Bool)
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r : Resource) (adv : Adversary) (hw : Within n₀ r adv) (hε : ε n₀ r < 1)
    [DecidableEq (G n₀)] [Fact (q n₀).Prime] (hne : vk n₀ ≠ share n₀ • g n₀)
    (hcl : c n₀ * lam n₀ ≠ 0)
    (heval : ∀ tr, eval adv n₀ tr =
      PMF.pure (decide (verifyShare (g n₀) tr.commit (ρ n₀) (lam n₀) (c n₀) (vk n₀) tr.z))) :
    ¬ Game.IndistinguishableWithin (frostShareRealGame g ρ lam share c eval)
        (frostShareSimGame g vk ρ lam c eval) Within ε := by
  refine Game.IndistinguishableWithin.not_of_lt n₀ r adv hw (hε.trans_eq ?_)
  refine (Game.advantage_eq_one_of_support Bool.false_ne_true (fun b hb => ?_)
    fun b hb => ?_).symm
  · supp_cases hb [frostShareRealGame, heval] with ⟨np, rfl⟩
    refine decide_eq_false fun hver => hne ?_
    have hsmul := add_left_cancel
      ((verifyShare_partialSign (g n₀) np (ρ n₀) (lam n₀) (share n₀) (c n₀)).symm.trans hver)
    have hinv := congrArg ((c n₀ * lam n₀)⁻¹ • ·) hsmul
    simpa only [inv_smul_smul₀ hcl] using hinv.symm
  · supp_cases hb [frostShareSimGame, heval] with ⟨⟨z, e⟩, rfl⟩
    exact decide_eq_true (verifyShare_simShareTranscript _ _ _ _ _ z e)

end ShareSHVZK

section NonceReuseRecovery

variable {Adversary Resource : Type*} {q : ℕ → ℕ} [∀ n, NeZero (q n)]

/-- Key-share recovery attack game for two partial signatures with shared hiding scalar `d` and
fixed binding components `(e₁, ρ₁)` and `(e₂, ρ₂)` under challenges `(c₁, c₂)`. -/
@[expose] noncomputable def frostShareRecoveryGame (e₁ e₂ ρ₁ ρ₂ lam share c₁ c₂ : ∀ n, ZMod (q n))
    (recover : Adversary → ∀ n, ZMod (q n) → ZMod (q n) → PMF (ZMod (q n)))
    (adversary : Adversary) (n : ℕ) : Game := do
  let d ← PMF.uniformOfFintype (ZMod (q n))
  let z₁ := partialSign ⟨d, e₁ n⟩ (ρ₁ n) (lam n) (share n) (c₁ n)
  let z₂ := partialSign ⟨d, e₂ n⟩ (ρ₂ n) (lam n) (share n) (c₂ n)
  (recover adversary n z₁ z₂).map fun guess => decide (guess = share n)

/-- **Effective-nonce reuse / disabled-binding attack**: over prime `q n₀`, whenever
`e₁ n₀ * ρ₁ n₀ = e₂ n₀ * ρ₂ n₀` (covering nonce reuse as well as `e = 0` or `ρ = 0`), `lam n₀ ≠ 0`,
and `c₁ n₀ ≠ c₂ n₀`, the explicit extractor `(z₁ - z₂) * (lam n₀ * (c₁ n₀ - c₂ n₀))⁻¹` recovers
`share n₀` with probability `1`, refuting `Game.SuccWithin` for any `ε n₀ r < 1`. -/
theorem not_frostShareUnrecoverable_of_effectiveNonce_eq
    (e₁ e₂ ρ₁ ρ₂ lam share c₁ c₂ : ∀ n, ZMod (q n))
    (recover : Adversary → ∀ n, ZMod (q n) → ZMod (q n) → PMF (ZMod (q n)))
    (Within : ℕ → Resource → Adversary → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n₀ : ℕ) (r : Resource) (adv : Adversary) (hw : Within n₀ r adv) (hε : ε n₀ r < 1)
    [Fact (q n₀).Prime]
    (hbind : e₁ n₀ * ρ₁ n₀ = e₂ n₀ * ρ₂ n₀) (hlam : lam n₀ ≠ 0) (hc : c₁ n₀ ≠ c₂ n₀)
    (hrecover : ∀ z₁ z₂, recover adv n₀ z₁ z₂ =
      PMF.pure ((z₁ - z₂) * (lam n₀ * (c₁ n₀ - c₂ n₀))⁻¹)) :
    ¬ Game.SuccWithin (frostShareRecoveryGame e₁ e₂ ρ₁ ρ₂ lam share c₁ c₂ recover) Within ε := by
  refine Game.SuccWithin.not_of_lt n₀ r adv hw (hε.trans_eq ?_)
  refine (Game.succProbability_eq_one_of_support fun b hb => ?_).symm
  supp_cases hb [frostShareRecoveryGame, hrecover] with ⟨_, rfl⟩
  exact decide_eq_true
    (recoverShare_of_effectiveNonce_eq (by simp [effectiveNonce, hbind]) hlam hc)

end NonceReuseRecovery

end Cslib.Crypto.Protocols.FROST
