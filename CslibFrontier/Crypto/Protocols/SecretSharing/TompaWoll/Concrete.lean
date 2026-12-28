/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PRHL

/-!
# Concrete cheating detection for algebraic-MAC Shamir sharing

`CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll` bounds the probability that checked
reconstruction of the `m`-key algebraic-MAC Shamir scheme accepts a wrong secret, against a
deterministic forging function (`authReconstruct_forge_le`). This module states the bound as a
`Game.SuccWithin` statement about randomized forgers, and gives the two attacks that show where it
stops.

**The bound.** In `forgeGame` a coalition `T` sees its shares of an honest dealing, replaces them
by the output of a randomized forger, and wins when the coalition `S` then reconstructs a secret
other than the dealt one. For `T` of at most `threshold` parties and `S` authorized, every forger
wins with probability at most `1 / |F| ^ m` (`forgeGame_succWithin`), for every class of forgers:
the bound is information-theoretic. A randomized forger is a mixture of deterministic ones, with
the mixing distribution `PMF.pi` drawing an independent output for every view.

**Tightness in `m`.** The single cheater of the Tompa–Woll attack, who shifts its secret share by
a nonzero amount with `tompaWollForge` and submits any key and tag shares, wins with probability
exactly `1 / |F| ^ m` (`succProbability_forgeGame_tompaWollForger`). For `m = 0` this is
probability `1`: plain Shamir sharing detects nothing.

**Tightness in the coalition.** The bound needs `T` unauthorized. An authorized coalition that
reconstructs alone learns the secret and the keys, and `reshareForger` wins with probability `1`
(`succProbability_forgeGame_reshareForger`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.forgeWins`,
  `Cslib.Crypto.Protocols.SecretSharing.forgeGame`: the winning condition and the forgery game.
* `Cslib.Crypto.Protocols.SecretSharing.tompaWollForger`,
  `Cslib.Crypto.Protocols.SecretSharing.reshareForger`: the two attacks.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.forgeGame_succWithin`: every randomized forger for an
  unauthorized coalition wins with probability at most `1 / |F| ^ m`.
* `Cslib.Crypto.Protocols.SecretSharing.succProbability_forgeGame_tompaWollForger`: the single
  cheater attains it.
* `Cslib.Crypto.Protocols.SecretSharing.succProbability_forgeGame_reshareForger`: an authorized
  coalition wins with probability `1`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].

The scheme, the deterministic bound and the single-cheater attack are those of
`CslibFrontier.Crypto.Protocols.SecretSharing.TompaWoll`, which states what it takes from the
literature; as there, the primary source of the Tompa–Woll attack is not in `references.bib` and
was not consulted. The game with randomized forgers and the attack by an authorized coalition are
this module's formulation.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Probability
open scoped NNReal ENNReal

section Fixed

variable {F Party : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
  [DecidableEq Party]

/-- The cheating coalition `T` wins when, with its shares replaced by `forged`, checked
reconstruction by `S` accepts a secret other than `secret`. -/
@[expose] noncomputable def forgeWins (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (secret : F) (r : AuthRandomness params m)
    (forged : T → AuthShare F m) : Bool :=
  (authReconstruct params m S
    (submitForgedShares T S (authShare params m r secret) forged)).any fun s' =>
      decide (s' ≠ secret)

/-- The forgery game against algebraic-MAC Shamir sharing: deal `secret` honestly, give the
coalition `T` its shares, let the forger `A` replace them, and accept when `forgeWins`. -/
@[expose] noncomputable def forgeGame (params : Shamir.Params F Party) (m : ℕ)
    (T S : Finset Party) (secret : F)
    (A : (T → AuthShare F m) → ProbComp (T → AuthShare F m)) : Game :=
  (authGen params m).bind fun r =>
    (A fun i => authShare params m r secret i.val).eval.map
      (forgeWins params m T S secret r)

/-- The single cheater `c` of the Tompa–Woll attack as a forger: shift the secret share by
`delta` with `tompaWollForge`, and submit the key and tag shares `newKey` and `newTag`, which may
depend on the cheater's view. -/
@[expose] noncomputable def tompaWollForger {m : ℕ} (params : Shamir.Params F Party)
    (S : Finset Party) (c : S) (delta : F)
    (newKey newTag : (({c.val} : Finset Party) → AuthShare F m) → Fin m → F)
    (σ : ({c.val} : Finset Party) → AuthShare F m) :
    ProbComp (({c.val} : Finset Party) → AuthShare F m) :=
  pure fun i => ⟨tompaWollForge params S c delta (σ i).secretShare, newKey σ, newTag σ⟩

/-- The forger for a coalition `S` that reconstructs alone: recover the secret `s` and the keys
`k` from the view, and submit the constant shares of `s + 1`, `k` and the tags `k j * (s + 1)`. -/
@[expose] noncomputable def reshareForger (params : Shamir.Params F Party) (m : ℕ)
    (S : Finset Party) (σ : S → AuthShare F m) : ProbComp (S → AuthShare F m) :=
  let s := Shamir.reconstruct params S fun i => (σ i).secretShare
  let k := fun j => Shamir.reconstruct params S fun i => (σ i).keyShare j
  pure fun _ => ⟨s + 1, k, fun j => k j * (s + 1)⟩

/-- **The bound is attained.** The single cheater of the Tompa–Woll attack with a nonzero shift
`delta` wins `forgeGame` with probability exactly `1 / |F| ^ m`, whatever key and tag shares it
submits. For `m = 0` it always wins. -/
theorem succProbability_forgeGame_tompaWollForger (params : Shamir.Params F Party) (m : ℕ)
    (ht : 1 ≤ params.threshold) {S : Finset Party} (hs : Shamir.authorized params S) (c : S)
    (secret delta : F) (hdelta : delta ≠ 0)
    (newKey newTag : (({c.val} : Finset Party) → AuthShare F m) → Fin m → F) :
    Game.succProbability
        (forgeGame params m {c.val} S secret (tompaWollForger params S c delta newKey newTag)) =
      ((Fintype.card F : ℝ≥0) ^ m)⁻¹ := by
  have key := authReconstruct_tompaWollForge_prob_eq params m ht hs c secret delta hdelta
    newKey newTag
  dsimp only at key
  have hgame : forgeGame params m {c.val} S secret
      (tompaWollForger params S c delta newKey newTag) =
      (authGen params m).map fun r => (authReconstruct params m S
        (submitForgedShares {c.val} S (authShare params m r secret) fun i =>
          ⟨tompaWollForge params S c delta (authShare params m r secret i.val).secretShare,
            newKey fun i => authShare params m r secret i.val,
            newTag fun i => authShare params m r secret i.val⟩)).isSome := by
    unfold forgeGame
    simp only [tompaWollForger, ProbComp.eval_pure, PMF.pure_map, forgeWins]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun r => congrArg PMF.pure ?_)
    have hv : Shamir.reconstruct params S (fun i : S =>
        (submitForgedShares {c.val} S (authShare params m r secret) (fun i =>
          (⟨tompaWollForge params S c delta (authShare params m r secret i.val).secretShare,
            newKey fun i => authShare params m r secret i.val,
            newTag fun i => authShare params m r secret i.val⟩ : AuthShare F m)) i).secretShare) =
        secret + delta := by
      rw [← reconstruct_tompaWollForge_share params r.secretCoeffs secret delta hs c]
      refine congrArg _ (funext fun i => ?_)
      by_cases hi : i = c <;> simp [submitForgedShares, hi, authShare]
    unfold authReconstruct
    split_ifs with h <;> simp [hv, hdelta, h]
  rw [hgame, Game.succProbability, key]
  simp

/-- **The coalition bound is needed.** An authorized coalition `S` that reconstructs alone wins
`forgeGame` with probability `1`, for every number `m` of keys. -/
theorem succProbability_forgeGame_reshareForger (params : Shamir.Params F Party) (m : ℕ)
    {S : Finset Party} (hS : Shamir.authorized params S) (secret : F) :
    Game.succProbability (forgeGame params m S S secret (reshareForger params m S)) = 1 := by
  have hconst : ∀ x : F, Shamir.reconstruct params S (fun _ : S => x) = x := fun x => by
    simpa using Shamir.reconstruct_share_eq_secret params 0 x hS
  refine Game.succProbability_bind_eq_of_support _ fun r _ => Game.succProbability_eq_one_iff.mpr ?_
  have hsub : submitForgedShares S S (authShare params m r secret)
      (fun _ => (⟨secret + 1, r.macKeys, fun j => r.macKeys j * (secret + 1)⟩ :
        AuthShare F m)) =
      fun _ => ⟨secret + 1, r.macKeys, fun j => r.macKeys j * (secret + 1)⟩ :=
    funext fun i => by simp [submitForgedShares]
  simp only [reshareForger, authShare, Shamir.reconstruct_share_eq_secret params _ _ hS,
    ProbComp.eval_pure, PMF.pure_map, forgeWins, hsub]
  simp [authReconstruct, authVerify, hconst]

end Fixed

variable {Resource : Type*} {F Party : ℕ → Type} [∀ κ, Field (F κ)] [∀ κ, Fintype (F κ)]
  [∀ κ, DecidableEq (F κ)] [∀ κ, Fintype (Party κ)] [∀ κ, DecidableEq (Party κ)]

/-- **Cheating detection, concretely.** For a coalition `T κ` of at most `threshold` parties and
an authorized reconstructing coalition `S κ`, every randomized forger wins `forgeGame` with
probability at most `1 / |F| ^ m`, for every class of forgers. -/
theorem forgeGame_succWithin (params : ∀ κ, Shamir.Params (F κ) (Party κ)) (m : ℕ → ℕ)
    (T S : ∀ κ, Finset (Party κ)) (hT : ∀ κ, (T κ).card ≤ (params κ).threshold)
    (hS : ∀ κ, Shamir.authorized (params κ) (S κ)) (secret : ∀ κ, F κ)
    (Within : ℕ → Resource →
      (∀ κ, (T κ → AuthShare (F κ) (m κ)) → ProbComp (T κ → AuthShare (F κ) (m κ))) → Prop) :
    Game.SuccWithin
      (fun A κ => forgeGame (params κ) (m κ) (T κ) (S κ) (secret κ) (A κ)) Within
      (fun κ _ => ((Fintype.card (F κ) : ℝ≥0) ^ m κ)⁻¹) := fun κ _ A _ => by
  refine (ENNReal.toNNReal_mono (b := ((Fintype.card (F κ) : ℝ≥0∞) ^ m κ)⁻¹) (by simp) ?_).trans_eq
    (by simp)
  let K σ := (A κ σ).eval
  have hpi σ : (A κ σ).eval = (PMF.pi K).map (· σ) := (PMF.pi_map_eval K σ).symm
  simp only [forgeGame, hpi, rhl_inline]
  rhl_swap left x to_front
  exact PMF.bind_apply_le_on_support _ fun f _ =>
    authReconstruct_forge_le (params κ) (m κ) (T κ) (S κ) (hT κ) (hS κ) (secret κ) f

end Cslib.Crypto.Protocols.SecretSharing
