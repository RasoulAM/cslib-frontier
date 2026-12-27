/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BlindSchnorr
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.AttackReplay

/-!
# Game-level concrete security and refutations for Blind Schnorr signatures

This module packages the prime-order uniformity and parallel two-message blindness guarantees of
`Cslib.Crypto.Protocols.BlindSchnorr` at the game level
(`Cslib.Crypto.Game.IndistinguishableWithin`), together with non-vacuity refutations showing
necessity of both `g ≠ 0` and `Fintype.card G = q`:

1. **Game-level `ε = 0` parallel two-message blindness (`blindness_indistinguishableWithin`)**:
   Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero` for any prime-order group family
   `[Fact (q n).Prime]`, generator `g n ≠ 0`, `Fintype.card (G n) = q n`, arbitrary challenge map
   `H`, arbitrary key `pk`, and arbitrary `{Resource, Within}` (no runtime or query bounds;
   computational / ROM unforgeability and key-extraction bounds are out of scope).
2. **Unified non-vacuity break when `g = 0` or `Fintype.card G ≠ q`
   (`advantage_blindness_eq_one_of_proj`)**:
   Whenever an additive projection `proj : G n₀ →+ ZMod (q n₀)` annihilates `g` (`proj (g n₀) = 0`)
   and normalizes `pk` (`proj (pk n₀) = 1`) — covering both degenerate `g = 0` over `ZMod q` and
   non-cyclic `G = ZMod q × ZMod q` (`|G| = q^2 ≠ q`) with `g = (1, 0), pk = (0, 1)` — the
   challenge map `cancelChallengeHash proj m₁` collapses `c'₀` deterministically to `0` (`m₀`) vs
   `1` (`m₁`), giving `challengeBitAdversary` exact advantage `1` on `blindnessExp` whenever
   `(1 : ZMod (q n₀)) ≠ 0`. Callers derive `¬ Game.IndistinguishableWithin ...` via
   `Game.IndistinguishableWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.Protocols.BlindSchnorr.BlindnessAdversary`: family adversary for parallel
  two-message Blind Schnorr blindness.
* `Cslib.Crypto.Protocols.BlindSchnorr.blindnessExp`: parallel two-message blindness game
  family.
* `Cslib.Crypto.Protocols.BlindSchnorr.cancelChallengeHash`,
  `Cslib.Crypto.Protocols.BlindSchnorr.challengeBitAdversary`: projection-cancelling challenge hash
  and trivial constant distinguisher breaking non-prime-order or `g = 0` instances.

## Main results

* `Cslib.Crypto.Protocols.BlindSchnorr.blindness_indistinguishableWithin`: `ε = 0` game-level
  unconditional blindness guarantee under `[Fact (q n).Prime]`, `g n ≠ 0`, and
  `Fintype.card (G n) = q n`.
* `Cslib.Crypto.Protocols.BlindSchnorr.advantage_blindness_eq_one_of_proj`: exact `= 1`
  projection-based blindness break when `proj (g n₀) = 0` and `proj (pk n₀) = 1`.

## References

* T. Okamoto, *Provably Secure and Practical Identification Schemes and Corresponding Signature
  Schemes* (CRYPTO 1992); D. Pointcheval, J. Stern, *Security Arguments for Digital Signatures and
  Blind Signatures* ([PointchevalStern2000]; background reference; specific page locators not
  consulted).
-/

public section

namespace Cslib.Crypto.Protocols.BlindSchnorr

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Game-level `ε = 0` `{Resource, Within}` blindness packaging -/

/-- Family adversary for the parallel two-message Blind Schnorr experiment: a stateful
`BlindSigner` and a distinguisher on `BlindnessView` at each parameter `n`. -/
structure BlindnessAdversary
    (St₁ St₂ G : ℕ → Type) (q : ℕ → ℕ) where
  /-- Stateful parallel two-message signer at security parameter `n`. -/
  signer : ∀ n, BlindSigner (St₁ n) (St₂ n) (G n) (q n)
  /-- Distinguisher on the view and unblinded output pair at parameter `n`. -/
  distinguisher : ∀ n, BlindnessView (St₂ n) (G n) (q n) → PMF Bool

/-- Parallel two-message Blind Schnorr blindness experiment for challenge bit `b` against `A`. -/
@[expose] noncomputable def blindnessExp
    {St₁ St₂ G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n)) (pk : ∀ n, G n)
    (m₀ m₁ : ∀ n, M n) (b : Bool)
    (A : BlindnessAdversary St₁ St₂ G q) (n : ℕ) : Game :=
  blindnessGame (g n) (H n) (pk n) (m₀ n) (m₁ n) (A.signer n) (A.distinguisher n) b

/-- Game-level `ε = 0` packaging of `blindnessAdvantage_eq_zero`: under `[Fact (q n).Prime]`,
`g n ≠ 0`, and `Fintype.card (G n) = q n`, `blindnessExp ... false` and `blindnessExp ... true`
have exact distinguishing advantage `0` under arbitrary `{Resource, Within}` (no computational/ROM
unforgeability or key extraction is claimed). -/
theorem blindness_indistinguishableWithin
    {St₁ St₂ G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ} {Resource : Type*}
    [∀ n, Fact (q n).Prime] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (hcard : ∀ n, Fintype.card (G n) = q n)
    (H : ∀ n, G n → M n → ZMod (q n)) (pk : ∀ n, G n) (m₀ m₁ : ∀ n, M n)
    (Within : ℕ → Resource → BlindnessAdversary St₁ St₂ G q → Prop) :
    Game.IndistinguishableWithin
      (blindnessExp g H pk m₀ m₁ false) (blindnessExp g H pk m₀ m₁ true)
      Within (fun _ _ => 0) := by
  intro n _ A _
  exact le_of_eq (blindnessAdvantage_eq_zero (g n) (hg n) (hcard n) (H n) (pk n) (m₀ n) (m₁ n)
    (A.signer n) (A.distinguisher n))

/-! ### 2. Non-vacuity refutations for `g = 0` and `Fintype.card G ≠ q` -/

/-- Challenge hash cancelling a `proj : G →+ ZMod q` image and separating `m₁` from `m ≠ m₁`. -/
@[expose] def cancelChallengeHash {q : ℕ} {G M : Type*} [AddZeroClass G] [DecidableEq M]
    (proj : G →+ ZMod q) (m₁ : M) (R' : G) (m : M) : ZMod q :=
  (if m = m₁ then 1 else 0) - proj R'

/-- Trivial stateful signer emitting `R₀ = R₁ = 0` and responses `s'₀ = s'₁ = 0`, paired with a
distinguisher checking `v.c'₀ = 1`. -/
@[expose] noncomputable def challengeBitAdversary
    (G : ℕ → Type) (q : ℕ → ℕ) [∀ n, Zero (G n)] :
    BlindnessAdversary (fun _ => Unit) (fun _ => Unit) G q where
  signer _ :=
    { commit := PMF.pure ⟨(), 0, 0⟩
      respond _ _ _ := PMF.pure ⟨(), 0, 0⟩ }
  distinguisher _ v := PMF.pure (decide (v.c'₀ = 1))

/-- **Unified exact `= 1` projection break of `g ≠ 0` and `Fintype.card G = q`**: whenever at some
`n₀` an additive homomorphism `proj : G n₀ →+ ZMod (q n₀)` annihilates `g n₀` (`proj (g n₀) = 0`)
and maps `pk n₀` to `1` (`proj (pk n₀) = 1`), `cancelChallengeHash proj (m₁ n₀)` forces `v.c'₀` in
`challengeBitAdversary` to equal `0` (`b = false`) vs `1` (`b = true`), yielding exact advantage `1`
whenever `(1 : ZMod (q n₀)) ≠ 0`. Callers derive `¬ Game.IndistinguishableWithin ...` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_blindness_eq_one_of_proj
    {G : ℕ → Type} {M : ℕ → Type*} {q : ℕ → ℕ}
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)]
    (g pk : ∀ n, G n) (H : ∀ n, G n → M n → ZMod (q n)) (m₀ m₁ : ∀ n, M n)
    (n₀ : ℕ) [DecidableEq (M n₀)] (proj : G n₀ →+ ZMod (q n₀))
    (hH : H n₀ = cancelChallengeHash proj (m₁ n₀))
    (hmsg : m₀ n₀ ≠ m₁ n₀) (hne1 : (1 : ZMod (q n₀)) ≠ 0)
    (hpg : proj (g n₀) = 0) (hppk : proj (pk n₀) = 1) :
    Game.advantage
      (blindnessExp g H pk m₀ m₁ false (challengeBitAdversary G q) n₀)
      (blindnessExp g H pk m₀ m₁ true (challengeBitAdversary G q) n₀) = 1 := by
  have hsmul_g (α : ZMod (q n₀)) : proj (α • g n₀) = 0 := by
    rw [← ZMod.natCast_zmod_val α, Nat.cast_smul_eq_nsmul, map_nsmul, hpg, smul_zero]
  have hsmul_pk (β : ZMod (q n₀)) : proj (β • pk n₀) = β := by
    rw [← ZMod.natCast_zmod_val β, Nat.cast_smul_eq_nsmul, map_nsmul, hppk, nsmul_eq_mul,
      mul_one, ZMod.natCast_zmod_val]
  refine Game.advantage_eq_one_of_support Bool.false_ne_true ?_ ?_ <;>
    simp [blindnessExp, blindnessGame, blindnessView, challengeBitAdversary, blindChallenge, hH,
      cancelChallengeHash, blindNonce, hmsg, hsmul_g, hsmul_pk, hne1.symm]

end Cslib.Crypto.Protocols.BlindSchnorr
