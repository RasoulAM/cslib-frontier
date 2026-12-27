/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ElGamalMixnet
import CslibFrontier.Crypto.Game.AttackReplay
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete and Query-Bounded Privacy of ElGamal Re-Encryption Mix-Nets

This module wraps the exact re-encryption and mix-shuffle distribution identities of
`CslibFrontier/Crypto/Protocols/ElGamalMixnet.lean` in resource-indexed concrete games
(`Game.IndistinguishableWithin`), adaptive oracle unlinkability (`shuffleOracleGame`), and
non-vacuity refutations under degenerate generators `g = 0` or mismatched plaintexts.

## Model and scope

* All security bounds are **exact and information-theoretic** (`ε = 0` everywhere, holding against
  unbounded distinguishers that even know the secret key `sk`).
* The hiding results require surjectivity of scalar multiplication `c ↦ c • g n` (true in every
  prime-order cyclic group with `g n ≠ 0`); a degenerate generator `g n = 0` breaks privacy
  completely (`advantage = 1`).
* Adaptive oracle games check validity of each `(cts₀, cts₁)` pair cleanly in both worlds (falling
  back deterministically to `cts₀` when a query is malformed), isolating genuine challenge queries.

## Main definitions

* `Cslib.Crypto.Protocols.ElGamalMixnet.reEncGame`: single-ciphertext re-encryption privacy game.
* `Cslib.Crypto.Protocols.ElGamalMixnet.ShufflePairQuery`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.TaggedShuffleQuery`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleChallengeOracle`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleOracleGame`: adaptive variable-batch mix-shuffle
  query structures, stateless challenge oracle, and adaptive unlinkability experiment.

## Main results

* `Cslib.Crypto.Protocols.ElGamalMixnet.reEnc_indistinguishableWithin`: game-level exact `0`-error
  packaging of `reEncDist_eq_of_dec_eq` for ciphertexts with equal decryption.
* `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleOracleGame_eq`: exact `false = true` experiment
  equality under surjective scalar multiplication.
* `Cslib.Crypto.Protocols.ElGamalMixnet.shuffleOracle_indistinguishableWithin`: exact `0`-advantage
  adaptive mix-shuffle unlinkability over arbitrary adversary predicates `Within`.
* `Cslib.Crypto.Protocols.ElGamalMixnet.advantage_reEncGame_zeroGen`,
  `Cslib.Crypto.Protocols.ElGamalMixnet.advantage_reEncGame_ne_dec`: exact `advantage = 1`
  non-vacuity witnesses showing surjectivity (`g ≠ 0`) and equal plaintext decryption cannot be
  dropped.
-/

public section

namespace Cslib.Crypto.Protocols.ElGamalMixnet

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Single-shot re-encryption privacy -/

section SingleShot

/-- Single-ciphertext re-encryption experiment outputting the distinguisher bit on `reEncDist`. -/
@[expose] noncomputable def reEncGame (q : ℕ → ℕ) (G : ℕ → Type*) (g pk : ∀ n, G n)
    (ct : ∀ n, Ciphertext (G n)) [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)] {Adversary : Type*}
    (D : Adversary → ∀ n, Ciphertext (G n) → Game) (A : Adversary) (n : ℕ) : Game :=
  (reEncDist (q n) (g n) (pk n) (ct n)).bind (D A n)

/-- **Concrete `0`-advantage re-encryption privacy**: whenever `c ↦ c • g n` is surjective and
`dec (sk n) (ct₀ n) = dec (sk n) (ct₁ n)`, re-encryptions under `pk n = sk n • g n` are
identically distributed (`advantage = 0`) for any adversary class `Within`. -/
theorem reEnc_indistinguishableWithin (q : ℕ → ℕ) (G : ℕ → Type*) (g : ∀ n, G n)
    (sk : ∀ n, ZMod (q n)) (ct₀ ct₁ : ∀ n, Ciphertext (G n)) [∀ n, NeZero (q n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    (hg : ∀ n, Function.Surjective fun c : ZMod (q n) => c • g n)
    (hdec : ∀ n, dec (sk n) (ct₀ n) = dec (sk n) (ct₁ n))
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ n, Ciphertext (G n) → Game) :
    Game.IndistinguishableWithin
      (reEncGame q G g (fun n => sk n • g n) ct₀ D)
      (reEncGame q G g (fun n => sk n • g n) ct₁ D) Within (fun _ _ => 0) := by
  intro n _ A _
  rw [reEncGame, reEncGame, reEncDist_eq_of_dec_eq (hg n) (sk n) (hdec n), Game.advantage_self]

end SingleShot

/-! ### Adaptive mix-shuffle unlinkability -/

section AdaptiveShuffle

/-- Query type for adaptive mix-shuffle unlinkability: batch `size` plus candidate pair
`(cts₀, cts₁)`. -/
structure ShufflePairQuery (G : Type) where
  /-- Number of ciphertexts in each candidate batch. -/
  size : ℕ
  /-- Left candidate ciphertext batch. -/
  cts₀ : Fin size → Ciphertext G
  /-- Right candidate ciphertext batch. -/
  cts₁ : Fin size → Ciphertext G

/-- Security-parameter-tagged mix-shuffle query pairing `param` with `query`. -/
structure TaggedShuffleQuery (G : ℕ → Type) where
  /-- Target security parameter index. -/
  param : ℕ
  /-- Candidate batch pair at security parameter `param`. -/
  query : ShufflePairQuery (G param)

/-- Stateless adaptive challenge oracle for mix-shuffling: when `cts₀` and `cts₁` have equal
multisets of decryptions up to a permutation `σ` under `sk`, samples a uniform mix shuffle of
`cts_b`; on any unmatched query returns `cts₀` deterministically in both worlds. -/
@[expose] noncomputable def shuffleChallengeOracle {q : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (sk : ZMod q) (b : Bool) (req : ShufflePairQuery G) :
    PMF (Fin req.size → Ciphertext G) :=
  open scoped Classical in
  if ∃ σ : Equiv.Perm (Fin req.size), ∀ i, dec sk (req.cts₀ i) = dec sk (req.cts₁ (σ i)) then
    shuffleDist q g (sk • g) (if b then req.cts₁ else req.cts₀)
  else
    PMF.pure req.cts₀

/-- Adaptive mix-shuffle experiment running an oracle distinguisher against
`shuffleChallengeOracle`, routing each query to `req.param` without requiring `req.param = n`
(allowing cross-parameter adaptive oracle queries). -/
@[expose] noncomputable def shuffleOracleGame (q : ℕ → ℕ) (G : ℕ → Type) (g : ∀ n, G n)
    (sk : ∀ n, ZMod (q n)) (b : Bool) [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)]
    (D : ℕ → List Bool → ProbOracleComp (fun req : TaggedShuffleQuery G =>
      Fin req.query.size → Ciphertext (G req.param)) Bool) (n : ℕ) : Game :=
  OracleComp.evalWith
    (OracleComp.sumHandler ProbComp.unifOracle
      fun req : TaggedShuffleQuery G =>
        shuffleChallengeOracle (q := q req.param) (g req.param) (sk req.param) b req.query)
    (D n [])

/-- Helper proving pointwise equality of `shuffleChallengeOracle` left and right distributions. -/
private theorem shuffleChallengeOracle_eq {q : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] {g : G} (hg : Function.Surjective fun c : ZMod q => c • g)
    (sk : ZMod q) (req : ShufflePairQuery G) :
    shuffleChallengeOracle (q := q) g sk false req =
      shuffleChallengeOracle (q := q) g sk true req := by
  classical
  simp only [shuffleChallengeOracle, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := h
    exact shuffleDist_eq_of_perm hg sk σ hσ
  · rfl

/-- Exact equality between `shuffleOracleGame` left (`b = false`) and right (`b = true`) games
whenever `c ↦ c • g n` is surjective. -/
theorem shuffleOracleGame_eq (q : ℕ → ℕ) (G : ℕ → Type) (g : ∀ n, G n)
    (sk : ∀ n, ZMod (q n)) [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)]
    (hg : ∀ n, Function.Surjective fun c : ZMod (q n) => c • g n)
    (D : ℕ → List Bool → ProbOracleComp (fun req : TaggedShuffleQuery G =>
      Fin req.query.size → Ciphertext (G req.param)) Bool) (n : ℕ) :
    shuffleOracleGame q G g sk false D n = shuffleOracleGame q G g sk true D n := by
  rw [shuffleOracleGame, shuffleOracleGame]
  have horac :
      (fun req : TaggedShuffleQuery G =>
        shuffleChallengeOracle (q := q req.param) (g req.param) (sk req.param) false req.query) =
        fun req : TaggedShuffleQuery G =>
          shuffleChallengeOracle (q := q req.param) (g req.param) (sk req.param) true req.query :=
    funext fun req => shuffleChallengeOracle_eq (hg req.param) (sk req.param) req.query
  rw [horac]

/-- **Concrete `0`-advantage adaptive mix-shuffle unlinkability**: whenever `c ↦ c • g n` is
surjective, NO distinguisher in any class `Within` (for any query count or computational power,
even knowing `sk`) can distinguish `b = false` from `b = true` (`advantage = 0`). -/
theorem shuffleOracle_indistinguishableWithin (q : ℕ → ℕ) (G : ℕ → Type) (g : ∀ n, G n)
    (sk : ∀ n, ZMod (q n)) [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)]
    [∀ n, Module (ZMod (q n)) (G n)]
    (hg : ∀ n, Function.Surjective fun c : ZMod (q n) => c • g n)
    {Resource : Type*} (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (fun req : TaggedShuffleQuery G =>
        Fin req.query.size → Ciphertext (G req.param)) Bool) → Prop) :
    Game.IndistinguishableWithin
      (shuffleOracleGame q G g sk false) (shuffleOracleGame q G g sk true)
      Within (fun _ _ => 0) := by
  intro n _ D _
  rw [shuffleOracleGame_eq q G g sk hg D n, Game.advantage_self]

end AdaptiveShuffle

/-! ### Non-vacuity boundary refutations (`Game.advantage = 1`) -/

section NonVacuity

/-- **Surjectivity necessity witness (`g = 0`):** when `g n = 0` and `pk = sk n • g n = 0`,
`reEnc 0 0 r ct = ct` deterministically. Two distinct ciphertexts `⟨0, 0⟩` and `⟨g₁ n, 0⟩`
(`g₁ n ≠ 0`) both decrypt to `0` under `sk = 0`, yet equality testing distinguishes `reEncGame`
with exact advantage `1`, refuting `Game.IndistinguishableWithin` for any `(Within, ε)` with
`ε n r < 1` via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_reEncGame_zeroGen (q : ℕ → ℕ) (G : ℕ → Type*) (g₁ : ∀ n, G n)
    [∀ n, NeZero (q n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] {n : ℕ} (hg₁ : g₁ n ≠ 0) :
    Game.advantage
      (reEncGame q G (fun _ => 0) (fun _ => 0) (fun _ => ⟨0, 0⟩)
        (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))) () n)
      (reEncGame q G (fun _ => 0) (fun _ => 0) (fun k => ⟨g₁ k, 0⟩)
        (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))) () n) = 1 := by
  have hre (ct : Ciphertext (G n)) (r : ZMod (q n)) : reEnc (0 : G n) 0 r ct = ct := by
    have hz : (⟨r • (0 : G n), r • (0 : G n) + (0 : G n)⟩ : Ciphertext (G n)) = 0 := by
      simp only [smul_zero, add_zero]
      rfl
    exact (congrArg (ct + ·) hz).trans (add_zero ct)
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [reEncGame, reEncDist]
    simp [hre]
  · supp_cases hb [reEncGame, reEncDist]
    simp [hre, hg₁]

/-- **Equal-plaintext necessity witness (`dec sk ct₀ ≠ dec sk ct₁`):** decrypting with `sk`
distinguishes re-encryptions of ciphertexts with unequal plaintexts with exact advantage `1`,
refuting `Game.IndistinguishableWithin` for any `(Within, ε)` with `ε n r < 1` via
`Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_reEncGame_ne_dec (q : ℕ → ℕ) (G : ℕ → Type*) (g : ∀ n, G n)
    (sk : ∀ n, ZMod (q n)) (ct₀ ct₁ : ∀ n, Ciphertext (G n)) [∀ n, NeZero (q n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    {n : ℕ} (hne : dec (sk n) (ct₀ n) ≠ dec (sk n) (ct₁ n)) :
    Game.advantage
      (reEncGame q G g (fun k => sk k • g k) ct₀
        (fun (_ : Unit) k ct => PMF.pure (decide (dec (sk k) ct = dec (sk k) (ct₀ k)))) () n)
      (reEncGame q G g (fun k => sk k • g k) ct₁
        (fun (_ : Unit) k ct => PMF.pure (decide (dec (sk k) ct = dec (sk k) (ct₀ k)))) () n) =
      1 := by
  refine Game.advantage_eq_one_of_support Bool.false_ne_true.symm (fun b hb => ?_) fun b hb => ?_
  · supp_cases hb [reEncGame, reEncDist]
    simp [dec_reEnc]
  · supp_cases hb [reEncGame, reEncDist]
    simp [dec_reEnc, hne.symm]

end NonVacuity

end Cslib.Crypto.Protocols.ElGamalMixnet
