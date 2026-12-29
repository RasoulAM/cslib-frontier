/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
import CslibFrontier.Tactic.PRHL

/-!
# Trapdoor Chameleon Hash Functions and Discrete-Log Instantiation

This module formalizes the algebraic and exact-`PMF` core of trapdoor chameleon hash functions
following Krawczyk and Rabin (NDSS 2000), together with their discrete-logarithm instantiation over
any `PrimeOrderGroupFamily`. The interface models deterministic trapdoor collision finders whose
rewrites compose as a groupoid (`forge_self`, `forge_comp`), which is narrower than general
randomized chameleon hashes.

1. **Generic `ChameleonHash` interface (`ChameleonHash`, `ChameleonHash.forgeEquiv`):**
   A keyed deterministic hash `hash : Key → Msg → Rand → Out` paired with a deterministic trapdoor
   collision algorithm `forge : Trapdoor → Msg → Rand → Msg → Rand` and key validity relation
   `ValidKey`. Since `forge` is the identity on equal messages (`forge_self`) and composes across
   rewrites (`forge_comp`), fixing `(pk, sk)` (`ValidKey pk sk`) and `(m, m')` makes
   `r ↦ forge sk m r m'` an equivalence `Rand ≃ Rand` (`ChameleonHash.forgeEquiv`).
   - **Exact trapdoor indistinguishability (`ChameleonHash.eval_forge_pair_eq`):** for uniform
     `r : Rand`, the forged pair `(hash pk m r, forge sk m r m')` has the exact same `PMF` as
     `(hash pk m' r', r')`.
2. **Discrete-log instantiation (`dlChameleonForge`, `dlChameleonHash`):**
   Over any `F : PrimeOrderGroupFamily` and group description `d : F.Desc`, instantiates
   `ChameleonHash` reusing `F.pedersenCommit d` (`m • g + r • pk`) directly without duplicating
   commitment arithmetic, with trapdoor `sk : ZMod (F.order d)` (`ValidKey pk sk` requiring `sk ≠ 0`
   and `sk • g = pk`) and `dlChameleonForge (F.order d) sk m r m' = r + (m - m') * sk⁻¹`.
   - **Uniqueness (`dlChameleonForge_unique`):** for any `ValidKey pk sk`, `dlChameleonForge` is the
     unique randomness colliding `m'` with `(m, r)`.

## Main definitions

* `Cslib.Crypto.ChameleonHash`: keyed trapdoor chameleon hash interface (`hash`, `forge`,
  `ValidKey`, groupoid laws `forge_self` / `forge_comp`).
* `Cslib.Crypto.ChameleonHash.forgeEquiv`: randomness bijection `Rand ≃ Rand` for fixed valid
  `(pk, sk)` and message pair `(m, m')`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonForge`: discrete-log trapdoor collision formula
  `r + (m - m') * sk⁻¹`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonHash`: Krawczyk–Rabin `ChameleonHash`
  instantiation over `PrimeOrderGroupFamily` via `pedersenCommit`.

## Main results

* `Cslib.Crypto.ChameleonHash.eval_forge_pair_eq`: exact `PMF` trapdoor indistinguishability of
  `(hash pk m r, forge sk m r m')` under uniform `r`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dlChameleonForge_unique`: uniqueness of the colliding
  randomness computed by `dlChameleonForge`.

## Scope

This module models algebraic and `PMF` properties of Krawczyk–Rabin chameleon hashes over
prime-order groups, directly reusing `F.pedersenCommit` from
`CslibFrontier.Crypto.Computational.PedersenCommitment` ([Pedersen1991], Section 3;
[BonehShoup2023], Section 10.6.1). Collision-to-discrete-log extraction is that module's
`F.inv_mul_eq_of_pedersenCommit_eq`. Concrete ideal-sampling reductions live in
`CslibFrontier.Crypto.Primitives.ChameleonHashConcrete`, fair-coin key generation and computational
collision resistance live in `CslibFrontier.Crypto.Primitives.ChameleonHash.ProbComp`, and the
online–offline / chameleon signature consumer lives in
`CslibFrontier.Crypto.Primitives.ChameleonSignature`.

## References

* H. Krawczyk, T. Rabin, *Chameleon Hashing and Signatures*, NDSS 2000.
* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.6.1.
-/

@[expose] public section

namespace Cslib.Crypto

open Cslib.Probability

/-! ### 1. Generic trapdoor chameleon hash interface -/

/-- Generic trapdoor chameleon hash function with deterministic evaluation `hash`, deterministic
trapdoor collision finder `forge`, and key-trapdoor validity relation `ValidKey`. The rewrites
`forge sk m r m'` are required to compose as a groupoid (`forge_self`, `forge_comp`), which is
narrower than general randomized chameleon hashes. -/
structure ChameleonHash (Key Trapdoor Msg Rand Out : Type*) where
  /-- Deterministic chameleon hash evaluation `H(pk, m, r)`. -/
  hash : Key → Msg → Rand → Out
  /-- Trapdoor collision finder `Forge(sk, m, r, m')` producing `r'`. -/
  forge : Trapdoor → Msg → Rand → Msg → Rand
  /-- Consistency condition relating public evaluation key `pk` and trapdoor `sk`. -/
  ValidKey : Key → Trapdoor → Prop
  /-- Forged randomness `r' = forge sk m r m'` satisfies `hash pk m' r' = hash pk m r`. -/
  hash_forge : ∀ {pk sk}, ValidKey pk sk → ∀ m r m',
    hash pk m' (forge sk m r m') = hash pk m r
  /-- Forging to the same message acts as the identity on randomness. -/
  forge_self : ∀ {pk sk}, ValidKey pk sk → ∀ m r,
    forge sk m r m = r
  /-- Rewriting `(m, r) → m' → m''` via `forge` equals rewriting directly `(m, r) → m''`. -/
  forge_comp : ∀ {pk sk}, ValidKey pk sk → ∀ m r m' m'',
    forge sk m' (forge sk m r m') m'' = forge sk m r m''

namespace ChameleonHash

/-- Under a valid key-trapdoor pair `(pk, sk)`, mapping `r ↦ ch.forge sk m r m'` is a bijection on
`Rand` with inverse `r' ↦ ch.forge sk m' r' m`. -/
def forgeEquiv {Key Trapdoor Msg Rand Out : Type*}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk) (m m' : Msg) : Rand ≃ Rand where
  toFun r := ch.forge sk m r m'
  invFun r' := ch.forge sk m' r' m
  left_inv r := (ch.forge_comp hkey m r m' m).trans (ch.forge_self hkey m r)
  right_inv r' := (ch.forge_comp hkey m' r' m m').trans (ch.forge_self hkey m' r')

/-- **Exact trapdoor indistinguishability**: for a valid `(pk, sk)` and any messages `m, m'`, the
joint `(digest, forged randomness)` distribution under uniform `r` equals the fresh
`(digest', fresh randomness')` distribution under uniform `r'`. -/
theorem eval_forge_pair_eq {Key Trapdoor Msg Rand Out : Type*}
    (ch : ChameleonHash Key Trapdoor Msg Rand Out)
    [Fintype Rand] [Nonempty Rand]
    {pk : Key} {sk : Trapdoor} (hkey : ch.ValidKey pk sk) (m m' : Msg) :
    (PMF.uniformOfFintype Rand).map (fun r => (ch.hash pk m r, ch.forge sk m r m')) =
      (PMF.uniformOfFintype Rand).map (fun r' => (ch.hash pk m' r', r')) := by
  rw [← Game.PRHL.coupled_eq_iff]
  rhl_rnd using ch.forgeEquiv hkey m m' with r
  rhl_pure
  exact Prod.ext (ch.hash_forge hkey m r m').symm rfl

end ChameleonHash

/-! ### 2. Discrete-log Krawczyk–Rabin chameleon hash over `PrimeOrderGroupFamily` -/

namespace PrimeOrderGroupFamily

/-- Discrete-log trapdoor collision formula `r' = r + (m - m') * sk⁻¹` modulo `q`. -/
def dlChameleonForge (q : ℕ) (sk m r m' : ZMod q) : ZMod q :=
  r + (m - m') * sk⁻¹

/-- Discrete-log chameleon hash over a `PrimeOrderGroupFamily` `F` at group `d : F.Desc`,
reusing `F.pedersenCommit d` (`m • g + r • pk`) directly. -/
def dlChameleonHash (F : PrimeOrderGroupFamily) (d : F.Desc) :
    ChameleonHash (F.Carrier d) (ZMod (F.order d)) (ZMod (F.order d))
      (ZMod (F.order d)) (F.Carrier d) where
  hash := F.pedersenCommit d
  forge := dlChameleonForge (F.order d)
  ValidKey pk sk := sk ≠ 0 ∧ sk • F.generator d = pk
  hash_forge := by
    intro pk sk hkey m r m'
    rcases hkey with ⟨hsk, hpk⟩
    subst hpk
    rw [F.pedersenCommit_smul_generator, F.pedersenCommit_smul_generator, dlChameleonForge]
    have hmul : (m' + (r + (m - m') * sk⁻¹) * sk) = m + r * sk := by
      calc m' + (r + (m - m') * sk⁻¹) * sk
          = m' + r * sk + (m - m') * (sk⁻¹ * sk) := by ring
        _ = m' + r * sk + (m - m') * 1 := by rw [inv_mul_cancel₀ hsk]
        _ = m + r * sk := by ring
    rw [hmul]
  forge_self := by
    intro _ _ _ m r
    simp [dlChameleonForge]
  forge_comp := by
    intro _ _ _ m r m' m''
    simp only [dlChameleonForge]
    ring

/-- **Uniqueness of forged randomness**: under a valid key-trapdoor pair `pk = sk • g` (`sk ≠ 0`),
`dlChameleonForge` is the unique randomness colliding `m'` with `(m, r)`. -/
theorem dlChameleonForge_unique (F : PrimeOrderGroupFamily) (d : F.Desc)
    {pk : F.Carrier d} {sk : ZMod (F.order d)}
    (hkey : (F.dlChameleonHash d).ValidKey pk sk)
    {m r m' r' : ZMod (F.order d)}
    (heq : (F.dlChameleonHash d).hash pk m' r' = (F.dlChameleonHash d).hash pk m r) :
    r' = dlChameleonForge (F.order d) sk m r m' := by
  rcases hkey with ⟨hsk, rfl⟩
  have hmod := (F.pedersenCommit_smul_generator_eq_iff d sk m' r' m r).mp heq
  have hdiff : (r' - r) * sk = m - m' := eq_sub_of_add_eq <| by
    rw [sub_mul, sub_add_eq_add_sub, add_comm, hmod, add_sub_cancel_right]
  rw [dlChameleonForge, ← hdiff, mul_assoc, mul_inv_cancel₀ hsk, mul_one, add_sub_cancel]

end PrimeOrderGroupFamily

end Cslib.Crypto
