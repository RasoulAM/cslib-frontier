/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# BBS04 Short Group Signatures (Algebraic & Exact-`PMF` Core)

Formalizes the fixed-group algebraic and exact-`PMF` core of the group signature construction,
Protocol 1 Sigma-protocol algebra and fixed-ciphertext special HVZK/extraction steps, deterministic
signing/verification/opening algorithms, correctness, opening consistency under rewinding, and
member revocation update after Boneh, Boyen, and Shacham [BonehBoyenShacham2004] (CRYPTO 2004,
LNCS 3152, pp. 41–55; section, equation, lemma, and page locators below follow the authors' full
version `groupsigs.pdf`, 19 pp., as background correspondence; unregistered in
`CslibFrontierResults/`).

Groups `G₁`, `G₂`, `GT` are written additively as `ZMod q`-modules equipped with a `ZMod q`-bilinear
pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` (matching `Cslib.Crypto.PairingGroupFamily` and
`Cslib.Crypto.BBSPlusSig`). In additive notation:
* `gpk = (g₁, g₂, h, u, v, w)` (together with `pair`) has `ξ₁ • u = h`, `ξ₂ • v = h`,
  `w = γ • g₂` (`γ ≠ 0`), non-degenerate base pairing `pair g₁ g₂ ≠ 0`, and nonzero Linear
  encryption bases `h, u, v ∈ G₁ \ {0}` (`ξ₁, ξ₂ ∈ (ZMod q)ˣ`; in full BBS04, sampling `(ξ₁, ξ₂)`
  independently and uniformly from `(ZMod q)ˣ × (ZMod q)ˣ` hides `(ξ₁, ξ₂)` under Decision Linear).
* Member `i` holds an SDH pair `gsk[i] = (Aᵢ, xᵢ)` with pairwise distinct nonzero `xᵢ ≠ 0`,
  `γ + xᵢ ≠ 0`, and `Aᵢ = (γ + xᵢ)⁻¹ • g₁ ≠ 0`, satisfying `pair Aᵢ (w + xᵢ • g₂) = pair g₁ g₂`.
* A Linear encryption of `A` with randomness `(α, β)` is `(T₁, T₂, T₃) = (α • u, β • v,
  A + (α + β) • h)` (sampled uniformly over `(α, β) ∈ ZMod q × ZMod q` in `signDist`), decrypted by
  the group manager via `T₃ - (ξ₁ • T₁ + ξ₂ • T₂)`.
* For fixed `ct = (T₁, T₂, T₃)`, the five verification equations (4)–(8) of Protocol 1 (§4,
  pp. 4–5) form a single `ZMod q`-linear map `sdhLinearMap gpk ct` from `Fin 5 → ZMod q`
  (witness `(α, β, x, δ₁, δ₂)`) to `(Fin 4 → G₁) × GT` (commitments `(![R₁, R₂, R₄, R₅], R₃)`),
  instantiating `Cslib.Crypto.Protocols.SigmaProtocol.linear` directly.

## Overview

1. **Key generation and SDH relation (§3.1, §5, pp. 3, 7):** `GroupPublicKey`,
   `ManagerSecretKey`, `MemberSecretKey`, `KeyBundle`, `mkGroupPublicKey`, `mkMemberKey`,
   `keyGenVal`, `ValidManagerKey`, `IsSDHPair`, manager-key validity, SDH validity, uniqueness
   of `A` under left non-degeneracy (`eq_mkMemberKey_of_isSDHPair`), the `γ + x = 0` impossibility
   boundary (`not_isSDHPair_of_add_eq_zero`), and distinctness of user certificates `Aᵢ ≠ Aⱼ` for
   distinct `xᵢ ≠ xⱼ` (`injective_memberKey_A`).
2. **Linear encryption and exact opening recovery (§3.2.1, §5, pp. 4, 8):** `LinearCiphertext`,
   `linEncrypt`, `linDecrypt`, exact decryption (`linDecrypt_linEncrypt`), decryption from
   arbitrary `(α, β)` witnesses (`linDecrypt_eq_of_eq_smul`), and uniformity of `T₃` for a
   uniformly sampled plaintext `A` (`map_linEncrypt_uniform`).
3. **Protocol 1 Sigma-protocol core for SDH pairs (after §4, Equations (1)–(8), Lemmas 4.2–4.4,
   pp. 4–6; unregistered):**
   `SDHCommit`, `Protocol1Transcript`, `ExtractedSDH`, `sdhLinearMap`, `sdhTarget`,
   `proverWitness`, `protocol1Sigma` (via `SigmaProtocol.linear`), `protocol1Simulate`,
   `protocol1FullSimDist`, `protocol1ExtractSDH`, fixed-group completeness
   (`protocol1Sigma_complete`), pre-specified-`(T₁, T₂, T₃)` special HVZK
   (`protocol1Sigma_specialHVZK`), full simulator support acceptance and random-triple translation
   equivalence (`accepts_of_mem_support_protocol1FullSimDist`,
   `protocol1FullSimDist_eq_randomTriple`; computational DLIN hop of Lemma 4.3 / Theorem 4.1 not
   proved), and special-soundness SDH witness extraction with exact opening consistency
   (`protocol1Sigma_specialSoundness`).
4. **Compact group signatures, verification, opening, and correctness (after §5, Equations (9)–(11),
   Theorem 5.1, pp. 7–9; unregistered):** `GroupSignature`, `rederiveCommit`, `signWithCoins`,
   `verify`, `verifyBool`, `openSig`, `openMemberIdx`, `signDist`, verification completeness
   (`verify_signWithCoins`), opening correctness (`openSig_signWithCoins`,
   `openMemberIdx_signWithCoins`), support validity (`verify_of_mem_support_signDist`,
   `openSig_of_mem_support_signDist`), and rewinding-based opening consistency
   (`openSig_eq_extracted_of_fork`).
5. **Member revocation key update (§6, p. 13):** `ValidRevocationToken`, `revokeGroupPublicKey`,
   and `revokeMemberKey`, validating pairing consistency and updated non-degeneracy (rejecting
   forged tokens such as `x₁⁻¹ • g₂` that collapse `ŵ` to `0`) while preserving `ŵ = γ • ĝ₂` and
   `IsSDHPair` for every unrevoked member `x ≠ x₁` (`revoke_isSDHPair`).

## Scope

* This module is Layer 1 (algebraic and exact-`PMF` core in fixed additive `ZMod q`-modules)
  toward [BonehBoyenShacham2004] and is **unregistered in `CslibFrontierResults/`** (section,
  equation, lemma, and theorem numbers from `groupsigs.pdf` are background correspondence only; no
  cited BBS04 endpoint is registered here).
* **Protocol 1 zero knowledge (Theorem 4.1 and Lemma 4.3's DLIN hop) is not proved here:** no real
  full-transcript `PMF` or computational Decision Linear (DLIN) indistinguishability hop relating
  `protocol1FullSimDist` to a real Protocol 1 transcript for a fixed member certificate `sk.A` is
  formalized in this module. Only the pre-specified-ciphertext Sigma-protocol special HVZK step
  (`protocol1Sigma_specialHVZK`), simulator support acceptance
  (`accepts_of_mem_support_protocol1FullSimDist`), and the uniform-plaintext translation identity
  (`protocol1FullSimDist_eq_randomTriple`) are proved here (see `Cslib.Crypto.LinearEncryption` for
  the separate DLIN IND-CPA formalization of Linear encryption).
* Random-oracle CPA-full-anonymity reduction to DLIN/Linear Encryption (Theorem 5.2, p. 9),
  random-oracle full-traceability reduction to `q`-SDH via forking (Theorem 5.3, pp. 10–12),
  generic bilinear group lower bounds (§8, pp. 14–16), and asymptotic PPT uniformity are outside
  the scope of this module and deferred to Layer 2.
* `verify` and `signWithCoins` are parameterized by an explicit hash function
  `H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q` (matching Equations (9)–(11), p. 7)
  rather than an interactive `OracleComp` random oracle.
* `protocol1Sigma_specialSoundness` requires `gpk.u ≠ 0` and `gpk.v ≠ 0` (matching §4 p. 4 and
  §5 p. 7 where `h ∈ G₁ \ {0}` and `ξ₁, ξ₂ ∈ Z_q^*`); without `u ≠ 0`, `δ₁` is unconstrained in
  Equation (7) and can forge Equation (6) without an SDH witness.

## Main definitions

* `Cslib.Crypto.Protocols.BBS04GroupSig.GroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ManagerSecretKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.MemberSecretKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.KeyBundle`: BBS04 group public key `(g₁, g₂, h, u, v, w)`
  with pairing `pair`, manager tracing key, member SDH key, and key-generation bundle.
* `Cslib.Crypto.Protocols.BBS04GroupSig.mkGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkMemberKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.keyGenVal`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ValidManagerKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.IsSDHPair`: validated `Option`-returning key generation and
  SDH/manager non-degeneracy predicates.
* `Cslib.Crypto.Protocols.BBS04GroupSig.LinearCiphertext`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linEncrypt`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt`: Linear encryption and manager opening core.
* `Cslib.Crypto.Protocols.BBS04GroupSig.SDHCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkSDHCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkSDHVec`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.Protocol1Transcript`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ExtractedSDH`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhLinearMap`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhTarget`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.proverWitness`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhKeyOfLinearPreimage`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Simulate`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1FullSimDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1ExtractSDH`: Protocol 1 Sigma-protocol,
  simulators, and SDH witness extractor.
* `Cslib.Crypto.Protocols.BBS04GroupSig.GroupSignature`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.rederiveCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verifyBool`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openMemberIdx`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signDist`: compact group signatures, non-degenerate pairing
  verification, uniform signing distribution, and opening.
* `Cslib.Crypto.Protocols.BBS04GroupSig.ValidRevocationToken`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeMemberKey`: Section 6 revocation token pairing
  validation and `Option`-returning key updates (rejecting invalid revocation tokens and the
  revoked member's own key).

## Main results

* `Cslib.Crypto.Protocols.BBS04GroupSig.scalars_ne_zero_of_validManagerKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.validManagerKey_mkGroupPublicKey_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.validManagerKey_mkGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.keyGenVal_eq_some_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.keyGenVal_sound`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.pair_w_ne_zero_of_keyGenVal`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.isSDHPair_mkMemberKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.eq_mkMemberKey_of_isSDHPair`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.not_isSDHPair_of_add_eq_zero`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.injective_memberKey_A`: manager-key scalar non-degeneracy,
  validated key-generation soundness, uniqueness, sharpness, and member-certificate injectivity.
* `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt_linEncrypt`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt_eq_of_eq_smul`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.map_linEncrypt_uniform`: Linear encryption recovery and
  uniformity of `T₃` for a uniformly sampled plaintext `A`.
* `Cslib.Crypto.Protocols.BBS04GroupSig.sdhLinearMap_proverWitness`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.isSDHPair_sdhKeyOfLinearPreimage`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_accepts_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_complete`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_specialHVZK`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1FullSimDist_eq_randomTriple`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.accepts_of_mem_support_protocol1FullSimDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_specialSoundness`: fixed-group Protocol 1
  completeness (after Lemma 4.2), pre-specified-ciphertext special HVZK and simulator translation
  steps toward Lemma 4.3 (DLIN indistinguishability hop from fixed `sk.A` and Theorem 4.1 not
  proved), and fixed-group SDH extraction with opening consistency (after Lemma 4.4); unregistered.
* `Cslib.Crypto.Protocols.BBS04GroupSig.rederiveCommit_eq_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verifyBool_eq_true_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.w_ne_zero_of_verify`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_of_mem_support_protocol1FullSimDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_signWithCoins_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openMemberIdx_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.map_T₃_signDist_eq`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openMemberIdx_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_eq_extracted_of_fork`: fixed-group signature
  verification/opening correctness, simulator verification alignment, watch-only `T₃` marginal
  invariance across `h`-cosets (after Theorem 5.1; unregistered), and rewinding opening soundness.
* `Cslib.Crypto.Protocols.BBS04GroupSig.revokeGroupPublicKey_eq_some_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeGroupPublicKey_eq_none_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeMemberKey_eq_none_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeGroupPublicKey_sound`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.validRevocationToken_of_smul`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.eq_smul_of_validRevocationToken`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revoke_rejects_zero_w_token`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revoke_isSDHPair`: Section 6 revocation validates the
  revocation token against `gpk`, uniquely pins honest tokens under non-degenerate pairings,
  rejects `ŵ = 0` tokens and the revoked member's key, and preserves manager-key validity,
  pairing non-degeneracy, and SDH validity for every unrevoked member.

## References

* [D. Boneh, X. Boyen, and H. Shacham, *Short Group Signatures*][BonehBoyenShacham2004],
  CRYPTO 2004, LNCS 3152, pp. 41–55 (full version `groupsigs.pdf`, Sections 3.1, 3.2.1, 4, 5, 6,
  pp. 3–13).
-/

public section

namespace Cslib.Crypto.Protocols.BBS04GroupSig

open Cslib.Probability Cslib.Crypto.Protocols

/-! ### 1. Group Public Key, Keys, and SDH Membership Relation -/

/-- BBS04 group public key `gpk = (g₁, g₂, h, u, v, w)` together with the `ZMod q`-bilinear
pairing `pair : G₁ →ₗ G₂ →ₗ GT` ([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
structure GroupPublicKey (G₁ G₂ GT : Type) (q : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator `g₁ ∈ G₁`. -/
  g₁ : G₁
  /-- Base generator `g₂ ∈ G₂`. -/
  g₂ : G₂
  /-- Linear encryption base `h ∈ G₁`. -/
  h : G₁
  /-- Linear encryption key `u ∈ G₁` satisfying `ξ₁ • u = h`. -/
  u : G₁
  /-- Linear encryption key `v ∈ G₁` satisfying `ξ₂ • v = h`. -/
  v : G₁
  /-- Issuer public key `w = γ • g₂ ∈ G₂`. -/
  w : G₂
  /-- Bilinear pairing `e : G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- Group manager tracing secret key `gmsk = (ξ₁, ξ₂)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[ext] structure ManagerSecretKey (q : ℕ) where
  /-- First Linear decryption exponent `ξ₁`. -/
  ξ₁ : ZMod q
  /-- Second Linear decryption exponent `ξ₂`. -/
  ξ₂ : ZMod q

/-- Group member signing key `gsk[i] = (A, x)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[ext] structure MemberSecretKey (G₁ : Type) (q : ℕ) where
  /-- SDH certificate `A = (γ + x)⁻¹ • g₁ ∈ G₁`. -/
  A : G₁
  /-- Member secret exponent `x ∈ ZMod q`. -/
  x : ZMod q
  deriving DecidableEq

/-- Complete output `(gpk, gmsk, gsk)` of `KeyGen(n)` ([BonehBoyenShacham2004], §5, p. 7). -/
structure KeyBundle (G₁ G₂ GT : Type) (q n : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Group public key. -/
  gpk : GroupPublicKey G₁ G₂ GT q
  /-- Group manager tracing key. -/
  gmsk : ManagerSecretKey q
  /-- Member signing keys indexed by `Fin n`. -/
  gsk : Fin n → MemberSecretKey G₁ q

section Algebra

variable {G₁ G₂ GT : Type} {q : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Construct `gpk = (g₁, g₂, h, ξ₁⁻¹ • h, ξ₂⁻¹ • h, γ • g₂)` with pairing `pair`
([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
@[expose] def mkGroupPublicKey (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) : GroupPublicKey G₁ G₂ GT q where
  g₁ := g₁
  g₂ := g₂
  h := h
  u := gmsk.ξ₁⁻¹ • h
  v := gmsk.ξ₂⁻¹ • h
  w := γ • g₂
  pair := pair

/-- Construct member SDH key `gsk = ((γ + x)⁻¹ • g₁, x)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[expose] def mkMemberKey (g₁ : G₁) (γ x : ZMod q) : MemberSecretKey G₁ q where
  A := (γ + x)⁻¹ • g₁
  x := x

/-- Manager-key consistency and non-degeneracy: `ξ₁ • u = h`, `ξ₂ • v = h`, and nonzero Linear
encryption bases `h ≠ 0`, `u ≠ 0`, `v ≠ 0` (matching `h ∈ G₁ \ {0}` and `ξ₁, ξ₂ ∈ (ZMod q)ˣ` in
[BonehBoyenShacham2004], §3.2.1, p. 4; §5 `KeyGen`, p. 7). Nonzero `h` prevents `T₃ = A` cleartext
collapse, nonzero `u, v` enforce Protocol 1 special-soundness binding, and independent uniform
`ξ₁, ξ₂ ∈ (ZMod q)ˣ` hide `(ξ₁, ξ₂)` computationally under Decision Linear. -/
@[expose] def ValidManagerKey (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q) :
    Prop :=
  gmsk.ξ₁ • gpk.u = gpk.h ∧ gmsk.ξ₂ • gpk.v = gpk.h ∧
    gpk.h ≠ 0 ∧ gpk.u ≠ 0 ∧ gpk.v ≠ 0

/-- Computable decidability of `ValidManagerKey` from decidable equality on `G₁`. -/
instance instDecidableValidManagerKey [DecidableEq G₁]
    (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q) :
    Decidable (ValidManagerKey gpk gmsk) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Deterministic BBS04 `KeyGen(n)` from chosen `(g₁, g₂, pair, h, gmsk, γ, xs)`
([BonehBoyenShacham2004], §5 `KeyGen`, p. 7), validating manager-key non-degeneracy
(`ValidManagerKey`), base-pairing non-degeneracy (`pair g₁ g₂ ≠ 0`), nonzero issuer secret
(`γ ≠ 0`), pairwise distinct member exponents (`Function.Injective xs`), and nonzero non-canceling
member exponents (`∀ i, xs i ≠ 0` and `∀ i, γ + xs i ≠ 0`). -/
@[expose] def keyGenVal [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) (xs : Fin n → ZMod q) :
    Option (KeyBundle G₁ G₂ GT q n) :=
  let gpk := mkGroupPublicKey g₁ g₂ pair h gmsk γ
  if ValidManagerKey gpk gmsk ∧ pair g₁ g₂ ≠ 0 ∧ γ ≠ 0 ∧
      (∀ i ∈ List.finRange n, ∀ j ∈ List.finRange n, xs i = xs j → i = j) ∧
      (∀ i ∈ List.finRange n, xs i ≠ 0 ∧ γ + xs i ≠ 0) then
    some
      { gpk := gpk
        gmsk := gmsk
        gsk := fun i => mkMemberKey g₁ γ (xs i) }
  else
    none

/-- Pairing SDH relation `e(A, w + x • g₂) = e(g₁, g₂)` ([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def IsSDHPair (gpk : GroupPublicKey G₁ G₂ GT q) (sk : MemberSecretKey G₁ q) : Prop :=
  gpk.pair sk.A (gpk.w + sk.x • gpk.g₂) = gpk.pair gpk.g₁ gpk.g₂

/-- Computable decidability of `IsSDHPair` from decidable equality on `GT`. -/
instance instDecidableIsSDHPair [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (sk : MemberSecretKey G₁ q) :
    Decidable (IsSDHPair gpk sk) :=
  inferInstanceAs (Decidable (_ = _))

/-- Any `(gpk, gmsk)` satisfying `ValidManagerKey gpk gmsk` has nonzero manager scalars
`ξ₁ ≠ 0` and `ξ₂ ≠ 0`. -/
theorem scalars_ne_zero_of_validManagerKey
    {gpk : GroupPublicKey G₁ G₂ GT q} {gmsk : ManagerSecretKey q}
    (hvalid : ValidManagerKey gpk gmsk) :
    gmsk.ξ₁ ≠ 0 ∧ gmsk.ξ₂ ≠ 0 :=
  ⟨fun h0 => hvalid.2.2.1 (by rw [← hvalid.1, h0, zero_smul]),
   fun h0 => hvalid.2.2.1 (by rw [← hvalid.2.1, h0, zero_smul])⟩

/-- Exact characterization of `ValidManagerKey` on `mkGroupPublicKey` for prime `q`: `h ≠ 0`,
`ξ₁ ≠ 0`, and `ξ₂ ≠ 0` ([BonehBoyenShacham2004], §3.2.1, p. 4; §5 `KeyGen`, p. 7). -/
theorem validManagerKey_mkGroupPublicKey_iff [Fact q.Prime] (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) :
    ValidManagerKey (mkGroupPublicKey g₁ g₂ pair h gmsk γ) gmsk ↔
      h ≠ 0 ∧ gmsk.ξ₁ ≠ 0 ∧ gmsk.ξ₂ ≠ 0 := by
  constructor
  · intro hv
    obtain ⟨hξ₁, hξ₂⟩ := scalars_ne_zero_of_validManagerKey hv
    exact ⟨hv.2.2.1, hξ₁, hξ₂⟩
  · rintro ⟨hh, hξ₁, hξ₂⟩
    refine ⟨?_, ?_, hh, smul_ne_zero (inv_ne_zero hξ₁) hh, smul_ne_zero (inv_ne_zero hξ₂) hh⟩
    · change gmsk.ξ₁ • (gmsk.ξ₁⁻¹ • h) = h
      rw [← mul_smul, mul_inv_cancel₀ hξ₁, one_smul]
    · change gmsk.ξ₂ • (gmsk.ξ₂⁻¹ • h) = h
      rw [← mul_smul, mul_inv_cancel₀ hξ₂, one_smul]

/-- For prime `q`, nonzero `h`, and nonzero manager exponents `ξ₁, ξ₂ ≠ 0`, `mkGroupPublicKey`
satisfies `ValidManagerKey` ([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
theorem validManagerKey_mkGroupPublicKey [Fact q.Prime] (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q)
    (hh : h ≠ 0) (hξ₁ : gmsk.ξ₁ ≠ 0) (hξ₂ : gmsk.ξ₂ ≠ 0) :
    ValidManagerKey (mkGroupPublicKey g₁ g₂ pair h gmsk γ) gmsk :=
  (validManagerKey_mkGroupPublicKey_iff g₁ g₂ pair h gmsk γ).mpr ⟨hh, hξ₁, hξ₂⟩

/-- For prime `q` and `γ + x ≠ 0`, `mkMemberKey gpk.g₁ γ x` satisfies the pairing SDH relation
with respect to `w = γ • g₂` ([BonehBoyenShacham2004], §5, p. 7). -/
theorem isSDHPair_mkMemberKey [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ x : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hγx : γ + x ≠ 0) :
    IsSDHPair gpk (mkMemberKey gpk.g₁ γ x) := by
  simp only [IsSDHPair, mkMemberKey, hw, ← add_smul, map_smul, LinearMap.smul_apply, ← mul_smul,
    mul_inv_cancel₀ hγx, one_smul]

/-- Under left non-degeneracy of `pair · g₂`, any SDH pair `(A, x)` with `γ + x ≠ 0` uniquely
determines `A = (γ + x)⁻¹ • g₁`. -/
theorem eq_mkMemberKey_of_isSDHPair [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hnd : ∀ a : G₁, gpk.pair a gpk.g₂ = 0 → a = 0)
    (sk : MemberSecretKey G₁ q) (hγx : γ + sk.x ≠ 0) (hsdh : IsSDHPair gpk sk) :
    sk = mkMemberKey gpk.g₁ γ sk.x := by
  ext
  · have hcomp := isSDHPair_mkMemberKey gpk γ sk.x hw hγx
    rw [IsSDHPair, hw, ← add_smul, map_smul] at hsdh hcomp
    have hdiff : (γ + sk.x) • gpk.pair (sk.A - (mkMemberKey gpk.g₁ γ sk.x).A) gpk.g₂ = 0 := by
      rw [map_sub, LinearMap.sub_apply, smul_sub, sub_eq_zero]
      exact hsdh.trans hcomp.symm
    have hker : gpk.pair (sk.A - (mkMemberKey gpk.g₁ γ sk.x).A) gpk.g₂ = 0 := by
      have hmul := congrArg ((γ + sk.x)⁻¹ • ·) hdiff
      rwa [← mul_smul, inv_mul_cancel₀ hγx, one_smul, smul_zero] at hmul
    exact sub_eq_zero.mp (hnd _ hker)
  · rfl

/-- Boundary sharpness for `γ + x ≠ 0`: when `γ + sk.x = 0` and `pair g₁ g₂ ≠ 0`, no element
`sk.A : G₁` satisfies `IsSDHPair`. -/
theorem not_isSDHPair_of_add_eq_zero (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hg : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (sk : MemberSecretKey G₁ q) (hγx : γ + sk.x = 0) :
    ¬ IsSDHPair gpk sk := by
  intro hsdh
  rw [IsSDHPair, hw, ← add_smul, hγx, zero_smul, map_zero] at hsdh
  exact hg hsdh.symm

omit [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT] in
/-- Distinct member exponents `x₁ ≠ x₂` produce distinct certificates `A₁ ≠ A₂` when `g₁ ≠ 0`,
guaranteeing unambiguous opening lookup. -/
theorem injective_memberKey_A [Fact q.Prime] (g₁ : G₁) (γ : ZMod q) (hg₁ : g₁ ≠ 0)
    {x₁ x₂ : ZMod q} (hA : (mkMemberKey g₁ γ x₁).A = (mkMemberKey g₁ γ x₂).A) :
    x₁ = x₂ := by
  change (γ + x₁)⁻¹ • g₁ = (γ + x₂)⁻¹ • g₁ at hA
  have hsub : ((γ + x₁)⁻¹ - (γ + x₂)⁻¹) • g₁ = 0 := by
    rw [sub_smul, hA, sub_self]
  have hinv : (γ + x₁)⁻¹ = (γ + x₂)⁻¹ := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg₁)
  exact add_left_cancel (inv_injective hinv)

/-- `keyGenVal` returns `some kb` if and only if the constructed public/manager key pair satisfies
`ValidManagerKey`, `pair g₁ g₂ ≠ 0`, `γ ≠ 0`, `xs` is injective, `∀ i, xs i ≠ 0`,
`∀ i, γ + xs i ≠ 0`, and `kb` is the canonical key bundle. -/
theorem keyGenVal_eq_some_iff [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) (xs : Fin n → ZMod q)
    (kb : KeyBundle G₁ G₂ GT q n) :
    keyGenVal g₁ g₂ pair h gmsk γ xs = some kb ↔
      ValidManagerKey (mkGroupPublicKey g₁ g₂ pair h gmsk γ) gmsk ∧
        pair g₁ g₂ ≠ 0 ∧
        γ ≠ 0 ∧
        Function.Injective xs ∧
        (∀ i : Fin n, xs i ≠ 0) ∧
        (∀ i : Fin n, γ + xs i ≠ 0) ∧
        kb = { gpk := mkGroupPublicKey g₁ g₂ pair h gmsk γ
               gmsk := gmsk
               gsk := fun i => mkMemberKey g₁ γ (xs i) } := by
  have hinj_iff :
      (∀ i ∈ List.finRange n, ∀ j ∈ List.finRange n, xs i = xs j → i = j) ↔
        Function.Injective xs :=
    ⟨fun h i j hij => h i (List.mem_finRange i) j (List.mem_finRange j) hij,
      fun hinj _ _ _ _ hij => hinj hij⟩
  have hall_iff :
      (∀ i ∈ List.finRange n, xs i ≠ 0 ∧ γ + xs i ≠ 0) ↔
        (∀ i : Fin n, xs i ≠ 0) ∧ (∀ i : Fin n, γ + xs i ≠ 0) :=
    ⟨fun h => ⟨fun i => (h i (List.mem_finRange i)).1, fun i => (h i (List.mem_finRange i)).2⟩,
      fun ⟨h1, h2⟩ i _ => ⟨h1 i, h2 i⟩⟩
  simp only [keyGenVal]
  split_ifs with hcond
  · obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hcond
    obtain ⟨hx0, hγx⟩ := hall_iff.mp hc5
    simp only [Option.some.injEq]
    exact ⟨fun h => ⟨hc1, hc2, hc3, hinj_iff.mp hc4, hx0, hγx, h.symm⟩,
      fun ⟨_, _, _, _, _, _, hkb⟩ => hkb.symm⟩
  · simp only [false_iff, not_and]
    exact fun h1 h2 h3 h4 h5 h6 _ => hcond ⟨h1, h2, h3, hinj_iff.mpr h4, hall_iff.mpr ⟨h5, h6⟩⟩

/-- Every bundle returned by `keyGenVal` has a valid manager key, non-degenerate base pairing,
nonzero issuer public key `kb.gpk.w ≠ 0`, pairwise distinct nonzero member certificates
`(kb.gsk i).A`, nonzero member exponents `(kb.gsk i).x ≠ 0`, and valid SDH member keys. -/
theorem keyGenVal_sound [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT}
    {h : G₁} {gmsk : ManagerSecretKey q} {γ : ZMod q} {xs : Fin n → ZMod q}
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : keyGenVal g₁ g₂ pair h gmsk γ xs = some kb) :
    ValidManagerKey kb.gpk kb.gmsk ∧
      kb.gpk.pair kb.gpk.g₁ kb.gpk.g₂ ≠ 0 ∧
      kb.gpk.w ≠ 0 ∧
      Function.Injective (fun i => (kb.gsk i).A) ∧
      ∀ i : Fin n, (kb.gsk i).x ≠ 0 ∧ (kb.gsk i).A ≠ 0 ∧ IsSDHPair kb.gpk (kb.gsk i) := by
  obtain ⟨hvalid, hpair, hγ, hinj, hxs0, hγx, rfl⟩ :=
    (keyGenVal_eq_some_iff _ _ _ _ _ _ _ _).mp hkb
  have hg₁ : g₁ ≠ 0 := fun h0 => hpair (by rw [h0, map_zero, LinearMap.zero_apply])
  have hg₂ : g₂ ≠ 0 := fun h0 => hpair (by rw [h0, map_zero])
  refine ⟨hvalid, hpair, smul_ne_zero hγ hg₂,
    fun i j hA => hinj (injective_memberKey_A g₁ γ hg₁ hA), fun i => ?_⟩
  have hsdh : IsSDHPair (mkGroupPublicKey g₁ g₂ pair h gmsk γ) (mkMemberKey g₁ γ (xs i)) :=
    isSDHPair_mkMemberKey _ γ (xs i) rfl (hγx i)
  refine ⟨hxs0 i, fun hA0 => hpair ?_, hsdh⟩
  have h0 := hsdh
  dsimp only [IsSDHPair, mkGroupPublicKey] at h0
  rw [hA0, map_zero, LinearMap.zero_apply] at h0
  exact h0.symm

/-- Every bundle returned by `keyGenVal` has a non-degenerate issuer-key pairing
`e(g₁, w) ≠ 0` (strengthening `kb.gpk.w ≠ 0`). -/
theorem pair_w_ne_zero_of_keyGenVal [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT}
    {h : G₁} {gmsk : ManagerSecretKey q} {γ : ZMod q} {xs : Fin n → ZMod q}
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : keyGenVal g₁ g₂ pair h gmsk γ xs = some kb) :
    kb.gpk.pair kb.gpk.g₁ kb.gpk.w ≠ 0 := by
  obtain ⟨_, hpair, hγ, _, _, _, rfl⟩ := (keyGenVal_eq_some_iff _ _ _ _ _ _ _ _).mp hkb
  dsimp only [mkGroupPublicKey]
  rw [map_smul]
  exact smul_ne_zero hγ hpair

/-! ### 2. Linear Encryption Core and Exact Manager Opening -/

/-- A Linear encryption triple `(T₁, T₂, T₃)` in `G₁` ([BonehBoyenShacham2004], §3.2.1, p. 4). -/
@[ext] structure LinearCiphertext (G₁ : Type) where
  /-- First blinding component `T₁ = α • u`. -/
  T₁ : G₁
  /-- Second blinding component `T₂ = β • v`. -/
  T₂ : G₁
  /-- Masked payload `T₃ = A + (α + β) • h`. -/
  T₃ : G₁
  deriving DecidableEq

/-- Linear encryption of `A ∈ G₁` under `gpk` with randomness `(α, β)`
([BonehBoyenShacham2004], §3.2.1, p. 4; §4 Eq. (1)). -/
@[expose] def linEncrypt (gpk : GroupPublicKey G₁ G₂ GT q) (A : G₁) (α β : ZMod q) :
    LinearCiphertext G₁ where
  T₁ := α • gpk.u
  T₂ := β • gpk.v
  T₃ := A + (α + β) • gpk.h

/-- Linear decryption `T₃ - (ξ₁ • T₁ + ξ₂ • T₂)` by the group manager
([BonehBoyenShacham2004], §3.2.1, p. 4; §5 `Open`, p. 8). -/
@[expose] def linDecrypt (gmsk : ManagerSecretKey q) (ct : LinearCiphertext G₁) : G₁ :=
  ct.T₃ - (gmsk.ξ₁ • ct.T₁ + gmsk.ξ₂ • ct.T₂)

/-- Any ciphertext whose first two components lie in the spans `α • u` and `β • v` decrypts
under a valid manager key to `T₃ - (α + β) • h` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
theorem linDecrypt_eq_of_eq_smul (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (ct : LinearCiphertext G₁) {α β : ZMod q}
    (hT₁ : ct.T₁ = α • gpk.u) (hT₂ : ct.T₂ = β • gpk.v) :
    linDecrypt gmsk ct = ct.T₃ - (α + β) • gpk.h := by
  rcases hvalid with ⟨hξ₁, hξ₂, -⟩
  simp only [linDecrypt, hT₁, hT₂]
  rw [smul_comm gmsk.ξ₁ α, smul_comm gmsk.ξ₂ β, hξ₁, hξ₂, ← add_smul]

/-- Exact decryption of an honest Linear ciphertext under any valid manager key
([BonehBoyenShacham2004], §3.2.1, p. 4). -/
theorem linDecrypt_linEncrypt (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (A : G₁) (α β : ZMod q) :
    linDecrypt gmsk (linEncrypt gpk A α β) = A := by
  rw [linDecrypt_eq_of_eq_smul gpk gmsk hvalid (linEncrypt gpk A α β) rfl rfl]
  exact add_sub_cancel_right A ((α + β) • gpk.h)

/-- Uniform-message Linear encryption produces `(α • u, β • v, C)` with uniform independent `C`
(used in the Protocol 1 full simulator of [BonehBoyenShacham2004], Lemma 4.3, p. 5). -/
theorem map_linEncrypt_uniform [Fintype G₁] [Nonempty G₁] (gpk : GroupPublicKey G₁ G₂ GT q)
    (α β : ZMod q) :
    (PMF.uniformOfFintype G₁).map (fun A => linEncrypt gpk A α β) =
      (PMF.uniformOfFintype G₁).map (fun C => ⟨α • gpk.u, β • gpk.v, C⟩) := by
  relabel_uniform (Equiv.addRight ((α + β) • gpk.h))

/-! ### 3. Protocol 1: Zero-Knowledge Proof of Knowledge of an SDH Pair (§4, pp. 4–6) -/

/-- Commitment space `(![R₁, R₂, R₄, R₅], R₃)` of Protocol 1 ([BonehBoyenShacham2004], §4 Eq. (2),
p. 4), laid out as `(Fin 4 → G₁) × GT` to match `SigmaProtocol.linear`. -/
abbrev SDHCommit (G₁ GT : Type) : Type :=
  (Fin 4 → G₁) × GT

/-- Construct a Protocol 1 commitment `(R₁, R₂, R₃, R₄, R₅)` in `SDHCommit G₁ GT`. -/
@[expose] def mkSDHCommit (R₁ R₂ : G₁) (R₃ : GT) (R₄ R₅ : G₁) : SDHCommit G₁ GT :=
  (fun i => match i with
    | ⟨0, _⟩ => R₁
    | ⟨1, _⟩ => R₂
    | ⟨2, _⟩ => R₄
    | ⟨3, _⟩ => R₅,
   R₃)

/-- Pack the five scalar witness coordinates `(α, β, x, δ₁, δ₂)` into `Fin 5 → ZMod q`
([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def mkSDHVec (α β x δ₁ δ₂ : ZMod q) : Fin 5 → ZMod q :=
  fun i => match i with
    | ⟨0, _⟩ => α
    | ⟨1, _⟩ => β
    | ⟨2, _⟩ => x
    | ⟨3, _⟩ => δ₁
    | ⟨4, _⟩ => δ₂

/-- Full Protocol 1 transcript `(ct, commit, challenge, response)` ([BonehBoyenShacham2004], §4,
pp. 4–6). -/
structure Protocol1Transcript (G₁ GT C : Type) (q : ℕ) where
  /-- Linear ciphertext `(T₁, T₂, T₃)`. -/
  ct : LinearCiphertext G₁
  /-- Prover commitment `(R₁, R₂, R₃, R₄, R₅)`. -/
  commit : SDHCommit G₁ GT
  /-- Verifier challenge `c`. -/
  challenge : C
  /-- Prover response `(sα, sβ, sₓ, sδ₁, sδ₂)`. -/
  response : Fin 5 → ZMod q

/-- Extracted SDH witness `(sk, α, β)` produced by Protocol 1's extractor
([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
structure ExtractedSDH (G₁ : Type) (q : ℕ) where
  /-- Extracted SDH member key `(Ã, x̃)`. -/
  sk : MemberSecretKey G₁ q
  /-- Extracted first Linear encryption randomness `α̃`. -/
  α : ZMod q
  /-- Extracted second Linear encryption randomness `β̃`. -/
  β : ZMod q

/-- Honest prover's 5-coordinate witness `(α, β, sk.x, sk.x * α, sk.x * β)` for Protocol 1
([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def proverWitness (sk : MemberSecretKey G₁ q) (α β : ZMod q) : Fin 5 → ZMod q :=
  mkSDHVec α β sk.x (sk.x * α) (sk.x * β)

/-- The `ZMod q`-linear map encoding the five left-hand sides of Protocol 1 Equations (4)–(8)
([BonehBoyenShacham2004], §4, pp. 4–5) for a fixed ciphertext `ct = (T₁, T₂, T₃)`. -/
@[expose] def sdhLinearMap (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) :
    (Fin 5 → ZMod q) →ₗ[ZMod q] SDHCommit G₁ GT where
  toFun v :=
    mkSDHCommit
      (v 0 • gpk.u)
      (v 1 • gpk.v)
      (v 2 • gpk.pair ct.T₃ gpk.g₂ -
        (v 0 + v 1) • gpk.pair gpk.h gpk.w -
        (v 3 + v 4) • gpk.pair gpk.h gpk.g₂)
      (v 2 • ct.T₁ - v 3 • gpk.u)
      (v 2 • ct.T₂ - v 4 • gpk.v)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;>
        simp only [mkSDHCommit, Prod.fst_add, Pi.add_apply] <;>
        module
    · simp only [mkSDHCommit, Prod.snd_add, Pi.add_apply]
      module
  map_smul' a x := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;>
        simp only [mkSDHCommit, RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] <;>
        module
    · simp only [mkSDHCommit, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      module

/-- Target vector `(![T₁, T₂, 0, 0], e(g₁, g₂) - e(T₃, w))` for Protocol 1 Equations (4)–(8)
([BonehBoyenShacham2004], §4, pp. 4–5). -/
@[expose] def sdhTarget (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) :
    SDHCommit G₁ GT :=
  mkSDHCommit ct.T₁ ct.T₂ (gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w) 0 0

/-- An honest SDH pair `(A, x)` with `ct = linEncrypt gpk A α β` satisfies the five linear
relations of Protocol 1 ([BonehBoyenShacham2004], §4, p. 4). -/
theorem sdhLinearMap_proverWitness (gpk : GroupPublicKey G₁ G₂ GT q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (α β : ZMod q) :
    sdhLinearMap gpk (linEncrypt gpk sk.A α β) (proverWitness sk α β) =
      sdhTarget gpk (linEncrypt gpk sk.A α β) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;>
      simp only [sdhLinearMap, sdhTarget, mkSDHCommit, proverWitness, mkSDHVec, linEncrypt,
        LinearMap.coe_mk, AddHom.coe_mk] <;>
      module
  · simp only [sdhLinearMap, sdhTarget, mkSDHCommit, proverWitness, mkSDHVec, linEncrypt,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hpair : gpk.pair sk.A gpk.w + sk.x • gpk.pair sk.A gpk.g₂ =
        gpk.pair gpk.g₁ gpk.g₂ := by
      simpa only [IsSDHPair, map_add, map_smul] using hsdh
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [← hpair]
    module

/-- Extract an SDH member key `(T₃ - (α + β) • h, x)` from a linear preimage `v = (α, β, x, δ₁,
δ₂)` of `sdhTarget` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
@[expose] def sdhKeyOfLinearPreimage (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁)
    (v : Fin 5 → ZMod q) : MemberSecretKey G₁ q where
  A := ct.T₃ - (v 0 + v 1) • gpk.h
  x := v 2

/-- Any linear preimage `v` of `sdhTarget gpk ct` (for prime `q` and nonzero `u, v`)
yields a valid SDH pair `sk = sdhKeyOfLinearPreimage gpk ct v` such that `ct` is a Linear
encryption of `sk.A` with randomness `(v 0, v 1)` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
theorem isSDHPair_sdhKeyOfLinearPreimage [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (ct : LinearCiphertext G₁) (s : Fin 5 → ZMod q)
    (hpre : sdhLinearMap gpk ct s = sdhTarget gpk ct) :
    IsSDHPair gpk (sdhKeyOfLinearPreimage gpk ct s) ∧
      ct = linEncrypt gpk (sdhKeyOfLinearPreimage gpk ct s).A (s 0) (s 1) := by
  have h0 : s 0 • gpk.u = ct.T₁ := congrFun (congrArg Prod.fst hpre) 0
  have h1 : s 1 • gpk.v = ct.T₂ := congrFun (congrArg Prod.fst hpre) 1
  have h4 : s 2 • ct.T₁ - s 3 • gpk.u = 0 := congrFun (congrArg Prod.fst hpre) 2
  have h5 : s 2 • ct.T₂ - s 4 • gpk.v = 0 := congrFun (congrArg Prod.fst hpre) 3
  have h3 : s 2 • gpk.pair ct.T₃ gpk.g₂ -
      (s 0 + s 1) • gpk.pair gpk.h gpk.w -
      (s 3 + s 4) • gpk.pair gpk.h gpk.g₂ =
      gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w := congrArg Prod.snd hpre
  have hδ₁ : s 3 = s 2 * s 0 := by
    have hmul : (s 2 * s 0 - s 3) • gpk.u = 0 := by
      rw [sub_smul, mul_smul, h0]
      exact h4
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hu)).symm
  have hδ₂ : s 4 = s 2 * s 1 := by
    have hmul : (s 2 * s 1 - s 4) • gpk.v = 0 := by
      rw [sub_smul, mul_smul, h1]
      exact h5
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hv)).symm
  constructor
  · simp only [IsSDHPair, sdhKeyOfLinearPreimage, map_sub, map_add, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hδ₁, hδ₂, ← mul_add] at h3
    rw [eq_add_of_sub_eq h3.symm]
    module
  · refine LinearCiphertext.ext h0.symm h1.symm ?_
    simp [linEncrypt, sdhKeyOfLinearPreimage]

section SigmaInst

variable {C : Type}

/-- Protocol 1 as a `SigmaProtocol` via `SigmaProtocol.linear` ([BonehBoyenShacham2004], §4,
Equations (1)–(8), pp. 4–5) for fixed ciphertext statement `ct = (T₁, T₂, T₃)`. -/
@[expose] noncomputable def protocol1Sigma [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    SigmaProtocol (Fin 5 → ZMod q) (LinearCiphertext G₁) (SDHCommit G₁ GT) C (Fin 5 → ZMod q) :=
  SigmaProtocol.linear (sdhLinearMap gpk) (sdhTarget gpk) ι

/-- Protocol 1 pre-specified-`(T₁, T₂, T₃)` special HVZK simulator via
`SigmaProtocol.linearSimulate` ([BonehBoyenShacham2004], Lemma 4.3, p. 6). -/
@[expose] noncomputable def protocol1Simulate [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (ι : C ↪ ZMod q) :
    LinearCiphertext G₁ → C → PMF (SDHCommit G₁ GT × (Fin 5 → ZMod q)) :=
  SigmaProtocol.linearSimulate (sdhLinearMap gpk) (sdhTarget gpk) ι

/-- Explicit SDH witness extractor for Protocol 1 ([BonehBoyenShacham2004], Lemma 4.4, p. 6):
recovers `⟨⟨Ã, x̃⟩, α̃, β̃⟩` from two accepting conversations with distinct challenges. -/
@[expose] def protocol1ExtractSDH (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT) (c : C) (s : Fin 5 → ZMod q)
    (c' : C) (s' : Fin 5 → ZMod q) : ExtractedSDH G₁ q :=
  let v := SigmaProtocol.linearExtract ι ct R c s c' s'
  ⟨sdhKeyOfLinearPreimage gpk ct v, v 0, v 1⟩

/-- Protocol 1 verification is equivalent to the five BBS04 Equations (4)–(8)
([BonehBoyenShacham2004], §4, p. 5). -/
theorem protocol1Sigma_accepts_iff [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT) (c : C) (s : Fin 5 → ZMod q) :
    (protocol1Sigma gpk ι).Accepts ct R c s ↔
      s 0 • gpk.u = R.1 0 + ι c • ct.T₁ ∧
      s 1 • gpk.v = R.1 1 + ι c • ct.T₂ ∧
      s 2 • gpk.pair ct.T₃ gpk.g₂ -
          (s 0 + s 1) • gpk.pair gpk.h gpk.w -
          (s 3 + s 4) • gpk.pair gpk.h gpk.g₂ =
        R.2 + ι c • (gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w) ∧
      s 2 • ct.T₁ - s 3 • gpk.u = R.1 2 ∧
      s 2 • ct.T₂ - s 4 • gpk.v = R.1 3 := by
  rw [protocol1Sigma, SigmaProtocol.linear_accepts_iff, Prod.ext_iff, funext_iff]
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 0
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 1
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hs
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 2
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 3
  · rintro ⟨h0, h1, h3, h4, h5⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h0
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h1
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h4
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h5
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h3

/-- Fixed-group algebraic completeness step for Protocol 1 (unregistered, after
[BonehBoyenShacham2004], Lemma 4.2, p. 5): an honest prover with an SDH pair `sk` and
`ct = linEncrypt gpk sk.A α β` is always accepted. -/
theorem protocol1Sigma_complete [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).Complete
      (fun v ct => ∃ sk α β, IsSDHPair gpk sk ∧ ct = linEncrypt gpk sk.A α β ∧
        v = proverWitness sk α β) :=
  (SigmaProtocol.linear_complete _ _ ι).mono fun _ _ ⟨sk, α, β, hsdh, hct, hv⟩ => by
    subst hct hv
    exact sdhLinearMap_proverWitness gpk sk hsdh α β

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 6; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because it conditions on a pre-specified ciphertext `ct = (T₁, T₂, T₃)` and does not
prove the computational DLIN indistinguishability hop from a real full transcript for a fixed
member certificate `sk.A`. For every valid `(ct, proverWitness)` and fixed challenge `c`,
`protocol1Simulate` reproduces the exact honest Sigma-protocol transcript distribution and always
outputs accepting transcripts. -/
theorem protocol1Sigma_specialHVZK [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).SpecialHVZK
      (fun v ct => ∃ sk α β, IsSDHPair gpk sk ∧ ct = linEncrypt gpk sk.A α β ∧
        v = proverWitness sk α β)
      (protocol1Simulate gpk ι) :=
  (SigmaProtocol.linear_specialHVZK _ _ ι).mono fun _ _ ⟨sk, α, β, hsdh, hct, hv⟩ => by
    subst hct hv
    exact sdhLinearMap_proverWitness gpk sk hsdh α β

/-- Full Protocol 1 transcript simulator distribution (step of [BonehBoyenShacham2004], Lemma 4.3,
pp. 5–6; unregistered, DLIN indistinguishability from real transcripts for fixed `sk.A` not
proved): samples uniform `A ← G₁`, `α, β ← ZMod q`, `c ← C`, forms `ct = linEncrypt gpk A α β`,
and runs `protocol1Simulate` on `(ct, c)`. -/
@[expose] noncomputable def protocol1FullSimDist [NeZero q] [Fintype G₁] [Nonempty G₁]
    [Fintype C] [Nonempty C] (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    PMF (Protocol1Transcript G₁ GT C q) := do
  let α ← PMF.uniformOfFintype (ZMod q)
  let β ← PMF.uniformOfFintype (ZMod q)
  let A ← PMF.uniformOfFintype G₁
  let c ← PMF.uniformOfFintype C
  let ct := linEncrypt gpk A α β
  let Rs ← protocol1Simulate gpk ι ct c
  return ⟨ct, Rs.1, c, Rs.2⟩

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 6; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because the computational DLIN indistinguishability hop from real transcripts for a
fixed `sk.A` is not proved. Every transcript in the support of `protocol1FullSimDist` is
accepting. -/
theorem accepts_of_mem_support_protocol1FullSimDist [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    [Fintype G₁] [Nonempty G₁] [Fintype C] [Nonempty C]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    {tr : Protocol1Transcript G₁ GT C q}
    (htr : tr ∈ (protocol1FullSimDist gpk ι).support) :
    (protocol1Sigma gpk ι).Accepts tr.ct tr.commit tr.challenge tr.response := by
  supp_cases htr [protocol1FullSimDist] with ⟨α, β, A, c, Rs, hRs, rfl⟩
  exact (SigmaProtocol.linear_specialHVZK (sdhLinearMap gpk) (sdhTarget gpk) ι).accepts
    (linEncrypt gpk A α β) c Rs hRs

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 5; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because no real full-transcript `PMF` or computational DLIN indistinguishability hop
from a fixed member certificate `sk.A` is proved. Replacing `A + (α + β) • h` by an independent
uniform `T₃ ← G₁` leaves `protocol1FullSimDist` identically distributed. -/
theorem protocol1FullSimDist_eq_randomTriple [NeZero q] [Fintype G₁] [Nonempty G₁]
    [Fintype C] [Nonempty C] (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    protocol1FullSimDist gpk ι = do
      let α ← PMF.uniformOfFintype (ZMod q)
      let β ← PMF.uniformOfFintype (ZMod q)
      let T₃ ← PMF.uniformOfFintype G₁
      let c ← PMF.uniformOfFintype C
      let ct : LinearCiphertext G₁ := ⟨α • gpk.u, β • gpk.v, T₃⟩
      let Rs ← protocol1Simulate gpk ι ct c
      return ⟨ct, Rs.1, c, Rs.2⟩ := by
  simp only [protocol1FullSimDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  congr 1
  funext α
  congr 1
  funext β
  have h := congrArg (fun d => d.bind fun ct =>
      (PMF.uniformOfFintype C).bind fun c =>
        (protocol1Simulate gpk ι ct c).bind fun Rs =>
          PMF.pure (Protocol1Transcript.mk ct Rs.1 c Rs.2))
    (map_linEncrypt_uniform gpk α β)
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- Fixed-group special soundness and opening consistency step for Protocol 1 (unregistered, after
[BonehBoyenShacham2004], Lemma 4.4, p. 6): for prime `q` and nonzero `u, v`, two accepting
conversations `(ct, R, c, s)` and `(ct, R, c', s')` with `c ≠ c'` extract an SDH pair `e.sk` and
`(e.α, e.β)` such that `ct` is a Linear encryption of `e.sk.A` and every valid manager key decrypts
`ct` to `e.sk.A`. -/
theorem protocol1Sigma_specialSoundness [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).SpecialSoundness
      (fun (e : ExtractedSDH G₁ q) ct =>
        IsSDHPair gpk e.sk ∧
          ct = linEncrypt gpk e.sk.A e.α e.β ∧
          ∀ gmsk : ManagerSecretKey q, ValidManagerKey gpk gmsk → linDecrypt gmsk ct = e.sk.A)
      (protocol1ExtractSDH gpk ι) := by
  intro ct R c s c' s' hc hacc hacc'
  have hpre := SigmaProtocol.linear_specialSoundness (sdhLinearMap gpk)
    (sdhTarget gpk) ι ct R c s c' s' hc hacc hacc'
  obtain ⟨hsdh, hct⟩ := isSDHPair_sdhKeyOfLinearPreimage gpk hu hv ct _ hpre
  refine ⟨hsdh, hct, fun gmsk hvalid => ?_⟩
  conv_lhs => rw [hct]
  exact linDecrypt_linEncrypt gpk gmsk hvalid _ _ _

end SigmaInst

/-! ### 4. Compact Group Signatures, Verification, Opening, and Correctness (§5, pp. 7–9) -/

/-- Compact BBS04 group signature `σ = (T₁, T₂, T₃, c, sα, sβ, sₓ, sδ₁, sδ₂)`
([BonehBoyenShacham2004], §5, p. 7): 3 elements of `G₁` and 6 elements of `ZMod q`. -/
@[ext] structure GroupSignature (G₁ : Type) (q : ℕ) where
  /-- Linear encryption `(T₁, T₂, T₃)` of the signer's certificate `A`. -/
  ct : LinearCiphertext G₁
  /-- Fiat–Shamir challenge `c ∈ ZMod q`. -/
  c : ZMod q
  /-- Five Schnorr responses `(sα, sβ, sₓ, sδ₁, sδ₂) : Fin 5 → ZMod q`. -/
  s : Fin 5 → ZMod q

/-- Re-derive the Protocol 1 commitment `(R̃₁, R̃₂, R̃₃, R̃₄, R̃₅)` from `(ct, c, s)` via
Equations (10) ([BonehBoyenShacham2004], §5 `Verify`, p. 7). -/
@[expose] def rederiveCommit (gpk : GroupPublicKey G₁ G₂ GT q)
    (ct : LinearCiphertext G₁) (c : ZMod q) (s : Fin 5 → ZMod q) : SDHCommit G₁ GT :=
  sdhLinearMap gpk ct s - c • sdhTarget gpk ct

/-- Re-deriving `R` from `(ct, c, s)` is equivalent to Protocol 1 acceptance of `(ct, R, c, s)`
with the identity challenge embedding. -/
theorem rederiveCommit_eq_iff [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT)
    (c : ZMod q) (s : Fin 5 → ZMod q) :
    rederiveCommit gpk ct c s = R ↔
      (protocol1Sigma gpk (Function.Embedding.refl (ZMod q))).Accepts ct R c s := by
  rw [rederiveCommit, protocol1Sigma, SigmaProtocol.linear_accepts_iff,
    Function.Embedding.refl_apply, sub_eq_iff_eq_add]

section Scheme

variable {Msg : Type}

/-- BBS04 `Sign` with explicit randomness `(α, β, r)` and hash function `H`
([BonehBoyenShacham2004], §5 Eq. (9), p. 7). -/
@[expose] def signWithCoins (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    GroupSignature G₁ q :=
  let ct := linEncrypt gpk sk.A α β
  let R := sdhLinearMap gpk ct r
  let c := H m ct R
  ⟨ct, c, r + c • proverWitness sk α β⟩

/-- BBS04 `Verify` predicate requiring non-degenerate base pairing `e(g₁, g₂) ≠ 0`,
non-degenerate issuer-key pairing `e(g₁, w) ≠ 0` (enforcing `w ≠ 0`), and Fiat-Shamir
consistency `c = H(m, T₁, T₂, T₃, R̃₁, ..., R̃₅)` ([BonehBoyenShacham2004], §5 Eq. (11), p. 7). -/
@[expose] def verify (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Prop :=
  gpk.pair gpk.g₁ gpk.g₂ ≠ 0 ∧
    gpk.pair gpk.g₁ gpk.w ≠ 0 ∧
    σ.c = H m σ.ct (rederiveCommit gpk σ.ct σ.c σ.s)

/-- Computable decidability of `verify` from decidable equality on `GT`. -/
instance instDecidableVerify [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) :
    Decidable (verify gpk H m σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Decidable Boolean checker for `verify`. -/
@[expose] def verifyBool [DecidableEq GT] (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Bool :=
  decide (verify gpk H m σ)

/-- `verifyBool` returns `true` if and only if `verify` holds. -/
@[simp] theorem verifyBool_eq_true_iff [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) :
    verifyBool gpk H m σ = true ↔ verify gpk H m σ :=
  decide_eq_true_iff

/-- Every signature accepted by `verify` requires a nonzero issuer public key `gpk.w ≠ 0`
(derived from `e(g₁, w) ≠ 0`). -/
theorem w_ne_zero_of_verify {gpk : GroupPublicKey G₁ G₂ GT q}
    {H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q}
    {m : Msg} {σ : GroupSignature G₁ q} (hver : verify gpk H m σ) :
    gpk.w ≠ 0 :=
  fun h0 => hver.2.1 (by rw [h0, map_zero])

/-- BBS04 `Open` recovering the signer's certificate `A ∈ G₁` after verifying `σ`
([BonehBoyenShacham2004], §5 `Open`, p. 8). -/
@[expose] def openSig [DecidableEq GT] (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Option G₁ :=
  if verifyBool gpk H m σ then some (linDecrypt gmsk σ.ct) else none

/-- BBS04 `Open` with directory lookup returning the member index `i : Fin n` matching the
recovered certificate `A` ([BonehBoyenShacham2004], §5 `Open`, p. 8). -/
@[expose] def openMemberIdx [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q) (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (certs : Fin n → G₁) (m : Msg) (σ : GroupSignature G₁ q) : Option (Fin n) :=
  (openSig gpk gmsk H m σ).bind fun A =>
    (List.finRange n).find? fun i => decide (certs i = A)

/-- Every transcript in the support of `protocol1FullSimDist` (including zero-blinding transcripts
with `T₁ = 0` or `T₂ = 0`) passes `verify` whenever `e(g₁, g₂) ≠ 0`, `e(g₁, w) ≠ 0`, and `H` maps
`(m, tr.ct, tr.commit)` to `tr.challenge` (random-oracle programming step of
[BonehBoyenShacham2004], Theorem 5.2, p. 9). -/
theorem verify_of_mem_support_protocol1FullSimDist [NeZero q] [Fintype G₁] [Nonempty G₁]
    (gpk : GroupPublicKey G₁ G₂ GT q) (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (hpw : gpk.pair gpk.g₁ gpk.w ≠ 0)
    {tr : Protocol1Transcript G₁ GT (ZMod q) q}
    (htr : tr ∈ (protocol1FullSimDist gpk (Function.Embedding.refl (ZMod q))).support)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q) (m : Msg)
    (hH : H m tr.ct tr.commit = tr.challenge) :
    verify gpk H m ⟨tr.ct, tr.challenge, tr.response⟩ := by
  classical
  refine ⟨hpair, hpw, ?_⟩
  dsimp only
  rw [(rederiveCommit_eq_iff gpk tr.ct tr.commit tr.challenge tr.response).mpr
    (accepts_of_mem_support_protocol1FullSimDist gpk (Function.Embedding.refl (ZMod q)) htr)]
  exact hH.symm

/-- For an SDH pair `sk`, `signWithCoins` passes `verify` if and only if both `e(g₁, g₂)` and
`e(g₁, w)` are nonzero. -/
theorem verify_signWithCoins_iff (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    verify gpk H m (signWithCoins gpk H sk m α β r) ↔
      gpk.pair gpk.g₁ gpk.g₂ ≠ 0 ∧ gpk.pair gpk.g₁ gpk.w ≠ 0 := by
  simp only [verify, signWithCoins, rederiveCommit, map_add, map_smul,
    sdhLinearMap_proverWitness gpk sk hsdh α β, add_sub_cancel_right, and_true]

/-- Fixed-group verification correctness (unregistered, after [BonehBoyenShacham2004], Theorem 5.1,
p. 9): under non-degenerate base and issuer-key pairings `e(g₁, g₂) ≠ 0` and `e(g₁, w) ≠ 0`, every
signature produced by `signWithCoins` from an SDH pair verifies. -/
theorem verify_signWithCoins (gpk : GroupPublicKey G₁ G₂ GT q)
    (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0) (hpw : gpk.pair gpk.g₁ gpk.w ≠ 0)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    verify gpk H m (signWithCoins gpk H sk m α β r) :=
  (verify_signWithCoins_iff gpk H sk hsdh m α β r).mpr ⟨hpair, hpw⟩

/-- Fixed-group opening certificate correctness (unregistered, after [BonehBoyenShacham2004],
Theorem 5.1, p. 9): opening any honest signature under a valid manager key and non-degenerate base
and issuer-key pairings recovers `some sk.A`. -/
theorem openSig_signWithCoins [DecidableEq GT] (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (hpw : gpk.pair gpk.g₁ gpk.w ≠ 0)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    openSig gpk gmsk H m (signWithCoins gpk H sk m α β r) = some sk.A := by
  have hver := verify_signWithCoins gpk hpair hpw H sk hsdh m α β r
  rw [openSig, (verifyBool_eq_true_iff gpk H m _).mpr hver, ite_eq_left rfl]
  exact congrArg some (linDecrypt_linEncrypt gpk gmsk hvalid sk.A α β)

/-- Fixed-group index-opening correctness for `keyGenVal` (unregistered, after
[BonehBoyenShacham2004], Theorem 5.1, p. 9): for any bundle `kb` returned by `keyGenVal`, opening
a signature created by member `i` recovers `some i`. -/
theorem openMemberIdx_signWithCoins [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT] {n : ℕ}
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT}
    {h : G₁} {gmsk : ManagerSecretKey q} {γ : ZMod q} {xs : Fin n → ZMod q}
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : keyGenVal g₁ g₂ pair h gmsk γ xs = some kb) (i : Fin n)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    openMemberIdx kb.gpk kb.gmsk H (fun j => (kb.gsk j).A) m
      (signWithCoins kb.gpk H (kb.gsk i) m α β r) = some i := by
  obtain ⟨hvalid, hpair, _, hinjA, hmem⟩ := keyGenVal_sound hkb
  have hpw := pair_w_ne_zero_of_keyGenVal hkb
  have hopen := openSig_signWithCoins kb.gpk kb.gmsk hvalid hpair hpw H (kb.gsk i) (hmem i).2.2
    m α β r
  simp only [openMemberIdx, hopen, Option.bind_some]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i.val, by simp, by simp [List.getElem_finRange], fun k hk => ?_⟩
  simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun hA => absurd (congrArg Fin.val (hinjA hA)) (Nat.ne_of_lt hk)

/-- Uniform honest signing distribution over `(α, β, r) : ZMod q × ZMod q × (Fin 5 → ZMod q)`
([BonehBoyenShacham2004], §5 `Sign`, p. 7). Sampling `(α, β)` uniformly over the full product
`ZMod q × ZMod q` (including `0`) preserves exact marginal invariance of `T₃` across `h`-cosets and
matches `protocol1FullSimDist` and `Cslib.Crypto.LinearEncryption`. -/
@[expose] noncomputable def signDist [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (m : Msg) : PMF (GroupSignature G₁ q) :=
  (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin 5 → ZMod q))).map
    fun ⟨α, β, r⟩ => signWithCoins gpk H sk m α β r

/-- Watch-only `T₃` marginal invariance under uniform `signDist`: whenever two member certificates
differ by a multiple of `gpk.h` (`sk₀.A - sk₁.A = k • gpk.h`, automatic in any prime-order cyclic
group generated by `gpk.h ≠ 0`), `σ.ct.T₃` has the identical `PMF` distribution under
`signDist gpk H sk₀ m` and `signDist gpk H sk₁ m` (exact `0` watch-only `T₃` advantage). -/
theorem map_T₃_signDist_eq [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q) (m : Msg)
    (sk₀ sk₁ : MemberSecretKey G₁ q) {k : ZMod q} (hdiff : sk₀.A - sk₁.A = k • gpk.h) :
    (signDist gpk H sk₀ m).map (fun σ => σ.ct.T₃) =
      (signDist gpk H sk₁ m).map (fun σ => σ.ct.T₃) := by
  have hA : sk₀.A = sk₁.A + k • gpk.h := sub_eq_iff_eq_add'.mp hdiff
  simp only [signDist, PMF.map_comp, Function.comp_def, signWithCoins, linEncrypt, hA]
  relabel_uniform (Equiv.prodCongr (Equiv.addRight k) (Equiv.refl _))
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight,
    Equiv.refl_apply]
  module

/-- Every signature in the support of `signDist` satisfies `verify` when `e(g₁, g₂) ≠ 0` and
`e(g₁, w) ≠ 0`. -/
theorem verify_of_mem_support_signDist [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0) (hpw : gpk.pair gpk.g₁ gpk.w ≠ 0)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (m : Msg)
    {σ : GroupSignature G₁ q} (hσ : σ ∈ (signDist gpk H sk m).support) :
    verify gpk H m σ := by
  supp_cases hσ [signDist] with ⟨⟨α, β, r⟩, rfl⟩
  exact verify_signWithCoins gpk hpair hpw H sk hsdh m α β r

/-- Every signature in the support of `signDist` opens to `some sk.A` under a valid manager key and
non-degenerate base and issuer-key pairings. -/
theorem openSig_of_mem_support_signDist [NeZero q] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (hpw : gpk.pair gpk.g₁ gpk.w ≠ 0)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (m : Msg)
    {σ : GroupSignature G₁ q} (hσ : σ ∈ (signDist gpk H sk m).support) :
    openSig gpk gmsk H m σ = some sk.A := by
  supp_cases hσ [signDist] with ⟨⟨α, β, r⟩, rfl⟩
  exact openSig_signWithCoins gpk gmsk hvalid hpair hpw H sk hsdh m α β r

/-- For any bundle `kb` returned by `keyGenVal`, every signature in the support of member `i`'s
`signDist` opens to `some i` via `openMemberIdx`. -/
theorem openMemberIdx_of_mem_support_signDist [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    {n : ℕ}
    {g₁ : G₁} {g₂ : G₂} {pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT}
    {h : G₁} {gmsk : ManagerSecretKey q} {γ : ZMod q} {xs : Fin n → ZMod q}
    {kb : KeyBundle G₁ G₂ GT q n}
    (hkb : keyGenVal g₁ g₂ pair h gmsk γ xs = some kb) (i : Fin n)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q) (m : Msg)
    {σ : GroupSignature G₁ q} (hσ : σ ∈ (signDist kb.gpk H (kb.gsk i) m).support) :
    openMemberIdx kb.gpk kb.gmsk H (fun j => (kb.gsk j).A) m σ = some i := by
  supp_cases hσ [signDist] with ⟨⟨α, β, r⟩, rfl⟩
  exact openMemberIdx_signWithCoins hkb i H m α β r

/-- Fixed-group rewinding opening soundness step (unregistered, after [BonehBoyenShacham2004],
Lemma 4.4 & §5.1, pp. 6–12): given a valid signature `σ` and a rewound transcript `σ'` sharing the
same ciphertext `ct` and re-derived commitment `R` with distinct challenges `σ.c ≠ σ'.c`,
extracting via `protocol1ExtractSDH` yields a valid SDH pair `e.sk` whose certificate `e.sk.A`
equals the manager's opening `openSig` of `σ`, requiring only `ValidManagerKey gpk gmsk`. -/
theorem openSig_eq_extracted_of_fork [Fact q.Prime] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q) (hvalid : ValidManagerKey gpk gmsk)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q) (m : Msg)
    (σ σ' : GroupSignature G₁ q) (hct : σ'.ct = σ.ct)
    (hR : rederiveCommit gpk σ'.ct σ'.c σ'.s = rederiveCommit gpk σ.ct σ.c σ.s)
    (hc : σ.c ≠ σ'.c) (hver : verify gpk H m σ) :
    let e := protocol1ExtractSDH gpk (Function.Embedding.refl (ZMod q))
      σ.ct (rederiveCommit gpk σ.ct σ.c σ.s) σ.c σ.s σ'.c σ'.s
    IsSDHPair gpk e.sk ∧ openSig gpk gmsk H m σ = some e.sk.A := by
  have hdiff : sdhLinearMap gpk σ.ct (σ.s - σ'.s) = (σ.c - σ'.c) • sdhTarget gpk σ.ct := by
    rw [hct, rederiveCommit, rederiveCommit] at hR
    rw [map_sub, sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp hR.symm
  have hpre : sdhLinearMap gpk σ.ct
      (SigmaProtocol.linearExtract (Function.Embedding.refl (ZMod q)) σ.ct
        (rederiveCommit gpk σ.ct σ.c σ.s) σ.c σ.s σ'.c σ'.s) = sdhTarget gpk σ.ct := by
    simp only [SigmaProtocol.linearExtract, Function.Embedding.refl_apply, map_smul, hdiff,
      ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul]
  have ⟨_, _, _, hu, hv⟩ := hvalid
  obtain ⟨hsdh, hlin⟩ := isSDHPair_sdhKeyOfLinearPreimage gpk hu hv σ.ct _ hpre
  refine ⟨hsdh, ?_⟩
  rw [openSig, (verifyBool_eq_true_iff gpk H m σ).mpr hver, ite_eq_left rfl]
  exact congrArg some (by
    conv_lhs => rw [hlin]
    exact linDecrypt_linEncrypt gpk gmsk hvalid _ _ _)

end Scheme

/-! ### 5. Member Revocation Key Update (§6, p. 13) -/

/-- Public validity predicate for a Section 6 revocation token `(ψ, A₁*, x₁)` against `gpk`
([BonehBoyenShacham2004], §6, p. 13): checks non-degenerate base and issuer-key pairings
(`e(g₁, g₂) ≠ 0`, `e(g₁, w) ≠ 0`), homomorphism alignment (`ψ g₂ = g₁`), the SDH pairing equation
`e(ψ(A₁*), w + x₁ • g₂) = e(g₁, g₂)`, pairing symmetry `e(g₁, A₁*) = e(ψ(A₁*), g₂)`, and
non-degeneracy of the updated base and issuer-key pairings (`e(ψ(A₁*), A₁*) ≠ 0`,
`e(ψ(A₁*), g₂ - x₁ • A₁*) ≠ 0`). -/
@[expose] def ValidRevocationToken (gpk : GroupPublicKey G₁ G₂ GT q)
    (ψ : G₂ →ₗ[ZMod q] G₁) (A₁Star : G₂) (x₁ : ZMod q) : Prop :=
  gpk.pair gpk.g₁ gpk.g₂ ≠ 0 ∧
    gpk.pair gpk.g₁ gpk.w ≠ 0 ∧
    ψ gpk.g₂ = gpk.g₁ ∧
    IsSDHPair gpk ⟨ψ A₁Star, x₁⟩ ∧
    gpk.pair gpk.g₁ A₁Star = gpk.pair (ψ A₁Star) gpk.g₂ ∧
    gpk.pair (ψ A₁Star) A₁Star ≠ 0 ∧
    gpk.pair (ψ A₁Star) (gpk.g₂ - x₁ • A₁Star) ≠ 0

/-- Computable decidability of `ValidRevocationToken` from decidable equality on `G₁` and `GT`. -/
instance instDecidableValidRevocationToken [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) :
    Decidable (ValidRevocationToken gpk ψ A₁Star x₁) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Validated group public key update returning `some (ψ(A₁*), A₁*, h, u, v, g₂ - x₁ • A₁*)`
when `ValidRevocationToken gpk ψ A₁Star x₁` holds, and `none` otherwise
([BonehBoyenShacham2004], §6, p. 13). -/
@[expose] def revokeGroupPublicKey [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) : Option (GroupPublicKey G₁ G₂ GT q) :=
  if ValidRevocationToken gpk ψ A₁Star x₁ then
    some
      { g₁ := ψ A₁Star
        g₂ := A₁Star
        h := gpk.h
        u := gpk.u
        v := gpk.v
        w := gpk.g₂ - x₁ • A₁Star
        pair := gpk.pair }
  else
    none

/-- Validated member key update `Â = (x - x₁)⁻¹ • (ψ(A₁*) - A)` after revoking `(A₁*, x₁)`
against `gpk`, returning `none` when `ValidRevocationToken gpk ψ A₁Star x₁` fails or on the
revoked exponent `sk.x = x₁` ([BonehBoyenShacham2004], §6, p. 13). -/
@[expose] def revokeMemberKey [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁) (A₁Star : G₂) (x₁ : ZMod q)
    (sk : MemberSecretKey G₁ q) : Option (MemberSecretKey G₁ q) :=
  if ValidRevocationToken gpk ψ A₁Star x₁ ∧ sk.x ≠ x₁ then
    some ⟨(sk.x - x₁)⁻¹ • (ψ A₁Star - sk.A), sk.x⟩
  else
    none

/-- `revokeGroupPublicKey` returns `some gpk'` if and only if `ValidRevocationToken` holds and
`gpk'` is the updated group public key. -/
theorem revokeGroupPublicKey_eq_some_iff [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) (gpk' : GroupPublicKey G₁ G₂ GT q) :
    revokeGroupPublicKey gpk ψ A₁Star x₁ = some gpk' ↔
      ValidRevocationToken gpk ψ A₁Star x₁ ∧
        gpk' =
          { g₁ := ψ A₁Star
            g₂ := A₁Star
            h := gpk.h
            u := gpk.u
            v := gpk.v
            w := gpk.g₂ - x₁ • A₁Star
            pair := gpk.pair } := by
  simp only [revokeGroupPublicKey]
  split_ifs with htok
  · simp [htok, eq_comm]
  · simp [htok]

/-- `revokeGroupPublicKey` returns `none` if and only if `ValidRevocationToken` fails. -/
@[simp] theorem revokeGroupPublicKey_eq_none_iff [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) :
    revokeGroupPublicKey gpk ψ A₁Star x₁ = none ↔
      ¬ ValidRevocationToken gpk ψ A₁Star x₁ := by
  simp only [revokeGroupPublicKey]
  split_ifs with htok <;> simp [htok]

/-- `revokeMemberKey` returns `none` if and only if `ValidRevocationToken` fails or
`sk.x = x₁`. -/
@[simp] theorem revokeMemberKey_eq_none_iff [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁) (A₁Star : G₂) (x₁ : ZMod q)
    (sk : MemberSecretKey G₁ q) :
    revokeMemberKey gpk ψ A₁Star x₁ sk = none ↔
      ¬ ValidRevocationToken gpk ψ A₁Star x₁ ∨ sk.x = x₁ := by
  simp only [revokeMemberKey]
  split_ifs with hcond
  · simp [hcond.1, hcond.2]
  · simp only [true_iff]
    by_cases htok : ValidRevocationToken gpk ψ A₁Star x₁
    · exact Or.inr (Classical.byContradiction fun hne => hcond ⟨htok, hne⟩)
    · exact Or.inl htok

/-- Every group public key returned by `revokeGroupPublicKey` preserves `ValidManagerKey`,
non-degenerate base pairing `e(ĝ₁, ĝ₂) ≠ 0`, non-degenerate issuer-key pairing
`e(ĝ₁, ŵ) ≠ 0`, and nonzero issuer public key `ŵ ≠ 0`. -/
theorem revokeGroupPublicKey_sound [DecidableEq G₁] [DecidableEq GT]
    {gpk gpk' : GroupPublicKey G₁ G₂ GT q} {ψ : G₂ →ₗ[ZMod q] G₁}
    {A₁Star : G₂} {x₁ : ZMod q}
    (hrev : revokeGroupPublicKey gpk ψ A₁Star x₁ = some gpk') :
    (∀ gmsk : ManagerSecretKey q, ValidManagerKey gpk' gmsk ↔ ValidManagerKey gpk gmsk) ∧
      gpk'.pair gpk'.g₁ gpk'.g₂ ≠ 0 ∧
      gpk'.pair gpk'.g₁ gpk'.w ≠ 0 ∧
      gpk'.w ≠ 0 := by
  obtain ⟨⟨_, _, _, _, _, hpair', hpw'⟩, rfl⟩ :=
    (revokeGroupPublicKey_eq_some_iff gpk ψ A₁Star x₁ gpk').mp hrev
  exact ⟨fun _ => Iff.rfl, hpair', hpw', fun hw0 => hpw' (by dsimp only at hw0; rw [hw0, map_zero])⟩

/-- Every honest revocation token `(A₁*, x₁)` satisfying `(γ + x₁) • A₁* = g₂` under a valid
issuer key `w = γ • g₂` (`γ ≠ 0`), non-degenerate base pairing `e(g₁, g₂) ≠ 0`, and homomorphism
`ψ g₂ = g₁` passes `ValidRevocationToken`. -/
theorem validRevocationToken_of_smul [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ gpk.g₂ = gpk.g₁)
    (γ x₁ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hγ : γ ≠ 0)
    (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (A₁Star : G₂) (hrev : (γ + x₁) • A₁Star = gpk.g₂) :
    ValidRevocationToken gpk ψ A₁Star x₁ := by
  have hg₂ : gpk.g₂ ≠ 0 := fun h0 => hpair (by rw [h0, map_zero])
  have hγx₁ : γ + x₁ ≠ 0 := fun h0 => hg₂ (by rw [← hrev, h0, zero_smul])
  have hA₁ : A₁Star = (γ + x₁)⁻¹ • gpk.g₂ := by
    rw [← hrev, ← mul_smul, inv_mul_cancel₀ hγx₁, one_smul]
  have hψA : ψ A₁Star = (γ + x₁)⁻¹ • gpk.g₁ := by rw [hA₁, map_smul, hψ]
  have hpw : gpk.pair gpk.g₁ gpk.w ≠ 0 := by
    rw [hw, map_smul]
    exact smul_ne_zero hγ hpair
  have hsdh : IsSDHPair gpk ⟨ψ A₁Star, x₁⟩ := by
    simpa only [mkMemberKey, hψA] using isSDHPair_mkMemberKey gpk γ x₁ hw hγx₁
  have hsym : gpk.pair gpk.g₁ A₁Star = gpk.pair (ψ A₁Star) gpk.g₂ := by
    rw [hψA, hA₁, map_smul, map_smul, LinearMap.smul_apply]
  have hpair' : gpk.pair (ψ A₁Star) A₁Star ≠ 0 := by
    rw [hψA, hA₁, map_smul, map_smul, LinearMap.smul_apply]
    exact smul_ne_zero (inv_ne_zero hγx₁) (smul_ne_zero (inv_ne_zero hγx₁) hpair)
  have hpw' : gpk.pair (ψ A₁Star) (gpk.g₂ - x₁ • A₁Star) ≠ 0 := by
    have hsub : gpk.g₂ - x₁ • A₁Star = γ • A₁Star := by
      rw [← hrev]
      module
    rw [hsub, map_smul]
    exact smul_ne_zero hγ hpair'
  exact ⟨hpair, hpw, hψ, hsdh, hsym, hpair', hpw'⟩

/-- Under left non-degeneracy of `pair · g₂` and right non-degeneracy of `pair g₁ ·`, every token
accepted by `ValidRevocationToken` uniquely equals the honest SDH revocation token
`A₁* = (γ + x₁)⁻¹ • g₂` (ruling out any forged token, including `x₁⁻¹ • g₂`). -/
theorem eq_smul_of_validRevocationToken [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (ψ : G₂ →ₗ[ZMod q] G₁) (γ x₁ : ZMod q) (hw : gpk.w = γ • gpk.g₂)
    (hndL : ∀ a : G₁, gpk.pair a gpk.g₂ = 0 → a = 0)
    (hndR : ∀ b : G₂, gpk.pair gpk.g₁ b = 0 → b = 0)
    (A₁Star : G₂) (htok : ValidRevocationToken gpk ψ A₁Star x₁) :
    γ + x₁ ≠ 0 ∧
      ψ A₁Star = (γ + x₁)⁻¹ • gpk.g₁ ∧
      A₁Star = (γ + x₁)⁻¹ • gpk.g₂ ∧
      (γ + x₁) • A₁Star = gpk.g₂ := by
  obtain ⟨hpair, -, -, hsdh, hsym, -, -⟩ := htok
  have hγx₁ : γ + x₁ ≠ 0 := fun h0 =>
    not_isSDHPair_of_add_eq_zero gpk γ hw hpair ⟨ψ A₁Star, x₁⟩ h0 hsdh
  have hψA : ψ A₁Star = (γ + x₁)⁻¹ • gpk.g₁ :=
    congrArg MemberSecretKey.A (eq_mkMemberKey_of_isSDHPair gpk γ hw hndL ⟨ψ A₁Star, x₁⟩ hγx₁ hsdh)
  have hker : gpk.pair gpk.g₁ (A₁Star - (γ + x₁)⁻¹ • gpk.g₂) = 0 := by
    rw [map_sub, hsym, hψA, map_smul, map_smul, LinearMap.smul_apply, sub_self]
  have hA₁ : A₁Star = (γ + x₁)⁻¹ • gpk.g₂ := sub_eq_zero.mp (hndR _ hker)
  have hrev : (γ + x₁) • A₁Star = gpk.g₂ := by
    rw [hA₁, ← mul_smul, mul_inv_cancel₀ hγx₁, one_smul]
  exact ⟨hγx₁, hψA, hA₁, hrev⟩

/-- Any revocation token satisfying `x₁ • A₁* = g₂` (in particular the publicly computable token
`A₁* = x₁⁻¹ • g₂` for `x₁ ≠ 0` that would set `ŵ = 0`) is rejected unconditionally by both
`revokeGroupPublicKey` and `revokeMemberKey`. -/
theorem revoke_rejects_zero_w_token [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) (hzero : x₁ • A₁Star = gpk.g₂) :
    ¬ ValidRevocationToken gpk ψ A₁Star x₁ ∧
      revokeGroupPublicKey gpk ψ A₁Star x₁ = none ∧
      ∀ sk : MemberSecretKey G₁ q, revokeMemberKey gpk ψ A₁Star x₁ sk = none := by
  have hnot : ¬ ValidRevocationToken gpk ψ A₁Star x₁ := fun htok =>
    htok.2.2.2.2.2.2 (by rw [hzero, sub_self, map_zero])
  exact ⟨hnot, (revokeGroupPublicKey_eq_none_iff gpk ψ A₁Star x₁).mpr hnot,
    fun sk => (revokeMemberKey_eq_none_iff gpk ψ A₁Star x₁ sk).mpr (Or.inl hnot)⟩

/-- Revocation correctness ([BonehBoyenShacham2004], §6, p. 13): given a valid issuer key
`w = γ • g₂` (`γ ≠ 0`), non-degenerate base pairing `e(g₁, g₂) ≠ 0`, homomorphism `ψ : G₂ →ₗ G₁`
with `ψ g₂ = g₁`, and honest revocation token `(A₁*, x₁)` satisfying `(γ + x₁) • A₁* = g₂`,
`revokeGroupPublicKey` returns `some gpk'` preserving `ψ ĝ₂ = ĝ₁`, `ŵ = γ • ĝ₂`,
`e(ĝ₁, ĝ₂) ≠ 0`, and `e(ĝ₁, ŵ) ≠ 0`, and every unrevoked member `(A, x)` with
`(γ + x) • A = g₁` and `x ≠ x₁` updates via `revokeMemberKey` to `some sk'` satisfying
`sk'.x = sk.x`, `(γ + sk'.x) • sk'.A = ĝ₁` (allowing sequential revocations to chain directly),
and `IsSDHPair` for `gpk'`. -/
theorem revoke_isSDHPair [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q)
    (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ gpk.g₂ = gpk.g₁)
    (γ x₁ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hγ : γ ≠ 0)
    (hpair : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (A₁Star : G₂) (hrev : (γ + x₁) • A₁Star = gpk.g₂)
    (sk : MemberSecretKey G₁ q) (hmem : (γ + sk.x) • sk.A = gpk.g₁) (hne : sk.x ≠ x₁) :
    ∃ gpk' : GroupPublicKey G₁ G₂ GT q,
      revokeGroupPublicKey gpk ψ A₁Star x₁ = some gpk' ∧
        ψ gpk'.g₂ = gpk'.g₁ ∧
        gpk'.w = γ • gpk'.g₂ ∧
        gpk'.pair gpk'.g₁ gpk'.g₂ ≠ 0 ∧
        gpk'.pair gpk'.g₁ gpk'.w ≠ 0 ∧
        ∃ sk' : MemberSecretKey G₁ q,
          revokeMemberKey gpk ψ A₁Star x₁ sk = some sk' ∧
            sk'.x = sk.x ∧
            (γ + sk'.x) • sk'.A = gpk'.g₁ ∧
            IsSDHPair gpk' sk' := by
  have htok := validRevocationToken_of_smul gpk ψ hψ γ x₁ hw hγ hpair A₁Star hrev
  let gpk' : GroupPublicKey G₁ G₂ GT q :=
    { g₁ := ψ A₁Star, g₂ := A₁Star, h := gpk.h, u := gpk.u, v := gpk.v,
      w := gpk.g₂ - x₁ • A₁Star, pair := gpk.pair }
  have hgpk' : revokeGroupPublicKey gpk ψ A₁Star x₁ = some gpk' :=
    (revokeGroupPublicKey_eq_some_iff gpk ψ A₁Star x₁ gpk').mpr ⟨htok, rfl⟩
  have hw' : gpk.g₂ - x₁ • A₁Star = γ • A₁Star := by
    rw [← hrev]
    module
  have hψA : (γ + x₁) • ψ A₁Star = gpk.g₁ := by rw [← map_smul, hrev, hψ]
  let sk' : MemberSecretKey G₁ q := ⟨(sk.x - x₁)⁻¹ • (ψ A₁Star - sk.A), sk.x⟩
  have hsome : revokeMemberKey gpk ψ A₁Star x₁ sk = some sk' := by
    rw [revokeMemberKey, ite_eq_left ⟨htok, hne⟩]
  have hscale : (γ + sk.x) • sk'.A = ψ A₁Star := by
    change (γ + sk.x) • ((sk.x - x₁)⁻¹ • (ψ A₁Star - sk.A)) = ψ A₁Star
    have hsplit : (γ + sk.x) • (ψ A₁Star - sk.A) = (sk.x - x₁) • ψ A₁Star := by
      have hdecomp : (γ + sk.x) • ψ A₁Star = (γ + x₁) • ψ A₁Star + (sk.x - x₁) • ψ A₁Star := by
        module
      rw [smul_sub, hdecomp, hψA, hmem]
      module
    rw [smul_comm, hsplit, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  refine ⟨gpk', hgpk', rfl, hw', htok.2.2.2.2.2.1, htok.2.2.2.2.2.2, sk', hsome, rfl, hscale, ?_⟩
  dsimp only [IsSDHPair, gpk']
  rw [hw', ← add_smul, map_smul, ← LinearMap.smul_apply, ← map_smul]
  exact congrArg (fun a => gpk.pair a A₁Star) hscale

end Algebra

/-! ### 6. Concrete Non-Vacuous End-to-End Witness (`q = 7`) -/

private example :
    let pair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
    let gmsk : ManagerSecretKey 7 := ⟨2, 3⟩
    let xs : Fin 2 → ZMod 7 := ![1, 2]
    let gpk : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
      mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4
    let gsk : Fin 2 → MemberSecretKey (ZMod 7) 7 := fun i => mkMemberKey (1 : ZMod 7) 4 (xs i)
    let H : ℕ → LinearCiphertext (ZMod 7) → SDHCommit (ZMod 7) (ZMod 7) → ZMod 7 :=
      fun m ct R => (m : ZMod 7) + ct.T₁ + ct.T₂ + ct.T₃ + R.1 0 + R.2
    let r : Fin 5 → ZMod 7 := ![1, 3, 2, 4, 5]
    let σ₀ := signWithCoins gpk H (gsk 0) 42 2 3 r
    let σ₁ := signWithCoins gpk H (gsk 1) 42 5 1 r
    let s1 : Fin 5 → ZMod 7 := r + (1 : ZMod 7) • proverWitness (gsk 0) 2 3
    let s2 : Fin 5 → ZMod 7 := r + (2 : ZMod 7) • proverWitness (gsk 0) 2 3
    let e := protocol1ExtractSDH gpk (Function.Embedding.refl (ZMod 7))
      σ₀.ct (sdhLinearMap gpk σ₀.ct r) 1 s1 2 s2
    let A₁Star : ZMod 7 := (4 + 2 : ZMod 7)⁻¹
    let gpkRev : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
      { g₁ := A₁Star, g₂ := A₁Star, h := gpk.h, u := gpk.u, v := gpk.v,
        w := gpk.g₂ - (2 : ZMod 7) • A₁Star, pair := pair7 }
    (keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4 xs).isSome = true ∧
      ValidManagerKey gpk gmsk ∧
      IsSDHPair gpk (gsk 0) ∧
      IsSDHPair gpk (gsk 1) ∧
      (gsk 0).A ≠ (gsk 1).A ∧
      verifyBool gpk H 42 σ₀ = true ∧
      verifyBool gpk H 42 σ₁ = true ∧
      verifyBool gpk H 43 σ₀ = false ∧
      openMemberIdx gpk gmsk H (fun j => (gsk j).A) 42 σ₀ = some 0 ∧
      openMemberIdx gpk gmsk H (fun j => (gsk j).A) 42 σ₁ = some 1 ∧
      openSig gpk gmsk H 43 σ₀ = none ∧
      e.sk = gsk 0 ∧
      ValidRevocationToken gpk LinearMap.id A₁Star 2 ∧
      (revokeGroupPublicKey gpk LinearMap.id A₁Star 2).isSome = true ∧
      revokeMemberKey gpk LinearMap.id A₁Star 2 (gsk 1) = none ∧
      revokeMemberKey gpk LinearMap.id A₁Star 2 (gsk 0) = some ⟨4, 1⟩ ∧
      IsSDHPair gpkRev ⟨4, 1⟩ ∧
      verifyBool gpkRev H 42 (signWithCoins gpkRev H ⟨4, 1⟩ 42 2 3 r) = true := by
  decide +kernel

/-- Negative statistical witness (`q = 7`): every real Protocol 1 ciphertext for member `0` decrypts
to `sk0.A` under `gmsk`, whereas `protocol1FullSimDist` supports transcripts (including
`linEncrypt gpk 0 0 0`) whose ciphertext decrypts away from `sk0.A` yet pass `verify` under
programmed `H`, illustrating that Lemma 4.3 requires the unproved computational DLIN hop rather
than statistical equivalence. -/
private example :
    let pair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
    let gmsk : ManagerSecretKey 7 := ⟨2, 3⟩
    let xs : Fin 2 → ZMod 7 := ![1, 2]
    let gpk : GroupPublicKey (ZMod 7) (ZMod 7) (ZMod 7) 7 :=
      mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4
    let sk0 : MemberSecretKey (ZMod 7) 7 := mkMemberKey (1 : ZMod 7) 4 (xs 0)
    (∀ α β : ZMod 7, linDecrypt gmsk (linEncrypt gpk sk0.A α β) = sk0.A) ∧
      ∃ tr ∈ (protocol1FullSimDist gpk (.refl (ZMod 7))).support,
        linDecrypt gmsk tr.ct ≠ sk0.A ∧
          verify gpk (fun (_ : ℕ) _ _ => tr.challenge) 42
            ⟨tr.ct, tr.challenge, tr.response⟩ := by
  have h30 : (3 : ZMod 7) ≠ 0 := by decide
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  have hpair : (LinearMap.mul (ZMod 7) (ZMod 7)) 1 1 ≠ 0 := by decide
  have hpw : (LinearMap.mul (ZMod 7) (ZMod 7)) 1 ((4 : ZMod 7) • (1 : ZMod 7)) ≠ 0 := by decide
  have h0A : (0 : ZMod 7) ≠ (mkMemberKey (q := 7) (1 : ZMod 7) 4 1).A := by decide +kernel
  intro pair7 gmsk xs gpk sk0
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hvalid : ValidManagerKey gpk gmsk :=
    validManagerKey_mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4 h30 h20 h30
  refine ⟨fun α β => linDecrypt_linEncrypt gpk gmsk hvalid _ α β, ?_⟩
  obtain ⟨Rs, hRs⟩ :=
    (protocol1Simulate gpk (.refl (ZMod 7)) (linEncrypt gpk 0 0 0) 0).support_nonempty
  have hmem : (⟨linEncrypt gpk 0 0 0, Rs.1, 0, Rs.2⟩ :
      Protocol1Transcript (ZMod 7) (ZMod 7) (ZMod 7) 7) ∈
      (protocol1FullSimDist gpk (.refl (ZMod 7))).support := by
    simp only [protocol1FullSimDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff,
      true_and]
    exact ⟨0, 0, 0, 0, Rs, hRs, rfl⟩
  refine ⟨⟨linEncrypt gpk 0 0 0, Rs.1, 0, Rs.2⟩, hmem, ?_,
    verify_of_mem_support_protocol1FullSimDist gpk hpair hpw hmem _ 42 rfl⟩
  rw [linDecrypt_linEncrypt gpk gmsk hvalid 0 0 0]
  exact h0A

end Cslib.Crypto.Protocols.BBS04GroupSig
