/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation

/-!
# Algebraic Core for Threshold BLS Signatures

Lightweight algebraic threshold BLS signature primitives over Shamir secret sharing
(`Shamir.Interpolation`) and Feldman polynomial commitments (`Shamir.Feldman`), with no
random-oracle or probability dependencies. Re-exported by
`CslibFrontier.Crypto.Protocols.Threshold.BLS` and reused by salted threshold signature models
(`CslibFrontier.Crypto.Models.AIROM.SaltedThresholdSig.Defs`).

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig`: pairing verification equation
  `pair sigma g1 = pair h vk` for partial and full BLS signatures.
* `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig`: Lagrange aggregation of coalition partial
  signatures at `0`.

## Main results

* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_honest`,
  `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_iff_eq_smul`: partial and full BLS completeness
  and uniqueness.
* `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_honest`: aggregation of honest partial
  signatures.
* `Cslib.Crypto.Protocols.Threshold.BLS.verifySig_aggregateSig`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifySig`,
  `Cslib.Crypto.Protocols.Threshold.BLS.aggregateSig_eq_of_verifySig_two`: unconditional algebraic
  robustness for arbitrary commitment vectors and cross-coalition signature uniqueness.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.BLS

open Cslib.Crypto.Protocols.SecretSharing

section AlgebraicBLS

variable {F Party G₀ G₁ Gₜ : Type*} [Field F] [Fintype Party]
  [AddCommMonoid G₀] [Module F G₀]
  [AddCommMonoid G₁] [Module F G₁]
  [AddCommMonoid Gₜ] [Module F Gₜ]

/-- Pairing verification equation for both partial and full BLS signatures: given verification key
`vk` (either a per-party key `Feldman.evalCommit C (params.point i)` or the master key `C 0`),
checks `pair σ g₁ = pair h vk`. -/
@[expose] def verifySig (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ vk : G₁) (h σ : G₀) : Prop :=
  pair σ g₁ = pair h vk

/-- Aggregate partial signatures `σ : S → G₀` of a coalition `S` into a full BLS signature via
Lagrange interpolation at `0` in the exponent (`Shamir.Polynomial.lagrangeWeightAtZero`). Takes a
subtype-restricted map `S → G₀` (rather than total `Party → G₀` as in `Shamir.combine`) so only
participating parties supply partial signatures. -/
@[expose] noncomputable def aggregateSig (params : Shamir.Params F Party)
    (S : Finset Party) (σ : S → G₀) : G₀ :=
  ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i • σ i

/-- Completeness: an honest party's partial signature `share_i • h` verifies against its
Feldman-derived public verification key
`Feldman.evalCommit (Feldman.commit params g₁ r s) (params.point i)`. -/
theorem verifySig_honest (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (s : F) (i : Party)
    (h : G₀) :
    verifySig pair g₁ (Shamir.Feldman.evalCommit (Shamir.Feldman.commit params g₁ r s)
      (params.point i)) h (Shamir.share params r s i • h) := by
  rw [verifySig, Shamir.Feldman.evalCommit_commit, LinearMap.map_smul₂, map_smul]

/-- Signature uniqueness: when `σ ↦ pair σ g₁` is injective (e.g. via
`PairingGroupFamily.pair_right_generator_injective`) and `vk = s • g₁`, `σ` passes `verifySig`
iff `σ = s • h`. -/
theorem verifySig_iff_eq_smul {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) {vk : G₁} {s : F} (hvk : vk = s • g₁)
    (h σ : G₀) :
    verifySig pair g₁ vk h σ ↔ σ = s • h := by
  constructor
  · intro hver
    refine hpair ?_
    dsimp only
    rw [verifySig] at hver
    rw [hver, hvk, map_smul, LinearMap.map_smul₂]
  · rintro rfl
    rw [verifySig, hvk, LinearMap.map_smul₂, map_smul]

/-- Aggregating honest partial signatures over any authorized coalition `S` yields `s • h`. -/
theorem aggregateSig_honest (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (s : F) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) :
    aggregateSig params S (fun i : S => Shamir.share params r s i • h) = s • h :=
  Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r s hS h

/-- Unconditional algebraic robustness: for *any* commitment vector `C` (without assuming an honest
dealing) and any authorized coalition `S`, aggregating verified partial signatures always produces
a signature verifying under the master public key `C 0`. -/
theorem verifySig_aggregateSig
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (params : Shamir.Params F Party)
    (C : Fin (params.threshold + 1) → G₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifySig pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ i)) :
    verifySig pair g₁ (C 0) h (aggregateSig params S σ) := by
  rw [verifySig, aggregateSig, map_sum, LinearMap.sum_apply]
  calc ∑ i : S,
        pair (Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i • σ i) g₁
      = ∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i •
            pair h (Shamir.Feldman.evalCommit C (params.point i.val)) :=
        Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul₂, hver i]
    _ = pair h (∑ i : S,
          Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) i •
            Shamir.Feldman.evalCommit C (params.point i.val)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun _ _ => (map_smul ..).symm
    _ = pair h (C 0) := by
        rw [← Shamir.Feldman.commit_zero_eq_sum_lagrangeWeightAtZero_smul_evalCommit params C hS]

/-- Signature uniqueness: when `σ ↦ pair σ g₁` is injective and `C 0 = s • g₁`, any authorized
coalition `S` with verified partial signatures aggregates to the unique BLS signature `s • h`,
independent of `S`. -/
theorem aggregateSig_eq_of_verifySig
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {s : F} (hC0 : C 0 = s • g₁) {S : Finset Party} (hS : Shamir.authorized params S)
    (h : G₀) (σ : S → G₀)
    (hver : ∀ i : S, verifySig pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ i)) :
    aggregateSig params S σ = s • h :=
  (verifySig_iff_eq_smul hpair hC0 h _).mp
    (verifySig_aggregateSig pair g₁ params C hS h σ hver)

/-- Cross-coalition signature uniqueness: when `σ ↦ pair σ g₁` is injective, even without knowing
the discrete logarithm of `C 0`, any two authorized coalitions `S₁` and `S₂` with verified partial
signatures against the same commitment vector `C` aggregate to the same signature. -/
theorem aggregateSig_eq_of_verifySig_two
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G₁)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (h : G₀) (σ₁ : S₁ → G₀) (σ₂ : S₂ → G₀)
    (hver₁ : ∀ i : S₁, verifySig pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ₁ i))
    (hver₂ : ∀ i : S₂, verifySig pair g₁ (Shamir.Feldman.evalCommit C (params.point i.val)) h
      (σ₂ i)) :
    aggregateSig params S₁ σ₁ = aggregateSig params S₂ σ₂ :=
  hpair ((verifySig_aggregateSig pair g₁ params C hS₁ h σ₁ hver₁).trans
    (verifySig_aggregateSig pair g₁ params C hS₂ h σ₂ hver₂).symm)

end AlgebraicBLS

end Cslib.Crypto.Protocols.Threshold.BLS
