/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.RLWE.MultiKey.BootstrapIndCPAD

/-!
# Collected results: Multi-key collective-refresh RLWE `IND-CPA^D` simulation and separation
-/

section
open Cslib.Crypto.RLWE.MultiKey

register_result "multikey-bootstrap-indcpad-channel" where
  title := "Shared combined mod-q multi-key collective-refresh simulation reduction"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    closeTo_mkRefreshModQDec_ideal_of_view
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Defined in \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BootstrapIndCPAD.lean reusing \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean. Reduces combined mod-q \
    output simulation (mkCombine ct h₀ paired with corrupt coins (u_i, e₀_i)_{i ∈ C}) to \
    message-subtracted share-view simulation for arbitrary n, d, q, η, B₀ and mask law uLaw. \
    Does not cover individual honest mod-q shares, accompanying mod-Q shares h₁_i, or \
    active/malicious corruptions."

register_result "multikey-bgv-bootstrap-indcpad" where
  title := "Adaptive IND-CPA^D statistical-simulation bound, modulus-lift correctness, and exact \
    0-query full-coalition separation for multi-key BGV 1-round collective refresh"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    validMKBGVRefreshPair_eval,
    closeTo_mkBGVRefreshDec_ideal,
    mkBGVRefresh_phase_and_noise_le,
    indCPADAdvantage_mkBGVRefreshScheme_le,
    decQueryBounded_mkBGVRefreshFullCoalitionDistinguisher,
    indCPADAdvantage_mkBGVRefresh_fullCoalition_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Defined in \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BootstrapIndCPAD.lean reusing \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BGVIndCPAD.lean and \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean. Over arbitrary positive \
    moduli P.moduli ℓ (with Nat.Coprime t (P.moduli ℓ) and 0 < t from MKBGVFloodParams), \
    certifies pair preservation under add/neg/mul/modSwitch, per-query simulation within \
    d * (t * x.info.errBd) / (2 * B_u + 1) (with hC guarded on d ≠ 0 → \
    P.moduli lct.info.level ≠ 1 → and he guarded on (t : ZMod q) ≠ 0), accompanying \
    mod-Q phase preservation and bgvDecrypt recovery (with hlv guarded on d ≠ 0 → Q ≠ 1 →, \
    hph and hu on Q ≠ 1 →, hsm on t ≠ 1 →, and hQ on d ≠ 0 → t ≠ 1 →), adaptive \
    q_D-query statistical simulation slack 2 * q_D * (d * (t * P.maxErrBd) / (2 * B_u + 1)) \
    paired with uniformOfFintype_map_mul_coprime (with hC guarded on d ≠ 0 → \
    (∃ ℓ, P.moduli ℓ ≠ 1) → and hs, hr, hfresh, and hksk guarded on (∃ ℓ, P.moduli ℓ ≠ 1) →), \
    and exact 0-query \
    advantage 1 at C = Finset.univ for x₀.msg ≠ x₁.msg. Statistical-simulation step only, not \
    end-to-end computational IND-CPA^D security (enc exposes metadata and Option tag, adversaries \
    are unbounded, dec exposes combined mod-q output plus corrupt coins with fresh independent \
    masks per query in the joint symmetric-key enc model, and joint (h₀, h₁) privacy is out of \
    scope)."

register_result "multikey-bfv-bootstrap-indcpad" where
  title := "Adaptive IND-CPA^D statistical-simulation bound, depth-independent noise reset, and \
    exact 0-query full-coalition separation for multi-key BFV 1-round collective refresh"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    validMKBFVRefreshPair_eval,
    closeTo_mkBFVRefreshDec_ideal,
    mkBFVRefresh_noiseReset_decrypt_eq,
    indCPADAdvantage_mkBFVRefreshScheme_le,
    decQueryBounded_mkBFVRefreshFullCoalitionDistinguisher,
    indCPADAdvantage_mkBFVRefresh_fullCoalition_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Defined in \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BootstrapIndCPAD.lean reusing \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BFVIndCPAD.lean and \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean. Over arbitrary positive \
    modulus q (with no extra [NeZero t] typeclass arguments, deriving it from P.ht), certifies \
    pair preservation under add/neg/mul, per-query simulation within \
    d * (x.errBd + q % t) / (2 * P.smudgeBd + 1) (with hC guarded on d ≠ 0 → q ≠ 1 →, and hph \
    and he guarded on q ≠ 1 →), \
    depth-independent noise reset to bfvRefreshNoiseBound t Q n B₁ = n * B₁ + n * (Q % t) and \
    exact bfvDecrypt recovery (with hph, he, he₀, and hsm guarded on t ≠ 1 →, he₁ guarded on \
    Q ≠ 1 →, and hQ guarded on d ≠ 0 → t ≠ 1 →), \
    adaptive q_D-query statistical simulation slack 2 * q_D * (d * (P.maxErrBd + q % t) / \
    (2 * P.smudgeBd + 1)) (with hC guarded on d ≠ 0 → q ≠ 1 → and hs, hr, hfresh, and hksk \
    guarded on q ≠ 1 →), \
    and exact 0-query advantage 1 at C = Finset.univ \
    for x₀.msg ≠ x₁.msg. Statistical-simulation step only, not end-to-end computational \
    IND-CPA^D security (enc exposes metadata and Option tag, adversaries are unbounded, dec \
    exposes combined mod-q output plus corrupt coins with fresh independent masks per query in \
    the joint symmetric-key enc model, and joint (h₀, h₁) privacy is out of scope)."

register_result "multikey-ckks-bootstrap-indcpad" where
  title := "Adaptive IND-CPA^D statistical-simulation bound, slot-error control, and exact \
    0-query full-coalition separation for multi-key CKKS 1-round collective refresh"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    validMKCKKSRefreshPair_eval,
    closeTo_mkCKKSRefreshDec_ideal,
    mkCKKSRefresh_slot_error_le,
    indCPADAdvantage_mkCKKSRefreshScheme_le,
    decQueryBounded_mkCKKSRefreshFullCoalitionDistinguisher,
    indCPADAdvantage_mkCKKSRefresh_fullCoalition_eq_one
  ]
  review := .recorded
  scope := "Original library formulation (original := true, sources := [], no claim of historical \
    novelty, background references cited in the defining module are context only). Defined in \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/BootstrapIndCPAD.lean reusing \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/CKKSIndCPAD.lean and \
    CslibFrontier/Crypto/Computational/RLWE/MultiKey/Bootstrap.lean. Over arbitrary positive \
    moduli P.moduli ℓ, certifies pair preservation under add/neg/mulRescale, per-query \
    simulation within (2 ^ m * x.info.errBd) / (2 * B_u + 1) (with hC, hph, and he guarded on \
    P.moduli lct.info.level ≠ 1 →), accompanying mod-Q canonical-\
    embedding slot-error bound B_err + 2 ^ m * (n * (B₁ + P.smudgeBd)) and integer noise bound \
    refreshNoiseBound 1 n (x.info.msgBd + x.info.errBd) P.smudgeBd B₁ (with hlv, hph, hu, he₀, \
    and he₁ guarded on Q ≠ 1 →), adaptive q_D-query \
    statistical simulation slack 2 * q_D * ((2 ^ m * P.maxErrBd) / (2 * B_u + 1)) (with hC, hs, \
    hr, hfresh, and hksk guarded on (∃ ℓ, P.moduli ℓ ≠ 1) →), and exact 0-query advantage 1 at \
    C = Finset.univ when a threshold thr \
    separates the coordinate error intervals of x₀ and x₁. Statistical-simulation step only, not \
    end-to-end computational IND-CPA^D security (enc exposes metadata and Option tag, adversaries \
    are unbounded, dec exposes combined mod-q output plus corrupt coins with fresh independent \
    masks per query in the joint symmetric-key enc model, and joint (h₀, h₁) privacy is out of \
    scope)."

end
