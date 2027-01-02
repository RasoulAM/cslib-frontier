/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedPasswordHash

/-!
# Collected results: Salted password hashing and multi-user resistance in AI-ROM and BF-ROM
-/

register_result "airom-salted-password-hash" where
  title := "BF-ROM and AI-ROM multi-user salted password hashing and unsalted rainbow-table \
    separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.bfrom_saltedMultiUserPwd_le,
    Cslib.Crypto.AIROM.bfrom_saltedMultiUserPwdPreimg_le,
    Cslib.Crypto.AIROM.bfrom_saltedPwdInv_le,
    Cslib.Crypto.AIROM.bfrom_saltedPwdInvPreimg_le,
    Cslib.Crypto.AIROM.airom_saltedMultiUserPwd_le,
    Cslib.Crypto.AIROM.airom_saltedMultiUserPwd_le_two,
    Cslib.Crypto.AIROM.airom_saltedMultiUserPwdPreimg_le,
    Cslib.Crypto.AIROM.airom_saltedMultiUserPwdPreimg_le_two,
    Cslib.Crypto.AIROM.airom_saltedPwdInv_le,
    Cslib.Crypto.AIROM.airom_saltedPwdInv_le_two,
    Cslib.Crypto.AIROM.airom_saltedPwdInvPreimg_le,
    Cslib.Crypto.AIROM.airom_saltedPwdInvPreimg_le_two,
    Cslib.Crypto.AIROM.negligible_airom_saltedMultiUserPwd,
    Cslib.Crypto.AIROM.negligible_airom_saltedMultiUserPwdPreimg,
    Cslib.Crypto.AIROM.succProbability_unsaltedRainbowTable_preimg_eq_one,
    Cslib.Crypto.AIROM.succProbability_unsaltedRainbowTable_exact_uniform_ge,
    Cslib.Crypto.AIROM.salted_vs_unsalted_pwdhash_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdPreimgExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvExp,
    Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvPreimgExp,
    Cslib.Crypto.AIROM.isQueryBounded_unsaltedRainbowTableAdversary
  ]
  review := .recorded
  scope := "Original formalization of per-user salted password hashing H(a_j, pw_j) for a finite \
    user set U with independent uniform public salts a_j <- K and independent passwords pw_j <- D \
    drawn from an arbitrary distribution D : ProbComp PW with pointwise mass at most pMax \
    (min-entropy at least -log2 pMax). Defines both single-user and multi-user (crack any user \
    given the full salted password file j |-> (a_j, H(a_j, pw_j))) games for exact password \
    recovery (pw* = pw_{j*}) and hash-preimage cracking (H(a_{j*}, pw*) = H(a_{j*}, pw_{j*})). \
    In the (P, T)-BF-ROM, a planting coupling and cylinder-acceptance induction prove \
    |U| * P / |K| + |U| * (|U| - 1) / (2 * |K|) + (T + 1) * pMax for exact recovery and an \
    additional (T + 1) / |Out| for hash-preimage cracking, with single-user specializations \
    P / |K| + (T + 1) * pMax (+ (T + 1) / |Out|). Presampling lifts give concrete (S, T)-AI-ROM \
    bounds for all slack : R without unneeded DecidableEq assumptions, plus asymptotic Negligible \
    theorems for polynomially bounded (|U|, T), negligible pMax, and super-polynomial advice S \
    satisfying (S n + 1) * 2 ^ n <= |K n| (and additionally 2 ^ n <= |Out n| for \
    negligible_airom_saltedMultiUserPwdPreimg). Finally, unsaltedRainbowTableAdversary is a T = 0 \
    full Out -> PW inverse table (|PW|^|Out| <= 2^S) in S advice bits that cracks any user with \
    probability 1 for hash preimages and at least (|Out| / |PW|) * (1 - (1 - 1 / |Out|)^|PW|) \
    for uniform exact recovery, yielding salted_vs_unsalted_pwdhash_separation on \
    PW = BitString 5, Out = BitString 6, K = BitString 16, S = 320, T = 0 (>= 3/4 unsalted vs \
    < 1/4 salted)."
