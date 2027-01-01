/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedMerkle

/-!
# Collected results: salted Merkle-tree position binding in the `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-merkle-binding" where
  title := "Salted Merkle-tree position binding in the BF-ROM and AI-ROM, with an unsalted \
    zero-query separation"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedMerkle.isQueryBounded_extractMerkleCollisionM,
    Cslib.Crypto.AIROM.SaltedMerkle.extractMerkleCollision_spec,
    Cslib.Crypto.AIROM.SaltedMerkle.bfrom_saltedMerkleBind_le,
    Cslib.Crypto.AIROM.SaltedMerkle.airom_saltedMerkleBind_le,
    Cslib.Crypto.AIROM.SaltedMerkle.airom_saltedMerkleBind_le_two,
    Cslib.Crypto.AIROM.SaltedMerkle.negligible_airom_saltedMerkleBind,
    Cslib.Crypto.AIROM.SaltedMerkle.succProbability_saltedMerkleLeafBind_le_bind,
    Cslib.Crypto.AIROM.SaltedMerkle.succProbability_unsaltedMerkleBind_eq_one,
    Cslib.Crypto.AIROM.SaltedMerkle.succProbability_unsaltedMerkleLeafBind_ge,
    Cslib.Crypto.AIROM.SaltedMerkle.salted_vs_unsalted_merkle_separation
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedMerkle.run_extractMerkleCollisionM,
    Cslib.Crypto.AIROM.SaltedMerkle.isQueryBounded_saltedMerkleBindExp,
    Cslib.Crypto.AIROM.SaltedMerkle.isQueryBounded_unsaltedMerkleBindAdversary
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) of depth-d salted \
    binary Merkle-tree position binding for a compression oracle H : K x (X x X) -> X in this \
    library's BF-ROM / AI-ROM presampling framework, reusing MerkleIndex. Proves a deterministic \
    2 * d-query collision extractor \
    (isQueryBounded_extractMerkleCollisionM, extractMerkleCollision_spec), the concrete \
    (P, T)-BF-ROM opening-binding bound P / |K| + (T + 2 * d + 1)^2 / |X| via a private reduction \
    to SaltedCollision.bfrom_saltedRoCollision_le, concrete (S, T)-AI-ROM presampling lifts \
    (general slack and regime (S + slack) * (T + 2 * d) <= P), an asymptotic Negligible \
    corollary for polynomially bounded (S, T, d) with 2^n <= |K n| and 2^n <= |X n|, monotonicity \
    from leaf-binding to opening-binding, unsalted (K = Unit) zero-query breaks with \
    probability 1 (opening-binding) and at least 1 - (1 - 1 / |X|) ^ |X| >= 1 / 2 (leaf-binding) \
    for 1 < |X|, 1 <= d, and |X|^4 <= 2^S, and a concrete separation at d = 1, X = BitString 8, \
    K = BitString 12, S = 32, T = 0 (= 1 unsalted opening-bind and >= 1/2 unsalted leaf-bind vs \
    < 1/4 salted)."
