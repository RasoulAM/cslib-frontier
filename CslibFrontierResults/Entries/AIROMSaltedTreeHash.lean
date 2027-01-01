/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Collision
import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Preimage
import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Separation

/-!
# Collected results: Salted domain-separated binary tree hash in `BF-ROM` and `AI-ROM`
-/

register_result "airom-salted-treehash-defs" where
  title := "Salted domain-separated binary tree hash definitions and query bounds"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTreeHash.treeHash_zero,
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_merkleNodeM,
    Cslib.Crypto.AIROM.SaltedTreeHash.run_merkleNodeM,
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_treeHashEvalM,
    Cslib.Crypto.AIROM.SaltedTreeHash.run_treeHashEvalM,
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_saltedTreeCollExp,
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_saltedTreePreimgExp
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_merkleTreeRootM,
    Cslib.Crypto.AIROM.SaltedTreeHash.run_merkleTreeRootM
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) defining a fixed-depth d \
    domain-separated salted binary Merkle tree hash over 2^d message blocks using a compression \
    oracle H : K x TreeInput X -> X that separates internal two-child nodes (node l r) from the \
    root finalization step (root digest), reusing merkleNode and merkleTreeRoot from MerkleIndex. \
    Defines pure and oracle-program evaluation (treeHash, merkleNodeM, merkleTreeRootM, \
    treeHashEvalM), collision and random-target preimage experiments and AI-ROM games, and exact \
    query bounds (2^d per hash evaluation, T + 2 * 2^d collision, T + 2^d preimage) valid at all \
    depths including d = 0."

register_result "airom-salted-treehash-collision" where
  title := "Salted tree-hash collision resistance in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_extractTreeCollisionM,
    Cslib.Crypto.AIROM.SaltedTreeHash.extractTreeCollision_spec,
    Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedTreeColl_le,
    Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreeColl_le,
    Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreeColl_le_two,
    Cslib.Crypto.AIROM.SaltedTreeHash.negligible_airom_saltedTreeColl
  ]
  corollaries := [
    Cslib.Crypto.AIROM.SaltedTreeHash.run_extractTreeCollisionM
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving a deterministic \
    recursive 2 * (2^d - 1)-query collision extractor for the depth-d salted binary tree hash, \
    reducing privately to SaltedCollision.bfrom_saltedRoCollision_le to obtain the concrete \
    (P, T)-BF-ROM bound P / |K| + (T + 2 * 2^d - 1)^2 / |X| valid for all P, T, d : Nat, \
    concrete (S, T)-AI-ROM presampling lifts (general slack and regime \
    (S + slack) * (T + 2 * 2^d) <= P), and an asymptotic Negligible corollary for polynomially \
    bounded T and 2^d under Filter.Eventually 2^n <= |X n| and Negligible (S n / |K n|) with no \
    redundant 2^n <= |K n| assumption (handling S n = 0 via the exact P = 0 BF-ROM bound)."

register_result "airom-salted-treehash-preimage" where
  title := "Salted tree-hash random-target preimage resistance in the BF-ROM and AI-ROM"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedRoPreimage_le,
    Cslib.Crypto.AIROM.SaltedTreeHash.bfrom_saltedTreePreimg_le,
    Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreePreimg_le,
    Cslib.Crypto.AIROM.SaltedTreeHash.airom_saltedTreePreimg_le_two,
    Cslib.Crypto.AIROM.SaltedTreeHash.negligible_airom_saltedTreePreimg
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) proving the concrete \
    (P, T)-BF-ROM salted compression random-target preimage bound \
    P / (|K| * |X|) + (T + 1) / |X| on H : K x D -> X, reducing depth-d salted tree-hash \
    random-target preimage resistance directly to it to obtain P / (|K| * |X|) + (T + 2^d) / |X| \
    valid for all P, T, d : Nat, concrete (S, T)-AI-ROM presampling lifts (general slack and \
    regime (S + slack) * (T + 2^d) <= P), and an asymptotic Negligible corollary for polynomially \
    bounded T and 2^d under Filter.Eventually 2^n <= |X n| and Negligible (S n / (|K n| * |X n|)) \
    with no redundant 2^n <= |K n| assumption."

register_result "airom-salted-treehash-separation" where
  title := "Unsalted tree-hash preprocessing breaks and salted-vs-unsalted separations"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_unsaltedTreeCollAdversary,
    Cslib.Crypto.AIROM.SaltedTreeHash.succProbability_unsaltedTreeColl_eq_one,
    Cslib.Crypto.AIROM.SaltedTreeHash.salted_vs_unsalted_treeColl_separation,
    Cslib.Crypto.AIROM.SaltedTreeHash.isQueryBounded_unsaltedTreePreimgAdversary,
    Cslib.Crypto.AIROM.SaltedTreeHash.succProbability_unsaltedTreePreimg_ge,
    Cslib.Crypto.AIROM.SaltedTreeHash.salted_vs_unsalted_treePreimg_separation
  ]
  review := .recorded
  scope := "Original formalization (original := true, sources := []) constructing zero-query \
    preprocessing adversaries against the unsalted (K = Unit) depth-d tree hash for collision \
    resistance (exact probability 1 for 1 <= d, 1 < |X|, |X|^4 <= 2^S) and depth-0 preimage \
    resistance (probability at least 1 - (1 - 1 / |X|)^|X| >= 1 / 2 for |X -> X| <= 2^S), \
    together with concrete salted-vs-unsalted separations (= 1 vs < 1/4 for collision at d = 1, \
    X = BitString 9, K = BitString 12, S = 36, T = 0; >= 1/2 vs < 1/4 for preimage at d = 0, \
    X = BitString 6, K = BitString 12, S = 384, T = 0)."
