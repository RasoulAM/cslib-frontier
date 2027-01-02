/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Collision
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Preimage
public import CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Separation

/-!
# Salted Domain-Separated Binary Tree Hash Security in the `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Defs`: domain-separated compression input
  `TreeInput`, pure and oracle-query evaluation of the depth-`d` salted binary Merkle tree hash
  (`treeHash`, `merkleNodeM`, `merkleTreeRootM`, `treeHashEvalM`), collision and random-target
  preimage experiments and `AI-ROM` games, and exact query bounds valid at all depths including
  `d = 0`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Collision`: deterministic recursive
  `2 * (2 ^ d - 1)`-query collision extractor, concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM`
  collision-resistance bounds reduced to `SaltedCollision`, and asymptotic `Negligible` lift
  without a redundant `2 ^ n <= |K n|` assumption.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Preimage`: concrete `(P, T)`-`BF-ROM`
  salted compression preimage bound `P / (|K| * |X|) + (T + 1) / |X|`, tree-hash preimage
  reduction, `(S, T)`-`AI-ROM` presampling lifts, and asymptotic `Negligible` lift without a
  redundant `2 ^ n <= |K n|` assumption.
* `CslibFrontier.Crypto.Models.AIROM.SaltedTreeHash.Separation`: zero-query unsalted
  (`K = Unit`) preprocessing breaks for collision and preimage resistance, concrete
  salted-vs-unsalted separation witnesses (`>= 1 / 2` vs `< 1 / 4`), and closed non-vacuity and
  boundary examples strictly below `1` exercising `T >= 1`, `P = 0`, `T = 0`, and `d = 0`.
-/
