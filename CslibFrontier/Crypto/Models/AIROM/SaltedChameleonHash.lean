/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Separation

/-!
# Salted Random-Oracle Chameleon Hash in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the discrete-log / Pedersen-style salted random-oracle chameleon hash
(trapdoor hash) formalization over a `ZMod q`-module `G` with public key `pk = sk * g`, salted
hash-to-scalar `e = H (a, (pk, m))`, evaluation `chHash H g a pk m r = r * g + e * pk`, and
trapdoor collision finder `chForge H g a sk m r m' = r + (H (a, (pk, m)) - H (a, (pk, m'))) * sk`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Defs`: scheme records, exact trapdoor
  collision correctness (`chHash_chForge`), groupoid laws and uniqueness (`chForge_self`,
  `chForge_comp`, `chForge_unique`), exact trapdoor randomness uniformity and opening
  indistinguishability (`uniform_map_chForge`, `eval_chForge_pair_eq`), algebraic discrete-log
  extraction (`chExtract_eq_of_nontrivial_coll`, `chExtract_eq_of_coll`), experiments/games
  (`chRoCollExp`, `chRoCollGame`, `chCollExp`, `chCollGame`, `chDLGame`), and query bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Reduction`: unconditional `(P, T)`-
  `BF-ROM` salted RO-collision bound (`bfrom_chRoColl_le`, reusing `SaltedCollision`),
  unconditional `T = 0` bounds (`bfrom_chColl_zero_le`, `bfrom_chDLGame_zero_le`), non-degeneracy
  check (`succProbability_chDLGame_const_one_empty`), and factor-`1` DL-extraction split
  (`bfrom_chColl_le_of_dlog_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Bounds`: unconditional RO-collision and
  `T = 0` `AI-ROM` bounds, conditional full collision-resistance `AI-ROM` reduction steps
  (`1 <= P`, factor-2, balanced square-root, junk-free `S = 0` pure-ROM), sharp
  `Filter.Eventually` `Negligible` lifts, and closed `T = 1` non-vacuity witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedChameleonHash.Separation`: zero-RO-query unsalted
  preprocessing collision break (`succProbability_unsaltedChCollAdversary_eq_one`) and
  unconditional concrete `ZMod 17` salted-vs-unsalted separation witness
  (`salted_vs_unsalted_chameleon_hash_separation`).
-/
