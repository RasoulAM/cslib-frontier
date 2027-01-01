/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Separation

/-!
# Salted Full-Domain Hash (`FDH`) Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted Full-Domain Hash formalization over an abstract keyed
trapdoor permutation family `f : PK -> Equiv X X`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Defs`: scheme definitions (`saltedFdhSign`,
  `saltedFdhVerify`, `saltedFdhVerify_sign`), adaptive `q`-signing-query `EUF-CMA` and key-only
  `EUF-KOA` experiments/games, query-count bounds, and the trapdoor-free Bellare-Rogaway
  target-inversion game (`saltedFdhTargetInvertGame`, `saltedFdhKoaTargetInvertGame`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction`: concrete `(P, T)`-`BF-ROM`
  Bellare-Rogaway reductions (`bfrom_saltedFdh_le`, `bfrom_saltedFdhKoa_le`).
* `CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds`: concrete `(S, T)`-`AI-ROM` presampling
  reduction steps (`airom_saltedFdh_le_of_targetInvert_le`,
  `airom_saltedFdh_le_two_of_targetInvert_le`, `airom_saltedFdhKoa_le_of_targetInvert_le`,
  `airom_saltedFdhKoa_le_two_of_targetInvert_le`) and asymptotic `Negligible` reduction steps
  (`negligible_airom_saltedFdh_of_targetInvert_le`,
  `negligible_airom_saltedFdhKoa_of_targetInvert_le`) conditioned on the proof-built
  target-inversion game (computational TDP/OWP EUF-CMA security remains open).
* `CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  preprocessing forgery adversaries and concrete separation witness
  (`salted_vs_unsalted_fdh_separation`).
-/
