/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Coupling
public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Engine
public import CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Separation

/-!
# Salted 3-round Luby-Rackoff Feistel PRP security in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the formalization of the salted 3-round Luby-Rackoff Feistel
permutation over `BitString m x BitString m`, keyed by `(a, k) : Salt x K` with domain-separated
round functions `x |-> H (a, k, r, x)` (`r : Fin 3`), in the bit-fixing random oracle model
(`BF-ROM`) and the auxiliary-input random oracle model (`AI-ROM`).

## Submodules

* `CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Defs`: block and oracle types,
  `saltedFeistel3` reusing `Cslib.Crypto.LubyRackoff.feistel3`, inverse symmetry, query simulation
  reusing `LubyRackoff.feistel3ChannelQuery`, adaptive CPA PRP experiments and games, query bounds,
  and zero-block-query equality.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Coupling`: slice-planting coupling reusing
  `SaltedSlice.toPMF_bind_plantOracle`, `SaltedSlice.bfrom_slice_avg_le`, and
  `LubyRackoff.advantage_feistel3RandomRounds_prpIdealExperiment_le`, and the concrete
  `(P, T)`-`BF-ROM` PRP bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Engine`: `(S, T)`-`AI-ROM` presampling lifts
  (general and balanced square-root), asymptotic `Negligible` corollary, and non-vacuity and
  boundary witnesses.
* `CslibFrontier.Crypto.Models.AIROM.SaltedFeistel.Separation`: zero-RO-query, one-block-query
  preprocessing attack on the unsalted (`Salt = Unit`) cipher and concrete separation witness
  (`>= 3 / 4` unsalted vs `< 1 / 4` salted).
-/
