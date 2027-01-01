/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.AIROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Separation

/-!
# Salted Two-Round Bellare-Rogaway OAEP PKE in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted two-round Bellare-Rogaway Optimal Asymmetric Encryption
Padding (`OAEP`) formalization over an abstract keyed trapdoor bijection family
`f : PK -> (BitString k0 x BitString (mLen + k1)) Equiv (BitString k0 x BitString (mLen + k1))`
with two domain-separated random oracles `G(a, Sum.inl (pk, r))` and `H(a, Sum.inr (pk, s))`:

* `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Defs`: domain-separated oracle types, two-round
  OAEP Feistel bijection (`saltedOAEPFeistel`), encryption/decryption (`saltedOAEPEnc`,
  `saltedOAEPDec`) with exact correctness (`saltedOAEPDec_enc`), IND$-CPA and left-vs-right
  IND-CPA experiments/games, the explicit trapdoor-free full-domain OWF inverter reduction
  (`saltedOAEPInverter`), the OWF inversion experiment (`saltedOAEPOwfInvertExperiment`), the
  game wrappers (`saltedOAEPOwfInvertGame`, `saltedOAEPRomOwfInvertGame`), and query-budget bounds
  (`isQueryBounded_saltedOAEPInverter`, etc.).
* `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.BFROM`: concrete `(P, T)`-`BF-ROM` and junk-free
  pure-ROM (`P = 0`) IND$-CPA and LR IND-CPA reductions (`bfrom_saltedOAEPRealUniform_le`,
  `bfrom_saltedOAEPLR_le`, `rom_saltedOAEPRealUniform_le`, `rom_saltedOAEPLR_le`) stating their OWF
  inversion bound via `saltedOAEPOwfInvertGame` / `saltedOAEPRomOwfInvertGame`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.AIROM`: junk-free pure-ROM (`S = 0`) corollaries
  and concrete `(S, T)`-`AI-ROM` / asymptotic `Negligible` intermediate reduction steps
  (`airom_saltedOAEPRealUniform_le_of_owf_le`, `airom_saltedOAEPLR_le_of_owf_le`,
  `negligible_airom_saltedOAEPRealUniform_of_owf_le`, `negligible_airom_saltedOAEPLR_of_owf_le`)
  conditioned on `saltedOAEPOwfInvertGame` / `saltedOAEPRomOwfInvertGame` (wrapping
  `saltedOAEPInverter` without an efficiency certificate; `AIROMAdversary` is computationally
  unbounded, so computational OWF IND-CPA security remains open).
* `CslibFrontier.Crypto.Models.AIROM.SaltedOAEP.Separation`: zero-RO-query unsalted (`Salt = Unit`)
  preprocessing attack (`unsaltedOAEPTableAdversary`, for any message length `mLenPred + 1 >= 1`,
  achieving exact advantage `1 - 1 / 2 ^ (k1 + 1)` in IND$-CPA and `1` in left-vs-right IND-CPA),
  concrete salted-vs-unsalted separation witness (`salted_vs_unsalted_oaep_separation`), and closed
  non-vacuity witnesses at `T = 0` and `T = 1`.
-/
