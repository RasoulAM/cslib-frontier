/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Reduction
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Separation

/-!
# Salted Random-Oracle Lamport One-Time Signatures in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs`: salted random-oracle Lamport scheme
  (`lamportPk`, `lamportSign`, `lamportVerify`, `lamportVerify_sign`), oracle-query key derivation
  and verification without `Fin.cons`, adaptive `EUF-1-CMA` experiment (`saltedLamportExp`),
  `AI-ROM` game (`saltedLamportGame`), and exact query bound `2 * T + 3 * L`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Reduction`: unconditional information-theoretic
  `(P, T)`-`BF-ROM` `EUF-1-CMA` bound (`bfrom_saltedLamport_le`) for `L >= 1` (and `<= 1` when
  `L = 0`), valid for all `L, P, T : Nat`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Bounds`: concrete `(S, T)`-`AI-ROM` bounds
  (`airom_saltedLamport_le`, `airom_saltedLamport_le_two`, `airom_saltedLamport_le_sqrt`),
  junk-free pure-ROM `S = 0` corollary (`airom_saltedLamport_le_of_advice_zero`), and asymptotic
  `Negligible` security (`negligible_airom_saltedLamport`) without a redundant `|Salt|` lower
  bound.
* `CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Separation`: zero-RO-query unsalted
  (`Salt = Unit`) probability-`1` break, concrete separation witness (`= 1` vs `< 1 / 4`), and
  closed non-vacuity and boundary examples (`L = 0`, `P = 0`, `T = 0`, `T = 1`, `S = 0`).
-/
