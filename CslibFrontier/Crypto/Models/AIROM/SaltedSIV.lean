/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.IntCtxt
public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE
public import CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Separation

/-!
# Salted Deterministic SIV Misuse-Resistant AEAD in `BF-ROM` and `AI-ROM`

Umbrella module re-exporting the salted deterministic Synthetic IV (SIV) formalization:

* `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Defs`: domain-separated random oracle SIV
  primitives, `NonceCipher` instance, correctness/tidiness, query-bounded oracle implementations,
  and INT-CTXT and real-or-random MRAE (nonce-free DAE) experiments.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.IntCtxt`: concrete `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM`, and asymptotic `Negligible` INT-CTXT forgery bounds.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.MRAE`: concrete `(P, T)`-`BF-ROM`,
  `(S, T)`-`AI-ROM`, and asymptotic `Negligible` MRAE (nonce-free DAE) bounds, with `qd = 0`
  specializing to encryption-only deterministic `IND$-CPA`.
* `CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Separation`: unsalted zero-RO-query INT-CTXT and
  encryption-only deterministic `IND$-CPA` (`qd = 0`) attacks, concrete salted-vs-unsalted
  separation witness, and zero-query sharpness witness.

Internal planting and lazy-conditioning helpers live in
`CslibFrontier.Crypto.Models.AIROM.SaltedSIV.Planting` (not re-exported).
-/
