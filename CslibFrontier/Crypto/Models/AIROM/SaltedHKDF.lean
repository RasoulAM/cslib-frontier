/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM
public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Security
public import CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Separation

/-!
# Salted Two-Stage Extract-then-Expand HKDF in `BF-ROM` and `AI-ROM`

This umbrella module re-exports the domain-separated two-stage salted Extract-then-Expand HKDF
definitions, two-hop concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` security bounds, sharp
asymptotic `Negligible` corollary (requiring no lower bound on the salt space), and unsalted
(`Salt = Unit`) preprocessing separation witness from:

* `CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Defs`
* `CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.BFROM`
* `CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Security`
* `CslibFrontier.Crypto.Models.AIROM.SaltedHKDF.Separation`
-/
