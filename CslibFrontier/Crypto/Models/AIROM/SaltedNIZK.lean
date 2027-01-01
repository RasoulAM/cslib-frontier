/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZeroKnowledge
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Separation

/-!
# Salted Random-Oracle Fiat-Shamir NIZK in the `BF-ROM` and `AI-ROM`

This umbrella module re-exports the salted Fiat-Shamir compilation `c = H (a, (x, com))` of any
`Cslib.Crypto.Protocols.SigmaProtocol` (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Defs`), with
exact completeness, adaptive soundness (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Soundness`),
adaptive multi-theorem zero knowledge
(`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.ZeroKnowledge`), asymptotic `Negligible` lifts
(`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Asymptotic`), and concrete unsalted-vs-salted
separation witnesses (`CslibFrontier.Crypto.Models.AIROM.SaltedNIZK.Separation`).
-/
