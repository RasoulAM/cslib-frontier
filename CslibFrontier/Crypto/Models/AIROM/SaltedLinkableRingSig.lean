/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Comp
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Games
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Bounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Asymptotic
public import CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.Separation

/-!
# Salted Random-Oracle Linkable Ring Signatures in `BF-ROM` and `AI-ROM`

This umbrella module re-exports a CryptoNote / LSAG-style linkable ring signature over a salted
random oracle, with deterministic key image `I = sk * h(pk)` for the tag point
`h(pk) = toPt (H (a, inl (tagImg pk)))` and salted ring challenges
`toSc (H (a, inr (ring, I, m, L, R)))`, from
`CslibFrontier.Crypto.Models.AIROM.SaltedLinkableRingSig.{Defs,Comp,Games,Bounds,Asymptotic,
Separation}` (using the shared salt-freshness engine in
`CslibFrontier.Crypto.Models.AIROM.SaltFresh`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedLRSSpec`, `Cslib.Crypto.AIROM.SaltedLRSSig`,
  `Cslib.Crypto.AIROM.saltedLrsVerify`, `Cslib.Crypto.AIROM.saltedLrsSign`,
  `Cslib.Crypto.AIROM.saltedLrsLink`: the scheme.
* `Cslib.Crypto.AIROM.saltedLrsForgeGame`, `Cslib.Crypto.AIROM.saltedLrsAnonGame`: adaptive
  `q`-signing-query unforgeability and signer-anonymity `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltFreshSearchBound`, `Cslib.Crypto.AIROM.SaltFreshDistBound`: salt-fresh
  `BF-ROM` premises (re-exported from `CslibFrontier.Crypto.Models.AIROM.SaltFresh`).

## Main results

* `Cslib.Crypto.AIROM.saltedLrsVerify_sign`, `Cslib.Crypto.AIROM.saltedLrsLink_sign_sign`:
  exact verification and linkability correctness.
* `Cslib.Crypto.AIROM.saltedLrsLink_of_binds`: deterministic key-image uniqueness for
  `SaltedLRSBinds` (verification-to-binding linkability soundness remains open).
* `Cslib.Crypto.AIROM.bfrom_salted_search_le`, `Cslib.Crypto.AIROM.bfrom_salted_dist_le`: generic
  salt-freshness reduction losing `P / |Salt|`.
* `Cslib.Crypto.AIROM.airom_saltedLrsForge_le_two_of_saltFresh_le`,
  `Cslib.Crypto.AIROM.airom_saltedLrsAnon_le_of_saltFresh_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedLrsForge_of_saltFresh_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedLrsAnon_of_saltFresh_le`: concrete and asymptotic
  salt-freshness lifting steps (leaving LRS unforgeability and anonymity reductions open).
* `Cslib.Crypto.AIROM.salted_vs_unsalted_lrs_separation`: unconditional unsalted forging
  probability `1` versus salted forging probability below `1 / 2` for zero-query preprocessing
  adversaries.
-/
