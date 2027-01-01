/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.SelfDualNormalBasis

/-!
# Collected results: binary self-dual normal bases

Registers the binary (`q = 2`) specialization of Lempel and Weinberger's characterization of finite
fields admitting a self-dual (self-complementary) normal basis ([ArnaultPickettVinatier2012],
Theorem 1; originally [LempelWeinberger1988]).

## References

* [F. Arnault, E. J. Pickett, S. Vinatier,
  *Construction of self-dual normal bases and their complexity*,
  Theorem 1 and Sections 1.2-1.3][ArnaultPickettVinatier2012]
* [A. Lempel, M. J. Weinberger,
  *Self-Complementary Normal Bases in Finite Fields*][LempelWeinberger1988]
* Uses `CslibFrontierResults.Registry` authored by Christian Reitwiessner and Samuel Schlesinger.
-/

register_result "lempel-weinberger-binary-self-dual-normal-basis" where
  title := "Lempel-Weinberger characterization of self-dual normal bases over GF(2)"
  topic := "coding theory"
  sources := [
    { paper := ArnaultPickettVinatier2012,
      theorem := "Theorem 1 (Lempel-Weinberger), binary (q = 2) specialization",
      locator := "arXiv:1007.4899v2 (SHA-256 d9cbe7f1), Introduction pp. 1-3 (normal basis p. 1, \
        self-dual normal basis p. 2, Theorem 1 p. 3), Section 1.2 pp. 6-10 (sufficiency via \
        Theorem 2 p. 4), and Section 1.3 pp. 10-11 (necessity)" }
  ]
  theorems := [
    Cslib.exists_isSelfDualNormalElem_iff
  ]
  corollaries := [
    Cslib.exists_isSelfDualNormalElem_of_odd,
    Cslib.exists_isSelfDualNormalElem_of_two_mul_odd,
    Cslib.not_exists_isSelfDualNormalElem_of_four_dvd
  ]
  review := .externalAgentReviewed
  reviewNote := "Verified directly against open-access arXiv:1007.4899v2 (6 May 2011, 22 pages, \
    SHA-256 d9cbe7f12327eb21ac2ec93a2cd080481787033f92892ad58dcfe5bdcd5ae003, published in Finite \
    Fields Appl. 18(2):458-472, 2012): normal basis definition p. 1, self-dual normal basis \
    definition p. 2, Theorem 1 (Lempel-Weinberger) p. 3, constructive sufficiency in Section 1.2 \
    pp. 6-10 (via Theorem 2 p. 4), and necessity in Section 1.3 pp. 10-11. Historical original \
    LempelWeinberger1988 (SIAM J. Discrete Math. 1(2):193-198, 1988, doi:10.1137/0401021; SIAM \
    abstract verified, full PDF paywalled) is credited in scope and references rather than in \
    sources. Separate-context outside-authoring-fleet agent 6-point primary-source check by \
    coordinator-codex-edemaine-source-24736 recorded as SOURCE PASS at 13a0489b2003, \
    https://github.com/cslib-community/cslib-frontier/pull/24736#pullrequestreview-6568025823 \
    (carried through unchanged statement and citation; AI-audited only, not human-reviewed)."
  scope := "Binary (q = 2) specialization of ArnaultPickettVinatier2012 Theorem 1 (originally \
    LempelWeinberger1988): for any finite binary field F (Field F, Finite F, Algebra (ZMod 2) F), \
    there exists β : F with IsSelfDualNormalElem F β iff ¬ 4 ∣ Module.finrank (ZMod 2) F. In \
    ArnaultPickettVinatier2012 Theorem 1 (p. 3), the general criterion for GF(q^n)/GF(q) is that \
    n is odd or (n = 2 mod 4 and q is even), which at q = 2 simplifies identically to ¬ 4 ∣ n. \
    General prime-power base fields q > 2 and algorithmic construction complexity are out of \
    scope. IsSelfDualNormalElem F β requires FiniteDimensional (ZMod 2) F together with \
    trace-orthonormality Tr(β^(2^i) * β^(2^j)) = δ_{i,j} on Fin (Module.finrank (ZMod 2) F), \
    ruling out infinite-dimensional extensions. Historical credit: LempelWeinberger1988 \
    (paywalled SIAM PDF; SIAM abstract verified)."
