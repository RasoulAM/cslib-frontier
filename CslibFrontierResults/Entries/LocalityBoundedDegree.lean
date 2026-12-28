/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.Locality.BoundedDegree

/-! # Collected results: bounded-degree locality and BNDP -/

register_result "locality-bounded-degree-bndp" where
  title := "Hanf-to-Gaifman locality rank bound and BNDP for Gaifman-local and FO queries"
  topic := "descriptive complexity"
  sources := [
    { paper := Libkin2004,
      theorem := "Definitions 4.6–4.7, Theorem 4.11, Definitions 4.14–4.16, Lemma 4.15, \
        Theorem 4.17, Claim 4.18, and Corollary 4.19",
      locator := "Chapter 4, §§4.1, 4.3–4.4, printed pp. 47–49, 51, 55–57 / PDF pp. 59–61, 63, \
        67–69" }
  ]
  theorems := [
    Cslib.Logic.FO.Locality.IsHanfLocalAt.isGaifmanLocalAt,
    Cslib.Logic.FO.Locality.gaifmanRank_le_of_isHanfLocal,
    Cslib.Logic.FO.Locality.exists_hasBoundedGaifmanDegree_of_relDegree,
    Cslib.Logic.FO.Locality.exists_hasBoundedRelDegree_of_gaifmanDegree,
    Cslib.Logic.FO.Locality.NbhdIso.exists_append_tupleEquiv,
    Cslib.Logic.FO.Locality.NbhdIso.exists_tupleEquiv,
    Cslib.Logic.FO.Locality.IsGaifmanLocalAt.hasBNDP,
    Cslib.Logic.FO.Locality.IsGaifmanLocal.hasBNDP,
    Cslib.Logic.FO.Locality.Formula.hasBNDP
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Libkin2004 \
    (fmt.pdf Feb 7, 2012, SHA-256 dac2cdd4, Chapter 4 Sections 4.1, 4.3-4.4, Defs 4.6-4.7, Thm \
    4.11, Defs 4.14-4.16, Lem 4.15, Thm 4.17, Claim 4.18, Cor 4.19, printed pp. 47-49, 51-52, \
    55-57 / PDF pp. 59-61, 63-64, 67-69). Opened all locality/degree/BNDP definitions and all 9 \
    theorems; all 6 checks pass. Pinned source: https://homepages.inf.ed.ac.uk/libkin/fmt/fmt.pdf \
    (Feb 7, 2012, 326 PDF pp., printed = PDF - 12, SHA-256 dac2cdd4073f0232)."
  scope := "Finite structures (and finite nonempty structures for IsHanfLocalAt to avoid nullary \
    empty-carrier counterexamples, matching Locality.Hanf) for locality ranks, Claim 4.18, and \
    BNDP; degree definitions (relDeg, degreeSet, structDegreeSet, HasBoundedRelDegree, \
    HasBoundedGaifmanDegree) take cardinalities in ℕ∞ via ENat.card so infinite-degree structures \
    are not assigned degree 0, and Lemma 4.15 (exists_hasBoundedGaifmanDegree_of_relDegree, \
    exists_hasBoundedRelDegree_of_gaifmanDegree) holds on arbitrary (possibly infinite) structures \
    without [Finite M]. Arity k = 0 is permitted, \
    so IsGaifmanLocalAt L 0 Q (gaifmanRank = 0) and HasBNDP L Q (degreeSet = ∅) hold vacuously for \
    every 0-ary Boolean query (Libkin restricts to m > 0); queries also omit IsoClosed \
    (Libkin Definition 2.7), making Theorems 4.11 and 4.17 slightly stronger. Theorem 4.11 proves \
    IsHanfLocalAt L d Q → IsGaifmanLocalAt L (3 * d + 1) Q and gaifmanRank ≤ 3 * hanfRank + 1. \
    Lemma 4.15, Theorem 4.17, and hasBNDP_iff_gaifman assume Finite (Σ m, L.Relations m); \
    Corollary 4.19 (Formula.hasBNDP) additionally assumes L.IsRelational. gaifmanGraph is \
    loopless (shifting nonempty vertex degrees by 1 relative to Libkin Definition 4.1 \
    self-loops, leaving Lemma 4.15 and hasBNDP_iff_gaifman equivalent). Claim 4.18 \
    (NbhdIso.exists_append_tupleEquiv) handles arbitrary base tuples a b : Fin n → M and \
    extension length m : ℕ; NbhdIso.exists_tupleEquiv specializes it to singleton base tuples \
    ![x], ![y] : Fin 1 → M fixing coordinate i : Fin k (m = k - 1), yielding output-degree \
    equality relDeg (Q M) i x = relDeg (Q M) i y for Theorem 4.17."
