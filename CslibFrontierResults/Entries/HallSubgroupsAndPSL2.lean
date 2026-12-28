/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.GroupTheory.HallSubgroupsAndPSL2Dichotomy

/-!
# Collected results: Hall π-subgroups in solvable groups and the PSL₂(F) dichotomy
-/

register_result "hall-subgroups-solvable-groups" where
  title := "Hall's existence, conjugacy, and domination theorems for finite solvable groups"
  topic := "combinatorics"
  sources := [
    { paper := Hall1928, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.GroupTheory.HallAndPSL2.exists_isHallSubgroup,
    Cslib.GroupTheory.HallAndPSL2.isHallSubgroup_conjugate,
    Cslib.GroupTheory.HallAndPSL2.exists_conj_le_isHallSubgroup
  ]
  corollaries := [
    Cslib.GroupTheory.HallAndPSL2.alternatingGroup_fin5_hall_failure_and_witness
  ]
  review := .recorded
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): source unavailable; \
    inspected IsPiNat, IsHallSubgroup, all 3 Hall theorems, and the A5 counterexample corollary in \
    HallSubgroupsAndPSL2Dichotomy.lean with no internal Lean defects found, but sole cited source \
    Hall1928 (DOI 10.1112/jlms/s1-3.2.98) is paywalled and could not be retrieved for direct \
    verification. Not yet verified."
  scope := "For any finite solvable group G and any prime indicator π : ℕ → Bool, proves existence \
    (exists_isHallSubgroup), conjugacy (isHallSubgroup_conjugate), and domination of \
    π-subgroups (exists_conj_le_isHallSubgroup) by Hall π-subgroups, together with the \
    non-solvable counterexample A₅ having no subgroup of order 15 or 20 \
    (alternatingGroup_fin5_hall_failure_and_witness)."

register_result "jordan-dickson-psl2-finite-field-dichotomy" where
  title := "Jordan–Dickson simplicity and solvability dichotomy for PSL₂(F) over finite fields"
  topic := "combinatorics"
  sources := [
    { paper := Dickson1901,
      theorem := "Part II, Chapter I, §§103–108 (center order, composition factors, and \
        simplicity of LF(m, p^n) outside (2, 2) and (2, 3))",
      locator := "Teubner 1901 (Internet Archive public domain), pp. 81–88" }
  ]
  theorems := [
    Cslib.GroupTheory.HallAndPSL2.card_center_sl2_and_psl2,
    Cslib.GroupTheory.HallAndPSL2.psl2_and_sl2_finite_field_dichotomy
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent audit at 0d67ba64b39 on 2026-12-11 by \
    reviewer-t1-1c-shard2 (not human review). Checked card_center_sl2_and_psl2 and \
    psl2_and_sl2_finite_field_dichotomy for faithfulness and non-vacuity. Verified Dickson1901 \
    against Teubner 1901 public-domain scan (https://archive.org/download/\
    lineargroupswith00dickuoft/lineargroupswith00dickuoft_djvu.txt, SHA-256 3ce412ec7e6b9c1e) \
    and corrected locator from §§103–106 (pp. 82–87) to Part II, Chapter I, §§103–108 \
    (pp. 81–88): §103 center order & exceptions (pp. 81–83), §§104–107 maximality proof & \
    exceptional cases (pp. 83–86), and §108 LF(m, p^n) and LF(2, p^n) order & simplicity \
    (pp. 87–88)."
  scope := "For any finite field F of cardinality q, computes |Z(SL₂(F))| = gcd(2, q - 1) and \
    |PSL₂(F)| = q(q² - 1) / gcd(2, q - 1) (card_center_sl2_and_psl2), and proves that \
    PSL₂(F) is simple iff q ≥ 4 while both PSL₂(F) and SL₂(F) are solvable iff q ≤ 3 \
    (psl2_and_sl2_finite_field_dichotomy). Historical attribution also includes C. Jordan (1870)."
