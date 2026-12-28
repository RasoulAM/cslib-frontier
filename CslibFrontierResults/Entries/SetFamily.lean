/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.SetFamily.CoverFree
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaDensity

/-!
# Cover-free families and Kruskal–Katona slice-density bounds
-/

register_result "cover-free-ground-set-lower" where
  title := "Non-asymptotic explicit-constant ground-set lower bound for r-cover-free set families"
  topic := "combinatorics"
  original := true
  sources := []
  theorems := [Cslib.Combinatorics.SetFamily.coverFree_groundSet_lower]
  scope := "Library-original non-asymptotic explicit-constant bound: for any finite ground set S, \
    r ≥ 2, and r-cover-free family F ⊆ 2^S with |F| ≥ r ^ 2 (where IsRCoverFree includes the added \
    non-degeneracy guard r + 1 ≤ |F| not present in Ruszinko1994 §2 p. 303), proves \
    (1 / 64) * r ^ 2 * log₂ |F| / log₂ r ≤ |S| (equivalently log₂ |F| / |S| ≤ 64 log₂ r / r ^ 2). \
    This is not a formalization of Ruszinkó's asymptotic benchmark (Ruszinko1994, §3, Theorem 3.1, \
    eq. (6), p. 307; proof pp. 307–308; 'for n sufficiently large' in Abstract p. 302 and §2 \
    p. 303), which proves the 8× tighter asymptotic rate log₂ T(r, n) / n ≤ 8 log₂ r / r ^ 2 for \
    fixed r and large n. The companion theorem coverFree_boundary_counterexample witnesses that \
    r + 1 ≤ |F| does not suffice for any positive constant c."

register_result "kruskal-katona-density" where
  title := "Real-exponent and additive-logarithmic slice-density Kruskal–Katona inequalities"
  topic := "combinatorics"
  sources := [
    { paper := ODonnellWimmer2013, theorem := "Kruskal-Katona Corollary",
      locator := "CMU preprint (2009-08-15), §1.2, p. 3 and footnote 5" }
  ]
  theorems := [
    Cslib.Combinatorics.SetFamily.kruskalKatona_lower_sharp,
    Cslib.Combinatorics.SetFamily.kruskalKatona_upper_sharp,
    Cslib.Combinatorics.SetFamily.kruskalKatona_upper_add_log
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ODonnellWimmer2013 CMU preprint (2009-08-15, §1.2, p. 3 Kruskal-Katona Corollary and footnote \
    5, SHA-256 e3b2f332): verified sliceMeasure, upperShadow, lowerShadow, and all three density \
    theorems match all 6 points with the Lean 0^0 endpoint guards clearly documented in scope."
  scope := "On Cslib.BitString n with layer measure μ_k(A) = |A ∩ weightLayer n k| / C(n, k), \
    formalizes ODonnellWimmer2013's displayed Kruskal-Katona Corollary (§1.2, p. 3, credited there \
    to Bollobás–Thomason 1987) and dual footnote 5: kruskalKatona_upper_sharp (k + 2 ≤ n) proves \
    μ_k(A)^(1 - 1/(n - k)) ≤ μ_{k + 1}(∂^u A), kruskalKatona_upper_add_log (k < n) proves the \
    additive-logarithmic upper-shadow bound \
    μ_k(A) + μ_k(A) * ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A) (combining the second \
    inequality μ + μ ln(1 / μ) / (n - k) ≤ μ^(1 - 1/(n - k)) with kruskalKatona_upper_sharp, \
    and also covering k = n - 1), and kruskalKatona_lower_sharp (2 ≤ k ≤ n) proves \
    μ_k(A)^(1 - 1/k) ≤ μ_{k - 1}(∂^d A). The hypotheses 2 ≤ k and k + 2 ≤ n on the two \
    real-exponent theorems exclude the source's exponent-0 endpoints k = 1 and k = n - 1 (needed \
    in Lean for A = ∅ since 0 ^ 0 = 1). These are strictly weaker real-exponent consequences of \
    the exact cascade Kruskal–Katona theorem (Katona1968 §2 Theorem 1, p. 189; Kruskal1963; exact \
    form already in Mathlib as Finset.kruskal_katona). All operations restrict A to weightLayer \
    n k, so every bound holds for arbitrary A : Finset (BitString n)."
