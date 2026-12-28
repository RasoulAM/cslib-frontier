/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

/-!
# Collected results: subquadratic unrestricted Zero-Weight Triangle and Convolution-3SUM
-/

open Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

register_result "chan-unrestricted-zero-triangle-wordram" where
  title := "Deterministic O(t³ (log log t)² / log t) word-RAM Zero-Weight Triangle for \
    unrestricted integer weights"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    chanDomZeroTriangleProgram_decidesInTime,
    chanDomZeroTriangleSteps_le_div_log,
    uniformDecidableInO_chanDomZeroTriangle
  ]
  corollaries := [
    tendsto_chanDomZeroTriangleSteps_div_cube_zero,
    not_readsWidth_chanDomZeroTriangleProgram,
    isRandFree_chanDomZeroTriangleProgram
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): verified all 3 \
    theorems and 3 corollaries in ZeroTriangle.lean (with Preliminaries.lean and SlabLoop.lean) \
    as mathematically sound, deterministic, and width-blind, and inspected background inspiration \
    Chan2008 author preprint apsp.pdf (https://tmc.web.engr.illinois.edu/apsp.pdf, May 10, 2005, \
    7 pp., SHA-256 7fd572d9967a0509; Section 2 Lemma 2.1 p. 3, Section 3 Lemma 3.1 / Theorem \
    3.2 / Corollary 3.3 p. 4; Algorithmica 50(2):236-243 pagination not directly inspected). \
    Reclassified as original := true with sources := [] because Chan2008 proves real-RAM \
    O(n^3 / log n) min-plus distance product and APSP and contains no Zero-Weight Triangle \
    algorithm or theorem."
  scope := "Deterministic (IsRandFree), width-blind (¬ReadsWidth), standard-basis \
    (Cslib.WordRAM.Basis.standard) Word-RAM decider chanDomZeroTriangleProgram for tripartite \
    Zero-Weight Triangle (ExactTriangle.HasZeroTriangle) on ZeroTriangleInstance I over \
    arbitrary signed integer weights with no polynomial magnitude bound, admissible at every \
    word width W ≥ 6 * ⌈log₂(I.t + 2)⌉ with z.natAbs < 2^(W - 4). Partitions the middle layer \
    into length-only slabs of size chanSlabSize t and runs explicit-stack dominance search with \
    key-indexed merge sort and bisection in O(t³ (log log t)² / log t) instructions \
    (chanDomZeroTriangleSteps_le_div_log, uniformDecidableInO_chanDomZeroTriangle). \
    Library-original formulation (original := true), inspired by the geometric dominance/slab \
    method of Chan2008 (author preprint apsp.pdf, Section 2 Lemma 2.1 p. 3 and Section 3 \
    Theorem 3.2 / Corollary 3.3 p. 4), which proves O(n³ / log n) real-RAM min-plus distance \
    product and APSP rather than Zero-Weight Triangle; this formalization solves exact \
    Zero-Weight Triangle on the standard integer Word RAM with an extra (log log t)² factor."

register_result "unrestricted-convolution-3sum-wordram" where
  title := "Deterministic O(n² (log log n)² / log n) word-RAM unrestricted one-array \
    Convolution-3SUM"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    unrestrictedConv3SumProgram_decidesInTime,
    unrestrictedConv3SumSteps_le_div_log,
    uniformDecidableInO_unrestrictedConv3Sum
  ]
  corollaries := [
    tendsto_unrestrictedConv3SumSteps_div_sq_zero,
    not_readsWidth_unrestrictedConv3SumProgram,
    isRandFree_unrestrictedConv3SumProgram
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review): verified all 3 \
    theorems and 3 corollaries in Conv3Sum.lean and Cslib.Algorithms.ThreeSum.Convolution as \
    mathematically sound, deterministic, and width-blind, and inspected background inspirations \
    Chan2008 (https://tmc.web.engr.illinois.edu/apsp.pdf, May 10, 2005, 7 pp., SHA-256 \
    7fd572d9967a0509; Section 2 Lemma 2.1 p. 3, Section 3 Theorem 3.2 / Corollary 3.3 p. 4) and \
    VassilevskaWilliamsWilliams2013 (https://people.csail.mit.edu/virgi/stoc09-full.pdf, 20 pp., \
    SHA-256 43f3017aff0c187b; Section 4.1 Theorem 4.3 p. 16 and Section 5 p. 18; SICOMP 42(3) \
    pagination not directly inspected). Reclassified as original := true with sources := [] and \
    narrowed title and scope to one-array Convolution-3SUM because Chan2008 proves real-RAM APSP \
    only and VassilevskaWilliamsWilliams2013 Theorem 4.3 is a conditional reduction for \
    three-array Convolution-3SUM (A[i] + B[j] = C[i + j])."
  scope := "Deterministic (IsRandFree), width-blind (¬ReadsWidth), standard-basis \
    (Cslib.WordRAM.Basis.standard) Word-RAM decider unrestrictedConv3SumProgram for one-array \
    Convolution-3SUM (Cslib.Algorithms.ThreeSum.Convolution: exists i j with i + j < N and \
    x i + x j = x (i + j)) on arbitrary signed integer lists input : List ℤ with no polynomial \
    magnitude restriction, admissible at every word width W ≥ max 8 (6 * ⌈log₂(n + 2)⌉) with \
    z.natAbs < 2^(W - 6). Library-original unconditional Word-RAM composition (original := true), \
    inspired by VassilevskaWilliamsWilliams2013 (Section 4.1 Theorem 4.3, full version \
    stoc09-full.pdf p. 16, a conditional reduction for three-array Convolution-3SUM \
    A[i] + B[j] = C[i + j]) and Chan2008 (author preprint apsp.pdf, Section 2 Lemma 2.1 p. 3 and \
    Section 3 Theorem 3.2 / Corollary 3.3 p. 4, real-RAM distance product and APSP). Reduces \
    one-array Convolution-3SUM via Cslib.Algorithms.ThreeSum.convolution_iff_sqrt with \
    t = ⌊√n⌋ + 1 to 2 * t calls to the library's unrestricted Zero-Weight Triangle subroutine, \
    running in O(n² (log log n)² / log n) Word-RAM instructions \
    (unrestrictedConv3SumSteps_le_div_log, uniformDecidableInO_unrestrictedConv3Sum). General \
    three-array Convolution-3SUM (A[i] + B[j] = C[i + j]) is not formalized here."
