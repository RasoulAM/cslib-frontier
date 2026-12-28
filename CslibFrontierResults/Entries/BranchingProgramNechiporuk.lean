/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.BranchingProgram.Nechiporuk

/-!
# Nechiporuk's deterministic branching-program bounds
-/

register_result "nechiporuk-deterministic-branching-program" where
  title := "Nechiporuk's lower bound for deterministic branching programs"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Theorem 15.1 (BP(f) component)",
      locator := "§15.1, printed pp. 430-431 (bool-V7.pdf, PDF pp. 437-438)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.sum_log_div_le_three_mul_size
  ]
  corollaries := [
    Cslib.BranchingPrograms.card_mul_le_two_mul_size_add_mul_clog
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Jukna2012 \
    author draft bool-V7.pdf (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 \
    c8eef12631c393e1, §15.1 Theorem 15.1, printed pp. 430-431 / PDF pp. 437-438): verified \
    sum_log_div_le_three_mul_size and card_mul_le_two_mul_size_add_mul_clog match the \
    deterministic BP(f) component of Theorem 15.1 with explicit constant 1/3; moved historical \
    reference Nechiporuk1966 out of sources into scope."
  scope := "Deterministic Boolean branching programs on a finite variable set. Size counts \
    all nodes, including sinks. For pairwise disjoint variable blocks, the sum of \
    integer-rounded log-over-log-log terms is at most three times the node count. \
    The numerator is floor log₂ of the subfunction count. The denominator is ceil log₂ \
    of that numerator plus two. Blocks with at most two subfunctions contribute zero. \
    Direct contraction also allows inessential variables. Covers the deterministic BP(f) \
    component of Jukna2012 Theorem 15.1 (switching networks S(f) and nondeterministic NBP(f) \
    are not formalized; historical method credit: Nechiporuk1966, Dokl. AN SSSR 169(4):765-766 / \
    Soviet Math. Dokl. 7:999-1000, kept out of sources)."

register_result "nechiporuk-branching-program-element-distinctness" where
  title := "Nechiporuk's deterministic branching-program bound for element distinctness"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Theorem 15.3 (deterministic branching-program part only)",
      locator := "§15.1, printed p. 432 (bool-V7.pdf, PDF p. 439)" }
  ]
  theorems := [
    Cslib.BranchingPrograms.mul_le_size_of_branchingProgram_elementDistinctness,
    Cslib.BranchingPrograms.mul_clog_le_size_of_branchingProgram_elementDistinctness
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Jukna2012 \
    author draft bool-V7.pdf (https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf, SHA-256 \
    c8eef12631c393e1, §15.1 Theorem 15.3, printed p. 432 / PDF p. 439) and Nechiporuk1966 \
    (Dokl. AN SSSR 169(4):765-766, Math-Net.Ru \
    https://www.mathnet.ru/php/getFT.phtml?jrnid=dan&paperid=32449&what=fullt, SHA-256 \
    5a365a6b64f49dc3): verified both theorems match the deterministic branching-program clause of \
    Jukna2012 Theorem 15.3; removed Nechiporuk1966 from sources because Theorem 2 of Nechiporuk \
    (1966) proves the bound for a Zhegalkin-polynomial function f_n on contact schemes rather \
    than element distinctness."
  scope := "The finite deterministic node-count inequality underlying the order \
    Ω(n² / log² n) bound on the element-distinctness family at n = 2m ceil(log₂ m) inputs. \
    More generally the theorem allows m blocks of width 2t whenever m ≤ 2^t, with \
    unrestricted binary blocks and node count including sinks. Covers only the deterministic \
    branching-program clause of Jukna2012 Theorem 15.3; switching networks and the \
    nondeterministic Ω(n^(3/2) / log n) lower bound of Theorem 15.3 are not formalized. \
    Historical method credit: Nechiporuk1966 (Dokl. AN SSSR 169(4):765-766, Theorem 2, which \
    treats a Zhegalkin-polynomial function on contact schemes rather than element distinctness)."
