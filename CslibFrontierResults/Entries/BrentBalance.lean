/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaHierarchy.BrentBalance

/-!
# Division-free Brent arithmetic formula balancing
-/

register_result "brent-division-free-formula-balancing" where
  title := "Division-free Brent arithmetic formula balancing (logarithmic depth, quadratic size)"
  topic := "algebraic complexity"
  sources := [
    { paper := Brent1974,
      theorem := "Section 5, Theorem 2 (division-free parallel depth 4 log₂ n over a commutative \
        ring)",
      locator := "J. ACM 21(2):201–206 (April 1974), author PDF \
        (maths-people.anu.edu.au/~brent/pd/rpb022.pdf, SHA-256 17548bc4), §5 Theorem 2, p. 205" },
    { paper := OpenAI2026ValiantHierarchy,
      theorem := "Proof of Theorem thm:full-flat-graph (division-free 1/3–2/3 centroid a * g + b \
        formula-balancing recursion)",
      locator := "OpenAI/math 3344da5999, \
        preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/path.tex\
        , lines 235–245 (unrefereed preprint)" }
  ]
  theorems := [
    Cslib.Circuits.Formula.eval_brentBalance,
    Cslib.Circuits.Formula.depth_brentBalance_le_of_leafCount,
    Cslib.Circuits.Formula.depth_brentBalance_le,
    Cslib.Circuits.Formula.leafCount_brentBalance_le,
    Cslib.Circuits.Formula.size_brentBalance_le
  ]
  corollaries := [
    Cslib.Circuits.Formula.eval_brentBalance_mvPolynomial,
    Cslib.Circuits.Formula.varSupport_brentBalance_subset,
    Cslib.Circuits.Formula.IsSyntacticallyMultilinear.brentBalance
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Brent1974 \
    (author PDF rpb022.pdf, SHA-256 17548bc480968bc0, §5 Thm. 2 p. 205) and \
    OpenAI2026ValiantHierarchy (openai/math 3344da5999, build/path.tex L235-245, SHA-256 \
    7587cd1255f39e05). Verified all 5 registered theorems, 3 corollaries, and \
    Formula/IsSyntacticallyMultilinear definitions across all 6 points. Tree-vs-DAG quadratic size \
    deviation and original corollaries are accurately disclosed. Pinned source: \
    https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf (JACM 21(2):201-206, SHA-256 \
    17548bc480968bc0); \
    https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/\
    preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/path.tex \
    (SHA-256 7587cd1255f39e05)."
  scope := "Tree-structured division-free centroid balancing Formula.brentBalance on arbitrary \
    binary arithmetic formulas Formula (arithSignature C) n over any commutative semiring R with \
    a zero-preserving constant map (constant 0 = 0). Preserves exact evaluation \
    (eval_brentBalance) and formal MvPolynomial semantics (eval_brentBalance_mvPolynomial), \
    achieves depth ≤ 4 * Nat.log 2 F.leafCount + 1 ≤ 4 * Nat.log 2 (F.size + 1) + 1, and bounds \
    tree leaf count and formula size quadratically (F.brentBalance.leafCount ≤ F.leafCount ^ 2, \
    F.brentBalance.size + 1 ≤ 2 * (F.size + 1) ^ 2). Unlike Brent1974 §5 Theorem 2's \
    shared-subexpression DAG bound 4 log₂ n + 2(n - 1)/p over a commutative ring (proved in \
    Brent 1973), this purely tree-structured formula construction does not share subformulas and \
    therefore incurs quadratic rather than linear total operation count; variable-support \
    monotonicity (varSupport_brentBalance_subset) and syntactic-multilinearity preservation \
    (IsSyntacticallyMultilinear.brentBalance) are original direct corollaries of the centroid \
    construction."
