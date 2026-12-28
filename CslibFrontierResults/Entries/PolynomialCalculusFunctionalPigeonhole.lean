/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Degree
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.SizeDegree

/-! # Collected results: polynomial calculus lower bounds for the functional pigeonhole
principle -/

register_result "polynomial-calculus-functional-pigeonhole-degree" where
  title := "Razborov: polynomial calculus degree lower bound for the functional pigeonhole \
    principle"
  topic := "proof complexity"
  sources := [
    { paper := Razborov1998,
      theorem := "Theorem 3.1",
      locator := "Comput. Complex. 7, Definition 2.4 (p. 296) and Theorem 3.1 (p. 297), \
        author-hosted PostScript" },
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Theorem 3.9 (journal numbering in pcalc.ps)",
      locator := "Comput. Complex. 8(2) (1999), author-hosted PostScript pcalc.ps, Section 3 \
        pp. 4-9, Theorem 3.9 p. 9" }
  ]
  theorems := [
    Cslib.Logic.PL.Algebraic.le_of_pc_refutableInDegree_algFPHP
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Razborov 1998 \
    (http://people.cs.uchicago.edu/~razborov/files/polynom.ps, PS SHA-256 5d0c5f1c, Def. 2.4 p. \
    296 and Thm. 3.1 p. 297) and Impagliazzo, Pudlak, and Sgall 1999 \
    (https://iuuk.mff.cuni.cz/~sgall/ps/pcalc.ps, PS SHA-256 81e5fb37, Sec. 3 Thm. 3.9 p. 9; ECCC \
    TR97-042 server was temporarily unavailable). Verified le_of_pc_refutableInDegree_algFPHP and \
    opened algFPHP/PC definitions match with generalization to nontrivial CommRing."
  scope := "Polynomial calculus proofs PC.IsProof from algFPHP m n R: the pigeon equations \
    1 - Σⱼ x_ij, the products of two variables sharing a pigeon or a hole, and the Boolean axioms. \
    Over every nontrivial commutative ring (the sources use a field), with n ≥ 1 holes and any \
    number m of pigeons, every refutation has degree at least ⌈n/2⌉ + 1. For m ≤ n there is no \
    refutation at all, so the content is the case n < m."

register_result "polynomial-calculus-functional-pigeonhole-size" where
  title := "Impagliazzo–Pudlák–Sgall: polynomial calculus size lower bound for the functional \
    pigeonhole principle"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Definition 2.1, Definition 2.2, Definition 6.6, Theorem 6.7, and Corollary 6.8 \
        (journal numbering in pcalc.ps)",
      locator := "Comput. Complex. 8(2) 1999 author manuscript pcalc.ps, Section 2 p. 4 and \
        Section 6 pp. 14-15" }
  ]
  theorems := [
    Cslib.Logic.PL.Algebraic.pc_refutableInDegree_algFPHP_sqrt_log_size,
    Cslib.Logic.PL.Algebraic.exp_sq_div_le_size_of_isProof_algFPHP,
    Cslib.Logic.PL.Algebraic.isBigO_natCast_log_size_of_isProof_algFPHP
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ImpagliazzoPudlakSgall1999 (author journal manuscript pcalc.ps for Comput. Complex. 8(2) 1999, \
    SHA-256 81e5fb37, Section 2 Defs. 2.1-2.2 p. 4 and Section 6 Def. 6.6, Theorem 6.7, and \
    Corollary 6.8 pp. 14-15). Opened algFPHP, PC.IsProof, PC.size, PC.RefutableInDegree, and all 3 \
    theorems; all 6 checks pass. ECCC TR97-042 preprint pagination (previously cited as Theorem \
    5.6 and Corollary 5.7, p. 11) was anti-bot gated on eccc.weizmann.ac.il and not re-fetched; \
    registry locator updated to verified author journal manuscript pcalc.ps."
  scope := "Polynomial calculus proofs PC.IsProof from algFPHP m n R, on the m n original \
    variables, without PCR twin variables. Size is PC.size, the sum over the proof lines of the \
    numbers of monomials. Over every commutative ring (the source uses a field), a refutation of \
    size S gives one of degree at most 2⌊√(2n ln S)⌋ + 2. Over every nontrivial commutative \
    ring, with n ≥ 2 holes and any number m of pigeons, every refutation has size at least \
    exp((n - 2)² / (32n)), and along families with n → ∞, n = O(ln S). The source states \
    Theorem 5.6 with O(√(n log M)) and Corollary 5.7 as 2^Ω(n) monomials. The asymptotic form \
    bounds the size of refutations from below; it does not assert that refutations exist."
