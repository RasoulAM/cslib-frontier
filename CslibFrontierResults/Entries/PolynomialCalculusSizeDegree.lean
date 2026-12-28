/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree

/-! # Collected results: the size–degree tradeoff of polynomial calculus -/

register_result "polynomial-calculus-size-degree" where
  title := "Impagliazzo–Pudlák–Sgall: size–degree tradeoff for polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := MiksaNordstrom2024,
      theorem := "Theorem 2.3 (polynomial calculus size–degree tradeoff, generalized to \
        commutative rings)",
      locator := "J. ACM 71(6), Article 37, author PDF GeneralizedMethodPCdegree_JACM.pdf \
        (SHA-256 b9b0468a), §2.2, printed p. 37:8 / PDF p. 8" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.IsProof.refutableInDegree_add_sqrt_log_size,
    Cslib.Logic.PL.PC.IsProof.refutableInDegree_of_card_mul_pow_lt,
    Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size,
    Cslib.Logic.PL.PC.isBigO_sq_sub_div_card_log_size
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by reviewer-t1-1c-shard8 on 2026-12-11 \
    at 6234d7e3c2 against MiksaNordstrom2024 \
    (https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf, SHA-256 \
    b9b0468a, §2.2 Theorem 2.3, printed p. 37:8 / PDF p. 8). Opened PC.IsProof, PC.size, \
    PC.degree, PC.RefutableInDegree, boolAxiom, and all four primary theorems. Historical \
    reference ImpagliazzoPudlakSgall1999 moved out of sources into scope (not inspected \
    directly)."
  scope := "Polynomial calculus proofs PC.IsProof over a commutative ring (the sources use a \
    field), in the N variables of a finite type, with the Boolean axiom of every variable among \
    the inputs and all inputs of degree at most d₀. Size is PC.size, the sum over the proof lines \
    of the numbers of monomials. A refutation of size S gives one of degree at most \
    d₀ + 2⌊√(N ln S)⌋ + 2; if every refutation has degree at least D ≥ d₀ + 2, every refutation \
    has size at least exp((D - d₀ - 2)² / (4N)); along families with D - d₀ → ∞, \
    (D - d₀)² / N = O(ln S). MiksaNordstrom2024 Theorem 2.3 states the asymptotic tradeoff \
    S = exp(Ω((D - d₀)² / n)) (crediting ImpagliazzoPudlakSgall1999, not inspected directly), \
    whereas the explicit constants and finite induction form \
    refutableInDegree_of_card_mul_pow_lt refine the tradeoff directly in Lean. PCR is the \
    instance on the literal variables, with N twice the number of original variables; no separate \
    PCR declaration is stated. The asymptotic form bounds the size of refutations from below; it \
    does not assert that refutations exist."

register_result "polynomial-calculus-restriction-multilinearization" where
  title := "Combining restrictions and multilinearizing in polynomial calculus"
  topic := "proof complexity"
  sources := [
    { paper := ImpagliazzoPudlakSgall1999,
      theorem := "Lemma 4.1 (multilinearization / degree reduction) and Lemma 6.1 (combining \
        restrictions, journal numbering in pcalc.ps)",
      locator := "Comput. Complex. 8(2) 1999 author manuscript pcalc.ps, Section 4 pp. 9-10 and \
        Section 6 pp. 12-13" },
    { paper := CleggEdmondsImpagliazzo1996, theorem := "Lemma 9 (claim 6)",
      locator := "STOC 1996 author copy mgroebner.ps, Section 6, pp. 6-7" }
  ]
  theorems := [
    Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_update,
    Cslib.Logic.PL.PC.IsProof.exists_degree_le_of_card_support_lt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    ImpagliazzoPudlakSgall1999 (author journal manuscript pcalc.ps for Comput. Complex. 8(2) 1999, \
    SHA-256 81e5fb37, Section 4 Lemma 4.1 pp. 9-10 and Section 6 Lemma 6.1 pp. 12-13) and \
    CleggEdmondsImpagliazzo1996 (STOC 1996 author copy mgroebner.ps, SHA-256 5e6bdb10, Section 6 \
    Lemma 9 claim 6 pp. 6-7). Opened PC.IsProof, PC.degree, PC.RefutableInDegree, boolAxiom, and \
    both theorems; all 6 checks pass. ECCC TR97-042 preprint pagination (previously cited as Lemma \
    3.1 and Lemma 5.1, pp. 7 and 9) was anti-bot gated on eccc.weizmann.ac.il and not re-fetched; \
    registry locators updated to verified author copies pcalc.ps and mgroebner.ps."
  scope := "Over a commutative ring. Lemma 5.1: with the Boolean axiom of x among the inputs and \
    inputs of degree at most d, refutations of the restrictions x := 0 in degree d and x := 1 in \
    degree d + 1 give a refutation in degree d + 1. Lemma 3.1 is stated with b + 1 for the \
    source's b: if every monomial of every line has fewer than b distinct variables, a line of \
    degree at most d has a derivation of degree at most max b d, when the inputs have degree at \
    most d and the Boolean axioms of the variables occurring in the lines are inputs."
