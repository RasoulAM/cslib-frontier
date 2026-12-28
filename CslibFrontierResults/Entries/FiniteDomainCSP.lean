/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness

/-!
# Finite-domain CSP Inv–Pol and algebraic reductions
-/

register_result "finite-domain-inv-pol" where
  title := "Finite-domain Inv–Pol: nonempty relations invariant under all positive-arity \
    polymorphisms are primitive-positive definable with equality"
  topic := "complexity theory"
  sources := [
    { paper := Chen2006CSP,
      theorem := "Theorem 3.13 and Exercise 3.14",
      locator := "arXiv v1, pp. 9–10 (Definition 3.7 on p. 8)" },
    { paper := Bodirsky2026,
      theorem := "Theorem 22.5",
      locator := "arXiv v3 HTML, Section 21.2" }
  ]
  theorems := [Cslib.Complexity.FinCSP.exists_ppDefEq_of_polymorphisms]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Chen2006CSP \
    arXiv:cs/0611018v1 (SHA-256 a24460dd) and Bodirsky2026 arXiv:2602.14243v3 HTML (SHA-256 \
    1f8f6c05): verified Chen2006CSP Def. 3.7 (p. 8), Thm. 3.13 and Ex. 3.14 (pp. 9-10), and \
    Bodirsky2026 Sec. 21.2 Thm. 22.5. exists_ppDefEq_of_polymorphisms matches the converse \
    inclusion for nonempty relations without falsity constant."
  scope := "Converse direction Inv(Pol(Γ)) ⊆ ⟨Γ⟩_pp for any finite domain D and any (possibly \
    infinite) constraint language (arity, sem), including nullary and empty language relations \
    and target arity n = 0. Assumes R.Nonempty because PPDefEq models finite conjunctions of \
    atomic constraints and free-variable equalities without a falsity constant ⊥ (matching \
    Chen2006CSP Definition 3.7, whereas Bodirsky2026 Theorem 22.5 treats R = ∅ via ⊥)."

register_result "finite-domain-csp-polymorphism-reduction" where
  title := "Polymorphism inclusion implies polynomial-time reduction between finite-domain CSPs"
  topic := "complexity theory"
  sources := [
    { paper := Chen2006CSP,
      theorem := "Theorem 3.15 and Proposition 3.9",
      locator := "arXiv v1, pp. 8 and 11" },
    { paper := Bodirsky2026,
      theorem := "Corollary 22.6 and Lemma 17.2",
      locator := "arXiv v3 HTML, Section 21.2 (Corollary 22.6) and Section 15.3 (Lemma 17.2)" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.polyTimeReducible_of_ppDefEq,
    Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms,
    Cslib.Complexity.FinCSP.polyTimeReducible_of_polymorphisms_all_arities
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Chen2006CSP \
    arXiv:cs/0611018v1 (SHA-256 a24460dd) and Bodirsky2026 arXiv:2602.14243v3 HTML (SHA-256 \
    1f8f6c05): verified Chen2006CSP Prop. 3.9 (p. 8) and Thm. 3.15 (p. 11) and Bodirsky2026 Sec. \
    15.3 Lemma 17.2 and Sec. 21.2 Cor. 22.6. All three reduction theorems match with documented \
    native polytime and nonempty-alphabet conventions."
  scope := "Fixed finite source alphabet Src, finite domain D (empty D handled directly since \
    ExactCSPSAT is empty), and nonempty target alphabet Rel (supplying the malformed-arity reject \
    instance CSP.malformedReject for exact-arity rejection; when Rel is empty and D is nonempty, \
    ExactCSPSAT is Set.univ). polyTimeReducible_of_ppDefEq reduces directly from fixed PPDefEq \
    gadgets (over arbitrary D); polyTimeReducible_of_polymorphisms assumes positive-arity \
    polymorphism inclusion (k > 0) and nonempty source relations; \
    polyTimeReducible_of_polymorphisms_all_arities drops nonemptiness by assuming inclusion for \
    all arities k ≥ 0 (including nullary operations). Proves native multi-tape Turing machine \
    PolyTimeReducible under encCSP encSrc encNat → encCSP encRel encNat (framed lists/pairs, \
    binary variable labels), rather than linear time or logspace."

register_result "finite-domain-csp-core-constants" where
  title := "Constant expansion of a finite core CSP reduces in polynomial time to the core CSP"
  topic := "complexity theory"
  sources := [
    { paper := Bodirsky2026,
      theorem := "Corollary 17.5 (via Lemma 17.3 and Proposition 17.4)",
      locator := "arXiv v3 HTML, Section 17.1" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.exists_ppDefEq_automorphismOrbit,
    Cslib.Complexity.FinCSP.polyTimeReducible_core_with_constants
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Bodirsky2026 \
    arXiv:2602.14243v3 HTML (SHA-256 1f8f6c05): verified Section 17.1 Lemma 17.3, Proposition \
    17.4, and Corollary 17.5. exists_ppDefEq_automorphismOrbit and \
    polyTimeReducible_core_with_constants match Proposition 17.4 and the nontrivial direction of \
    Corollary 17.5."
  scope := "Automorphism-orbit pp-definability for arbitrary tuples of a finite core \
    (exists_ppDefEq_automorphismOrbit, Proposition 17.4) and the non-trivial reduction direction \
    CSP(Γ, ({d})_{d ∈ D}) ≤_p CSP(Γ) (polyTimeReducible_core_with_constants, Corollary 17.5) for \
    a fixed finite core constraint language (IsCore arity sem) over a finite domain D (with \
    [DecidableEq D]) and finite nonempty target alphabet Rel (for the exact-arity reject target). \
    Proves native multi-tape Turing machine PolyTimeReducible under encCSP (encSum encRel encD) \
    encNat → encCSP encRel encNat."

register_result "finite-domain-csp-core-retraction" where
  title := "Every finite-domain constraint language admits an idempotent core retraction \
    preserving exact-arity CSP satisfiability"
  topic := "complexity theory"
  sources := [
    { paper := BartoKrokhinWillard2017,
      theorem := "Theorem 16 and the following core paragraph",
      locator := "DFU Vol. 7, Section 3.2, p. 9" },
    { paper := Bodirsky2026,
      theorem := "Proposition 2.7 (digraph core via minimum-image endomorphism; \
        extended to relational structures in Section 17.1)",
      locator := "arXiv v3 HTML, Section 2.4 (Proposition 2.7) and Section 17.1" }
  ]
  theorems := [Cslib.Complexity.FinCSP.exists_core_retraction]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BartoKrokhinWillard2017 DFU Vol. 7 PDF (SHA-256 948670b5) and Bodirsky2026 arXiv:2602.14243v3 \
    HTML (SHA-256 1f8f6c05): verified BKW2017 Sec. 3.2 Thm. 16 and core paragraph (p. 9, PDF p. \
    21) and Bodirsky2026 Sec. 2.4 Prop. 2.7 / Sec. 17.1. exists_core_retraction faithfully \
    formalizes idempotent core retraction preserving ExactCSPSAT."
  scope := "Finite domain D (including empty D) and arbitrary relation alphabet Rel. Exhibits an \
    idempotent unary polymorphism r : D → D whose range is a core under restrictSem and whose \
    ExactCSPSAT set equals ExactCSPSAT D arity sem."

register_result "finite-domain-csp-pp-interp-reduction" where
  title := "Primitive-positive interpretations induce polynomial-time reductions between \
    finite-domain CSPs"
  topic := "complexity theory"
  sources := [
    { paper := BartoKrokhinWillard2017,
      theorem := "Definition 14 and Theorem 15",
      locator := "DFU Vol. 7, Section 3.1, p. 8 (log-space setup in Section 3, p. 7)" },
    { paper := Bodirsky2026,
      theorem := "Definition 17.6 and Theorem 19.1",
      locator := "arXiv v3 HTML, Section 17.2" }
  ]
  theorems := [Cslib.Complexity.FinCSP.polyTimeReducible_of_ppInterp]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BartoKrokhinWillard2017 (SHA-256 948670b5) and Bodirsky2026 arXiv:2602.14243v3 HTML (SHA-256 \
    1f8f6c05): verified BKW2017 Sec. 3.1 Def. 14 and Thm. 15 (p. 8) and Bodirsky2026 Sec. 17.2 \
    Def. 17.6 and Thm. 19.1. polyTimeReducible_of_ppInterp matches with documented native polytime \
    and exact-arity conventions."
  scope := "Fixed finite source alphabet Src, nonempty target alphabet Rel (supplying the \
    exact-arity reject target), arbitrary domains D and E, positive interpretation dimension \
    0 < dim, and equality-allowing PPDefEq witnesses without a primitive falsity constant ⊥. \
    Factors through dim-block coordinate expansion to Option Src over D (with a leading domain \
    guard on [0, …, dim - 1]) followed by polyTimeReducible_of_ppDefEq. Formal-setting \
    deviations: proves native multi-tape Turing machine PolyTimeReducible under encCSP encSrc \
    encNat → encCSP encRel encNat on typed exact-arity ExactCSPSAT inputs (requiring a total \
    assignment including on empty formulas, rather than log-space reductions for nonempty \
    relations as in BartoKrokhinWillard2017 Section 3, p. 7); empty relation preimages are \
    supported wherever the required PPDefEq witnesses exist."

register_result "finite-domain-csp-hom-sub-pow-pp-interp" where
  title := "Invariant subpower quotients yield primitive-positive interpretations"
  topic := "complexity theory"
  sources := [
    { paper := Bodirsky2026,
      theorem := "Theorem 38.10 (if direction: subpowers and quotients → pp-interpretations, \
        via Definition 17.6 and Theorem 22.5)",
      locator := "arXiv v3 HTML, Section 38.2 (Theorem 38.10), Section 17.2 (Definition 17.6), \
        and Section 21.2 (Theorem 22.5)" },
    { paper := Chen2006CSP,
      theorem := "Theorem 3.13 (Inv–Pol ingredient)",
      locator := "arXiv v1, pp. 9–10" }
  ]
  theorems := [Cslib.Complexity.FinCSP.exists_ppInterp_of_hom_sub_pow]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Bodirsky2026 \
    arXiv:2602.14243v3 HTML (SHA-256 1f8f6c05) and Chen2006CSP arXiv:cs/0611018v1 (SHA-256 \
    a24460dd): verified Bodirsky Sec. 38.2 Thm. 38.10 (if direction), Sec. 17.2 Def. 17.6, Sec. \
    21.2 Thm. 22.5, and Chen2006CSP Thm. 3.13 (pp. 9-10). exists_ppInterp_of_hom_sub_pow matches \
    faithfully."
  scope := "If direction of Bodirsky2026 Theorem 38.10 (subpowers and quotients → \
    pp-interpretations), using Chen2006CSP Theorem 3.13 as the Inv–Pol ingredient (cf. \
    BartoKrokhinWillard2017 Section 4.2, Theorem 32, p. 14). Assumes finite host domain D, \
    arbitrary target domain E, positive dimension 0 < dim, nonempty subpower S ⊆ D^dim \
    invariant under every positive-arity host polymorphism (hS), surjection h : S → E whose \
    kernel (hker) and every interpreted source-relation preimage under h (hrel) are invariant \
    under every positive-arity host polymorphism, and nonempty interpreted source relations \
    (hne, matching PPDefEq without a primitive falsity constant ⊥). Does not prove the \
    converse direction of Theorem 38.10."

register_result "finite-domain-csp-np-complete-proj-quotient" where
  title := "A projection quotient on the constant expansion of a finite core implies \
    NP-completeness of the finite-domain CSP"
  topic := "complexity theory"
  sources := [
    { paper := BartoKrokhinWillard2017,
      theorem := "Theorem 17 and Corollary 20",
      locator := "DFU Vol. 7, Section 3.2 (p. 9) and Section 3.4 (p. 10)" },
    { paper := Bodirsky2026,
      theorem := "Corollary 17.5, Theorem 19.1, and Theorem 38.10 (if direction)",
      locator := "arXiv v3 HTML, Sections 17.1, 17.2, and 38.2" },
    { paper := Chen2006CSP,
      theorem := "Lemma 5.2 (specializing the reference-bit SelfDualThreeSAT construction in \
        its proof)",
      locator := "arXiv v1, p. 18" }
  ]
  theorems := [Cslib.Complexity.FinCSP.npComplete_of_proj_quotient_on_core]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    BartoKrokhinWillard2017 (SHA-256 948670b5), Bodirsky2026 arXiv:2602.14243v3 HTML (SHA-256 \
    1f8f6c05), and Chen2006CSP arXiv:cs/0611018v1 (SHA-256 a24460dd): verified all cited theorems \
    and sections (including Bodirsky Sec. 17.2 enclosing Thm. 19.1). \
    npComplete_of_proj_quotient_on_core matches its stated projection-quotient hardness scope."
  scope := "Fixed finite constraint language over a finite domain D and finite relation alphabet \
    Rel (nonemptiness of Rel and positivity of dim are derived from IsCore and surjectivity onto \
    Bool). Reduces from SelfDualThreeSAT.npComplete (specializing the reference-bit \
    SelfDualThreeSAT construction in the proof of Chen2006CSP Lemma 5.2) via \
    Cslib.Logic.Polymorphism.AlgProjQuotient (on constPolyIdemAlg), \
    exists_ppInterp_of_hom_sub_pow, polyTimeReducible_of_ppInterp, and \
    polyTimeReducible_core_with_constants, establishing native NPComplete under encCSP encRel \
    encNat. Scope distinction: proves the projection-quotient hardness implication only; does \
    not prove BartoKrokhinWillard2017 Section 4.4 Corollary 42 (no-Taylor criterion), \
    Bodirsky2026 Section 42.3 Theorem 42.14 / Corollaries 42.15–42.16 (power elimination and \
    equivalent characterizations), or Bodirsky2026 Corollary 19.2 (K₃-source hardness \
    formulation)."
