/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Absorption
import CslibFrontier.Logics.Polymorphism.Absorption.Taylor

/-!
# Collected results: general idempotent algebra absorption and Taylor characterization
-/

register_result "idem-alg-absorption-closure" where
  title := "Transitivity and binary intersection of absorbing subalgebras in idempotent algebras"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.2 Proposition 2.4 (transitivity and binary intersection of absorbing \
        subalgebras via star-composition)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.1 Definition 2.1 (pp. 7–8) \
        and Section 2.2 Proposition 2.4 (pp. 8–12)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_trans,
    Cslib.Logic.Polymorphism.IdemAlg.isAbsorbingIn_inter
  ]
  corollaries := [
    Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy.star_trans,
    Cslib.Logic.Polymorphism.IdemAlg.IsAbsorbingInBy.star_inter
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against BartoKozik2012 \
    arXiv:1201.0557v3 (SHA-256 f367c162): verified Section 2.1 Definition 2.1 (p. 7) and Section \
    2.2 Proposition 2.4 (p. 8). isAbsorbingIn_trans, isAbsorbingIn_inter, and their \
    star-composition witnesses match Proposition 2.4 for idempotent algebras."
  scope := "For arbitrary (not necessarily finite) idempotent algebras IdemAlg sig α over \
    arbitrary positive-arity signatures AlgSig (wrapping FirstOrder.Language.{w, 0} with \
    isAlgebraic and noNullary; generalizing finite signatures in BartoKozik2012 Section 1.2, \
    p. 4, cf. BurrisSankappanavar1981 Chapter II), proves transitivity and binary intersection \
    closure of term absorption IsAbsorbingIn. The companion theorems IsAbsorbingInBy.star_trans \
    and IsAbsorbingInBy.star_inter supply the explicit star-composition witnesses IdemAlg.star s \
    t. BartoKozik2012 Section 3 Theorem 3.1 (Smooth Theorem), Section 3.2 Theorems 3.4–3.6, and \
    Section 4 Theorem 4.1 (Cyclic Term Theorem) are distinct and are not formalized here."

register_result "barto-kozik-absorption-theorem" where
  title := "Barto–Kozik Absorption Theorem for finite idempotent algebras in a Taylor variety"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.2 Theorem 2.11 (Absorption Theorem, forward direction of Section 2.1 \
        Theorem 2.3)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.1 Definitions 2.1–2.2 and \
        Theorem 2.3 (pp. 7–8), and Section 2.2 Theorem 2.11 (pp. 8–12)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.exists_proper_absorbing_of_subdirect_linked,
    Cslib.Logic.Polymorphism.IdemAlg.subdirect_linked_eq_univ
  ]
  corollaries := [
    Cslib.Logic.Polymorphism.IdemAlg.left_center_isAbsorbing
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against BartoKozik2012 \
    arXiv:1201.0557v3 (SHA-256 f367c162): verified Section 2.1 Definitions 2.1-2.2 and Theorem 2.3 \
    (pp. 7-8) and Section 2.2 Theorem 2.11 (pp. 11-12). \
    exists_proper_absorbing_of_subdirect_linked and subdirect_linked_eq_univ match Theorem 2.11 \
    (forward direction of Theorem 2.3) accurately."
  scope := "For finite idempotent algebras IdemAlg sig α and IdemAlg sig β ([Finite α], \
    [Finite β]) over a common positive-arity signature AlgSig (wrapping \
    FirstOrder.Language.{w, 0} with isAlgebraic and noNullary). IsTaylorTerm omits an explicit \
    k ≥ 2 condition because sig.toLanguage.Term (Fin 0) is uninhabited (by sig.noNullary) and, \
    under idempotency, k = 1 holds only on subsingletons (including the empty carrier). In \
    exists_proper_absorbing_of_subdirect_linked, membership in a common Taylor variety is \
    witnessed by (A.prod B).HasTaylorTerm; the contrapositive subdirect_linked_eq_univ allows \
    separate Taylor terms htA and htB, and the companion left_center_isAbsorbing proves \
    left-center absorption assuming only [Finite α]. IsLinked R uses uniform positive power \
    diameter (∃ d > 0, relPow (R.comp R.inv) d = Set.univ), defined in Absorption.lean and \
    reused by SymmetricAbsorption.lean. Formalizes only Section 2.2 Theorem 2.11 (the forward \
    direction of Section 2.1 Theorem 2.3); the converse of Theorem 2.3 is not formalized. \
    BartoKozik2012 Section 3 Theorem 3.1 (Smooth Theorem), Section 3.2 Theorems 3.4–3.6 \
    (smooth-digraph retraction and algebraic-length-1 loop theorems), and Section 4 Theorem 4.1 \
    (Cyclic Term Theorem) are distinct and are not formalized here."

register_result "idem-alg-taylor-proj-quotient" where
  title := "Taylor term characterization for finite idempotent algebras via 2-element projection \
    quotients"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 1.3 Definition 1.1 and Theorem 1.2 (Taylor-term characterization by \
        omission of a two-element projection algebra)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 1.3, p. 5" },
    { paper := Bodirsky2026,
      theorem := "Section 42.3 Corollary 42.16 and Section 49.5 Definition 49.14, Theorem 49.16, \
        and Remark 49.17",
      locator := "arXiv:2602.14243v3 HTML, Section 42.3 (Corollary 42.16) and Section 49.5 \
        (Definition 49.14, Theorem 49.16, and Remark 49.17)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.not_hasTaylorTerm_iff_exists_projQuotient
  ]
  corollaries := [
    Cslib.Logic.Polymorphism.IdemAlg.not_hasTaylorTerm_of_projQuotient,
    Cslib.Logic.Polymorphism.IdemAlg.exists_projQuotient_of_not_hasTaylorTerm
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against BartoKozik2012 \
    arXiv:1201.0557v3 (SHA-256 f367c162) and Bodirsky2026 arXiv:2602.14243v3 HTML (SHA-256 \
    1f8f6c05): verified BartoKozik2012 Sec. 1.3 Def. 1.1 and Thm. 1.2 (p. 5) and Bodirsky2026 Sec. \
    42.3 Cor. 42.16 and Sec. 49.5 Def. 49.14, Thm. 49.16, Rem. 49.17. \
    not_hasTaylorTerm_iff_exists_projQuotient matches the finite-subpower characterization."
  scope := "For a finite idempotent algebra IdemAlg sig α ([Finite α]) over an arbitrary \
    positive-arity signature AlgSig (wrapping FirstOrder.Language.{w, 0} with isAlgebraic and \
    noNullary); the obstruction direction not_hasTaylorTerm_of_projQuotient holds without \
    [Finite α]. IsTaylorTerm omits an explicit k ≥ 2 constraint because \
    sig.toLanguage.Term (Fin 0) is uninhabited (by sig.noNullary) and, under idempotency, k = 1 \
    holds only on subsingletons (including the empty carrier); idempotency of all formal terms \
    holds automatically from IdemAlg.op_idem (unlike Bodirsky2026 Definition 49.14 and \
    BartoKrokhinWillard2017 Section 4.4 Definition 39, which state arity at least 2 without \
    requiring idempotence). Formalizes the finite-subpower \
    projection-quotient characterization concretely via AlgProjQuotient A (a surjective map onto \
    Bool from a subalgebra of a finite power A.pow dim on which every basic operation acts as a \
    coordinate projection, constructed inside the 2-generated free algebra F_2(A)), rather than \
    arbitrary HSP(A) with infinite powers, eliminating powers to HS(A) (Bodirsky2026 Section 42.3 \
    Theorem 42.14 / Corollary 42.16 item 4), or minion/clone homomorphisms Clo(A) → Proj \
    (Bodirsky2026 Section 49.5 Theorem 49.16 and Remark 49.17). Background-only context: \
    BartoKrokhinWillard2017 (DFU Vol. 7, Section 4.4 Definition 39 p. 17 and Theorem 40 p. 18); \
    its pp-constructibility equivalence (Theorem 40), WNU/cyclic/Siggers equivalences \
    (Theorem 41), and no-Taylor NP-completeness criterion (Corollary 42), together with \
    BartoKozik2012 Section 3 Theorem 3.1, Section 3.2 Theorems 3.4–3.6, and Section 4 \
    Theorem 4.1, are distinct and are not formalized here."
