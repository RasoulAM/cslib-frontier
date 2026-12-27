/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Cyclic
import CslibFrontier.Logics.Polymorphism.Cyclic.Smooth
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.WNUHardness

/-!
# Collected results: cyclic terms, Taylor–WNU equivalence, and finite-domain CSP WNU hardness
-/

register_result "barto-kozik-smooth-loop-theorem" where
  title := "Barto–Kozik algebraic-length-1 loop theorem for smooth digraphs in Taylor varieties"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 3.2 Theorem 3.6 (algebraic-length-1 loop theorem; cf. Section 3 \
        Theorem 3.1 and Section 3.2 Theorems 3.4–3.5)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 3 Theorem 3.1 (p. 14) and \
        Section 3.2 Theorems 3.4–3.6 (p. 16)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.exists_loop_of_smooth_algLen_one
  ]
  review := .recorded
  scope := "For a finite idempotent algebra IdemAlg sig α admitting a Taylor term and a smooth \
    (IsSubdirect) binary relation E : SetRel α α (supporting self-loops) forming a subalgebra of \
    A.prod A, any closed oriented walk AlgWalk E a₀ a₀ 1 of signed algebraic length 1 guarantees a \
    loop (c, c) ∈ E. Generalizes finite signatures to arbitrary positive-arity AlgSig. Does not \
    separately export the general cycle-retraction statements of Theorems 3.4–3.5 for algebraic \
    length greater than 1."

register_result "barto-kozik-cyclic-term-theorem" where
  title := "Barto–Kozik Cyclic Term Theorem and Taylor–WNU equivalence for finite idempotent \
    algebras"
  topic := "structural complexity"
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 4 Theorem 4.1 (Cyclic Term Theorem, via Section 4.1 Theorem 4.2) and \
        Section 4.2 Corollary 4.17 (Taylor–WNU equivalence, attributed to Maróti–McKenzie)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 4 Theorem 4.1 and Section 4.1 \
        Theorem 4.2 (p. 19), Section 4.2 Corollary 4.17 (p. 25)" },
    { paper := BartoKrokhinWillard2017,
      theorem := "Section 4.4 Theorem 41 (Taylor–cyclic–WNU equivalence)",
      locator := "DFU Vol. 7, Section 4.4 Theorem 41, p. 18" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.exists_cyclicTerm_of_hasTaylorTerm,
    Cslib.Logic.Polymorphism.IdemAlg.hasTaylorTerm_iff_hasWNUTerm
  ]
  review := .recorded
  scope := "For a finite idempotent algebra IdemAlg sig α over an arbitrary positive-arity \
    signature AlgSig, proves existence of a p-ary cyclic term for every prime p > Nat.card α \
    given A.HasTaylorTerm (BartoKozik2012 Section 4 Theorem 4.1 / Section 4.1 Theorem 4.2, \
    p. 19), and the equivalence A.HasTaylorTerm ↔ A.HasWNUTerm (Maróti–McKenzie, via \
    BartoKozik2012 Section 4.2 Corollary 4.17, p. 25; relational counterpart in \
    BartoKrokhinWillard2017 Section 4.4 Theorem 41, p. 18). Both IsCyclicTerm and IsWNUTerm \
    explicitly require arity k ≥ 2 to exclude the vacuous unary identity on carriers of size at \
    least 2 (empty and subsingleton carriers still satisfy both via .var 0 at k = 2). Does not \
    formalize the Siggers-term equivalence clause of BartoKrokhinWillard2017 Theorem 41."

register_result "finite-domain-csp-np-complete-no-wnu" where
  title := "Native polynomial-time NP-completeness of finite-domain CSPs lacking a Taylor or WNU \
    polymorphism on a core"
  topic := "complexity theory"
  original := true
  sources := [
    { paper := BartoKrokhinWillard2017,
      theorem := "Section 4.4 Corollary 42 (and Theorem 41; background — log-space reduction \
        endpoint remains open)",
      locator := "DFU Vol. 7, Section 4.4, p. 18 (log-space reduction convention in Section 3, \
        p. 7)" }
  ]
  theorems := [
    Cslib.Complexity.FinCSP.npComplete_of_not_hasTaylorOnCore,
    Cslib.Complexity.FinCSP.npComplete_of_not_hasWNUOnCore
  ]
  review := .recorded
  scope := "Independent native polynomial-time consequence (original := true, using PolyTimeHard \
    / NPComplete with BartoKrokhinWillard2017 Section 4.4 Corollary 42 as background; the full \
    log-space reduction endpoint of Corollary 42, under the Section 3 p. 7 convention, remains \
    open). Fixed finite constraint template over a finite domain D and finite relation alphabet \
    Rel under native multi-tape Turing machine NPComplete (polynomial-time many-one reductions) \
    for typed exact-arity ExactCSPSAT D arity sem (encoded via encCSP encRel encNat). Both \
    npComplete_of_not_hasTaylorOnCore and HasWNUOnCore quantify over arbitrary unary \
    polymorphisms r whose image Set.range r is a core (core endomorphic images, without requiring \
    idempotency r (r x) = r x; the proof constructs one via exists_core_retraction and combines \
    it with not_hasTaylorTerm_iff_exists_projQuotient, npComplete_of_proj_quotient_on_core, and \
    hasTaylorTerm_iff_hasWNUTerm). HasWNUOnCore explicitly requires idempotency \
    (∀ x, w (fun _ ↦ x) = x) and arity 2 ≤ k; on a finite core, any WNU polymorphism of arity \
    k ≥ 2 yields an idempotent one by composing with the inverse of the bijective unary \
    endomorphism x ↦ w(x, …, x), matching BartoKrokhinWillard2017 Section 4.4, and 2 ≤ k excludes \
    the vacuous unary identity. HasWNUOnCore holds automatically for empty D, subsingleton D, \
    empty Rel, and all-empty relation templates. Covers the native polynomial-time NP-hardness \
    arm only; does not prove the log-space reduction endpoint of Corollary 42, Siggers \
    equivalence, Zhuk's special WNU / four-type structure theorem, cycle-consistency, or the \
    tractable P arm. Background-only context: Bodirsky2026 (arXiv:2602.14243v3 HTML, Section 49.5 \
    Definition 49.14, Theorem 49.16, and Remark 49.17; Taylor terms and projection obstructions)."
