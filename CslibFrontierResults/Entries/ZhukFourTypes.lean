/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.FourTypes

/-!
# Collected results: special WNU terms, central subuniverses, and four-type structure theorem
-/

register_result "idem-alg-zhuk-four-types" where
  title := "Special WNU terms, central subuniverses, and four-type structure theorem for finite \
    special-WNU idempotent algebras"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 2.2 Theorem 2.11 (Absorption Theorem) and Section 4 Theorem 4.1 \
        (Cyclic Term Theorem; background algebraic foundations)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 2.2 (pp. 8–12) and Section 4 \
        (pp. 19–25)" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.exists_specialWNUTerm_of_hasWNUTerm,
    Cslib.Logic.Polymorphism.IdemAlg.exists_ternary_absorbing_of_isCentralSubalg,
    Cslib.Logic.Polymorphism.IdemAlg.isCentralSubalg_leftCenter_of_isBinAbsFree,
    Cslib.Logic.Polymorphism.IdemAlg.zhuk_four_types_of_specialWNU
  ]
  review := .recorded
  scope := "Independent formulation (original := true, citing verified BartoKozik2012 absorption \
    and cyclic-term foundations as background; D. Zhuk, A Proof of the CSP Dichotomy Conjecture, \
    J. ACM 67(5) Art. 30 2020 / arXiv:1704.01914v11, D. Zhuk, Strong subalgebras and the \
    Constraint Satisfaction Problem, arXiv:2005.00593, and Barto–Brady–Bulatov–Kozik–Zhuk, \
    Minimal Taylor Algebras, TheoretiCS 2024 / arXiv:2104.11808 motivate these results and were \
    not directly inspected in full text, so no Zhuk bibliography key or section/theorem/page \
    locator is claimed). \
    Covers: (1) special WNU existence from HasWNUTerm via starPow on finite IdemAlg sig α; \
    (2) 3-ary absorption of every central subuniverse IsCentralSubalg C on any finite idempotent \
    algebra via C-essential maximal-arity descent; (3) centrality of the left center of any \
    left-total subalgebra relation from a finite Taylor algebra into a binary-absorption-free \
    algebra via centerEdge acyclicity and starPow of a cyclic term; and (4) the four-type \
    structure theorem for finite nontrivial (2 ≤ Nat.card α) special-WNU algebras \
    IdemAlg (wnuSig m) α ([NeZero m], with 2 ≤ m enforced by IsWNUTerm and IsPrimeLinearWNU). \
    Does not cover Zhuk bridges/reductions/soundness or the polynomial-time CSP algorithm."
