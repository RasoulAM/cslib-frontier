/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Critical

/-!
# Collected results: coordinate rectangularity congruences and critical-relation decomposition
-/

register_result "idem-alg-critical-decomp" where
  title := "Coordinate rectangularity congruences and critical-relation decomposition for finite \
    idempotent algebras"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 1.2 (subalgebras, congruences, and subdirect products; background \
        algebraic foundations)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 1.2 (pp. 4–5)" },
    { paper := BurrisSankappanavar1981,
      theorem := "Chapter II (universal-algebraic subalgebras, products, and congruences; \
        background algebraic foundations)",
      locator := "Millennium Edition (2012 update) PDF, Chapter II" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isCong_conAt_of_isRectangularAt,
    Cslib.Logic.Polymorphism.IdemAlg.exists_inter_isCriticalRel_of_isSubdirectPi
  ]
  review := .recorded
  scope := "Independent formulation (original := true, citing verified BartoKozik2012 and \
    BurrisSankappanavar1981 universal-algebraic foundations as background; D. Zhuk, A Proof of \
    the CSP Dichotomy Conjecture, J. ACM 67(5), Art. 30, 2020, doi:10.1145/3402029, \
    arXiv:1704.01914v11 motivates coordinate congruences and critical-relation decomposition and \
    was not directly inspected in full text, so no Zhuk bibliography key or exact \
    section/theorem/page locator is claimed). \
    Covers: (1) isCong_conAt_of_isRectangularAt, showing that for any indexed subalgebra R of \
    IdemAlg.pi A projecting surjectively onto α i and rectangular at coordinate i, conAt R i is a \
    congruence of A i with common-extension characterization; and \
    (2) exists_inter_isCriticalRel_of_isSubdirectPi, decomposing any finitely indexed subdirect \
    subalgebra R of a product of finite idempotent algebras ([Finite ι], [DecidableEq ι], \
    [∀ i, Finite (α i)]) into a finite intersection of pullbacks of critical relations on \
    coordinate subsets S k ⊆ ι (including R = Set.univ with n = 0 and the empty-index R = ∅ \
    boundary with n = 1, S 0 = ∅, Q 0 = ∅). \
    Does not cover parallelogram-property classification, polynomially-complete/prime-linear \
    splitting, congruence bridges, or the Zhuk CSP algorithm."
