/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Rectangularity

/-!
# Collected results: rectangularity, hereditary absorption-freeness, and minimal linear quotients
-/

register_result "idem-alg-rectangular-linear-quotient" where
  title := "Coordinate rectangularity, hereditary absorption-freeness, prime-field product \
    subalgebras, and minimal prime-linear congruence quotients"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_iff_linkedComp_full,
    Cslib.Logic.Polymorphism.IdemAlg.not_isRectangularAt_exists_linkedComp_abs_or_center,
    Cslib.Logic.Polymorphism.IdemAlg.isHereditarilyAbsFree_closure,
    Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_of_hereditarilyAbsFree,
    Cslib.Logic.Polymorphism.IdemAlg.isRectangularAt_of_simple_binAbs_centralFree,
    Cslib.Logic.Polymorphism.IdemAlg.minLinearCong_spec,
    Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_minLinearQuot_hyperplane,
    Cslib.Logic.Polymorphism.IdemAlg.primeProduct_subalg_equiv_and_hyperplane
  ]
  review := .recorded
  scope := "Independent formulation motivated by rectangularity, hereditary absorption-freeness, \
    prime-field subalgebra parametrization, and minimal prime-linear congruence quotients in \
    D. Zhuk's finite-domain CSP dichotomy proof (referencing BartoKozik2012 and \
    BartoKrokhinWillard2017 as background algebraic CSP context only; no uninspected Zhuk theorem \
    or page locator is claimed). \
    Covers: (1) isRectangularAt_iff_linkedComp_full — equivalence between single-coordinate \
    rectangularity and linked-component saturation of R_i (without IsSubdirectPi); \
    (2) not_isRectangularAt_exists_linkedComp_abs_or_center — failure of rectangularity for a \
    subalgebra of a finite product of finite Taylor algebras extracts an incident linked-component \
    subalgebra C and R_i-image subalgebra D failing binary-absorption-freeness or \
    central-freeness; \
    (3) isHereditarilyAbsFree_closure — closure of IsHereditarilyAbsFree under subalgebras and \
    congruence quotients; \
    (4) isRectangularAt_of_hereditarilyAbsFree — finite-product closure of IsHereditarilyAbsFree \
    and rectangularity of all subalgebras (yielding conAt congruences when subdirect); \
    (5) isRectangularAt_of_simple_binAbs_centralFree — rectangularity and critical-relation \
    PC-isomorphism-graph vs. single-prime hyperplane classification (with conAt R i = SetRel.id) \
    for finite simple binary-absorption-free central-free special-WNU families; \
    (6) primeProduct_subalg_equiv_and_hyperplane — for 2 ≤ m and primes q j ∣ m - 1, injective \
    wnuOp m-preserving parametrization (with k' ≤ k, and k' < k when proper) and meet-irreducible \
    iff single-prime nonzero hyperplane characterization of nonempty subalgebras of finite \
    prime-field products (both conjuncts guarded by S.Nonempty); \
    (7) minLinearCong_spec — congruence status, finite prime-field product quotient isomorphism, \
    and properness with strictly smaller equivalence classes for minLinearCong A on finite \
    nonempty algebras; and \
    (8) isCriticalRel_minLinearQuot_hyperplane — single-prime affine hyperplane representation \
    ∑ i, f i (t i) = b with surjective wnuOp m-homomorphisms f i for critical relations on finite \
    products of minimal prime-linear quotients over arbitrary (not necessarily finite) carriers \
    α : ι → Type v (including the IsEmpty ι empty-relation boundary \
    with p = 2, f = isEmptyElim, b = 1). \
    Does not cover reduction soundness or the full finite-domain CSP dichotomy algorithm."
