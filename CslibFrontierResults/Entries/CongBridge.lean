/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.Bridge

/-!
# Collected results: congruence bridges, critical-relation covers, and prime-linear rigidity
-/

register_result "idem-alg-cong-bridge" where
  title := "Congruence bridges, critical-relation covers, and prime-linear hyperplane rigidity \
    for idempotent algebras"
  topic := "structural complexity"
  original := true
  sources := [
    { paper := BartoKozik2012,
      theorem := "Section 1.2 (subalgebras, congruences, and subdirect products) and Section 2.1 \
        (linked relations and absorption; background algebraic foundations)",
      locator := "arXiv:1201.0557v3 / LMCS 8(1:07) 2012, Section 1.2 (pp. 4–5) and Section 2.1 \
        (pp. 7–8)" },
    { paper := BurrisSankappanavar1981,
      theorem := "Chapter II (universal-algebraic subalgebras, products, and congruences; \
        background algebraic foundations)",
      locator := "Millennium Edition (2012 update) PDF, Chapter II" }
  ]
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isMeetIrredCong_conAt_of_isCriticalRel_isRectangularAt,
    Cslib.Logic.Polymorphism.IdemAlg.exists_unique_cover_of_isMeetIrredCong,
    Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_criticalBridge,
    Cslib.Logic.Polymorphism.IdemAlg.exists_monolith_pair_criticalBridge,
    Cslib.Logic.Polymorphism.IdemAlg.IsCongBridge.comp_of_simple_binAbs_centralFree,
    Cslib.Logic.Polymorphism.IdemAlg.primeLinear_eq_prime_and_slope_of_isCongBridge,
    Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_primeLinear_quot_hyperplane,
    Cslib.Logic.Polymorphism.IdemAlg.not_isCongBridge_pc_primeLinear
  ]
  review := .recorded
  scope := "Independent formulation (original := true, citing verified BartoKozik2012 and \
    BurrisSankappanavar1981 universal-algebraic and linked-relation absorption foundations as \
    background; D. Zhuk, A Proof of the CSP Dichotomy Conjecture, J. ACM 67(5), Art. 30, 2020, \
    doi:10.1145/3402029, arXiv:1704.01914v11 motivates congruence bridges, critical-relation \
    covers, and prime-linear critical-relation hyperplanes and was not directly inspected in full \
    text, so no Zhuk bibliography key or exact section/theorem/page locator is claimed). \
    Covers: (1) meet-irreducibility of rectangular coordinate congruences conAt R i of critical \
    relations; (2) unique least strict upper cover of a meet-irreducible congruence on a finite \
    idempotent algebra; (3) IsCongBridge for criticalBridge R i j at distinct rectangular \
    coordinates; (4) monolith-pair extraction in criticalBridge R i j inside any strict \
    congruence extensions; (5) composition of congruence bridges across finite simple, \
    binary-absorption-free, central-free, Taylor quotients; (6) equality of primes and nonzero \
    slope rigidity for congruence bridges between prime-linear WNU quotients; (7) single affine \
    hyperplane representation (with all coefficients nonzero, including the empty-index R = ∅ \
    boundary with b = 1 ≠ 0) for critical relations with prime-linear ZMod q coordinate \
    quotients; and (8) impossibility of congruence bridges from polynomially complete quotients \
    to prime-linear WNU quotients. \
    Does not cover polynomially-complete/prime-linear subdirect decomposition or full Zhuk CSP \
    reduction soundness and tractability algorithms."
