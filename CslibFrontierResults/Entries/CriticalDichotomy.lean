/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Polymorphism.CriticalDichotomy

/-!
# Collected results: PC congruence bridges and critical-relation dichotomy
-/

register_result "idem-alg-critical-dichotomy" where
  title := "Polynomially complete congruence bridges and critical-relation dichotomy for \
    idempotent one-operation algebras with PC or prime-linear quotients"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Logic.Polymorphism.IdemAlg.isCongBridge_isGoodPC_iff,
    Cslib.Logic.Polymorphism.IdemAlg.isCriticalRel_pc_or_primeLinear_hyperplane
  ]
  review := .recorded
  scope := "Independent formulation motivated by congruence-bridge classification and the \
    critical-relation dichotomy in D. Zhuk's finite-domain CSP dichotomy proof (referencing \
    BartoKozik2012, BartoKrokhinWillard2017, and BurrisSankappanavar1981 as background \
    universal-algebraic and polymorphism context only; no unverified Zhuk bibliography key or \
    uninspected section/theorem/page locator is claimed). \
    Covers: (1) isCongBridge_isGoodPC_iff — exact direct-or-swapped isomorphism-graph \
    characterization of congruence bridges δ : SetRel (α × α) (β × β) between congruences σ₁, σ₂ \
    of wnuSig m idempotent algebras whose quotients both satisfy IsGoodPC (across universes u, v, \
    without assuming IsRectangularAt or Finite α / Finite β); and \
    (2) isCriticalRel_pc_or_primeLinear_hyperplane — every critical relation R ⊆ ∀ i, α i over a \
    finite index type ι whose coordinate relations conAt R i are congruences with every quotient \
    satisfying IsGoodPC or IsPrimeLinearWNU is either a binary IsGoodPC isomorphism graph on two \
    distinct coordinates covering all of ι, or a single-prime affine hyperplane \
    ∑ i, c i * e i [t i] = b over ZMod q with every coefficient c i ≠ 0 (covering the empty-index \
    R = ∅ boundary with q = 2 and b = 1 including m = 1, the vacuous m = 1 and card ι = 1 \
    boundaries, and without assuming IsRectangularAt or Finite (α i)). \
    Does not cover rectangularity proofs, bridge composition, binary-absorption/central \
    reductions, or the full finite-domain CSP dichotomy algorithm."
