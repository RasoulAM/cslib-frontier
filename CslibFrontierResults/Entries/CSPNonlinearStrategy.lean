/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.NonlinearStrategy

/-!
# Collected results: arc-consistency closure and nonlinear 1-consistent strategies
-/

register_result "fin-csp-nonlinear-strategy" where
  title := "Arc-consistency closure, blocking acyclic coverings, and nonlinear 1-consistent \
    strategies for multi-sorted finite-domain CSPs"
  topic := "structural complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Complexity.FinCSP.arcConsistentClosure_spec,
    Cslib.Complexity.FinCSP.exists_acyclicCovering_blocking_arcConsistentClosure,
    Cslib.Complexity.FinCSP.acyclicCovering_pair_extends_of_cycleConsistent,
    Cslib.Complexity.FinCSP.arcConsistentClosure_nonempty_of_ternaryAbs,
    Cslib.Complexity.FinCSP.strategy_solution_inter_pair,
    Cslib.Complexity.FinCSP.exists_next_nonlinear_strategy_step,
    Cslib.Complexity.FinCSP.exists_nonlinear_closed_strategy
  ]
  review := .recorded
  scope := "Independent formulation (original := true, sources := []). Cites verified \
    references.bib keys BartoKozik2012 and BartoKrokhinWillard2017 in scope prose and module \
    docstrings as background algebraic CSP and universal-algebra context; nonlinear 1-consistent \
    strategies and pairwise strategy intersection follow background terminology from D. Zhuk, \
    A Proof of the CSP Dichotomy Conjecture, J. ACM 67(5) Art. 30 2020 / arXiv:1704.01914v11 \
    (not directly inspected in full text, so no Zhuk bibliography key or section/theorem/page \
    locator is claimed). \
    Covers: (1) arcConsistentClosure_spec — monotonicity, fixpoint, greatest-fixpoint, \
    subalgebra-preservation, and 1-consistency specification of semantic arc-consistency closure \
    (arcRound, arcConsistentClosure, IsOneConsistentFamily); \
    (2) exists_acyclicCovering_blocking_arcConsistentClosure — every domain value pruned by \
    arcConsistentClosure is ruled out by a connected, well-formed, locally nonempty acyclic \
    covering of I; \
    (3) acyclicCovering_pair_extends_of_cycleConsistent — any two equal-image variables in a \
    connected acyclic covering of a cycle-consistent instance extend simultaneously to any common \
    domain value; \
    (4) arcConsistentClosure_nonempty_of_ternaryAbs — restricting one variable of a \
    cycle-consistent w-invariant instance to a nonempty ternary absorbing subalgebra keeps \
    arcConsistentClosure pointwise nonempty and globally ternary-absorbing; \
    (5) strategy_solution_inter_pair — pairwise compatibility of any nonlinear 1-consistent \
    strategy with a next prioritized nonlinear reduction step on any connected acyclic covering; \
    (6) exists_next_nonlinear_strategy_step — single-step preservation of IsOneConsistentFamily \
    and IsSubalgFamily under any prioritized nonlinear reduction (binary absorbing, central, or \
    proper polynomially complete congruence class); and \
    (7) exists_nonlinear_closed_strategy — termination in a nonlinear 1-consistent strategy whose \
    final domains are everywhere binary-absorption-free, central-free, and free of proper \
    polynomially complete congruences. \
    Does not cover linear-hyperplane reductions, crucial-instance elimination, or the full \
    finite-domain CSP dichotomy soundness theorem."
