/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.SymRes

/-!
# Collected results: global symmetry-rule Resolution (`SymRes`) on `PHP^{n+1}_n`
-/

register_result "krishnamurthy-symres-pigeonhole" where
  title := "Urquhart / Krishnamurthy: quadratic-size Symmetry-Rule Resolution (SymRes) \
    refutations of PHP^{n+1}_n"
  topic := "proof complexity"
  sources := [
    { paper := Urquhart1999,
      theorem := "Section 2 and Section 3 Theorem 3.2 (global variable-permutation symmetry rule \
        and polynomial-size pigeonhole refutation)",
      locator := "Discrete Applied Mathematics 96-97 (1999), §2 and §3 Theorem 3.2, pp. 178-180" }
  ]
  theorems := [
    Cslib.Logic.PL.CNF.symRefutableInSize_pigeonhole_succ,
    Cslib.Logic.PL.CNF.SymRefutableInSize.not_satisfiable,
    Cslib.Logic.PL.CNF.symRefutableInSize_iff_refutableInSize_of_rigid
  ]
  corollaries := [
    Cslib.Logic.PL.CNF.IsProof.isSymProof,
    Cslib.Logic.PL.CNF.RefutableInSize.symRefutableInSize
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): inspected \
    all Lean definitions and theorems in SymRes.lean and Pigeonhole.lean and found no internal \
    Lean defects, but the cited primary source Urquhart 1999 (Discrete Applied Mathematics \
    96-97:177-193, DOI 10.1016/S0166-218X(99)00039-6) is paywalled on ScienceDirect (HTTP 403) \
    with no retrievable open-access copy; AI review is not human review."
  scope := "Formalizes global variable-permutation symmetry-rule Resolution (SymRes) by extending \
    CNF.resolutionRules with the unary global-symmetry rule CNF.symmetryRules on LineProof \
    (CNF.IsSymProof / CNF.SymRefutableInSize). Proves embedding of ordinary Resolution \
    (IsProof.isSymProof, RefutableInSize.symRefutableInSize), soundness \
    (SymRefutableInSize.not_satisfiable), collapse to ordinary Resolution when every global \
    symmetry fixes φ.vars (symRefutableInSize_iff_refutableInSize_of_rigid), and an explicit \
    (2 * n ^ 2 + 2 * n + 1)-line upper bound (counting all proof lines including axiom \
    introductions, resolution steps, and symmetry applications) on Lean's CNF.pigeonhole (n + 1) n \
    (pigeon clauses and pairwise hole exclusions). Urquhart (1999, §2 and §3 Theorem 3.2, \
    pp. 178-180) presents the global variable-permutation rule and credits Krishnamurthy (1985; \
    abstract verified, full paywalled paper uninspected) with the pigeonhole observation, counting \
    inferences on the bipartite perfect-matching CNF; the explicit (2 * n ^ 2 + 2 * n + 1) line \
    bound is for this construction on Lean's encoding."
