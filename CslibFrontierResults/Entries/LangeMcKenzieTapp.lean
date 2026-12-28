/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp

/-! # Reversible deterministic space equals deterministic space (Lange-McKenzie-Tapp) -/

register_result "lange-mckenzie-tapp-revspace-eq-dspace" where
  title := "Reversible deterministic space equals deterministic space \
    (CleanRevSPACE(s) = DSPACE(s))"
  topic := "space complexity"
  sources := [
    { paper := LangeMcKenzieTapp2000,
      theorem := "Theorem 3.3 and Remarks (with Sections 2.1-2.2)",
      locator := "Author version (lamcta99.ps, Oct. 28, 1998, to appear in JCSS \
        60(2):354-367, 2000), Sections 2.1-2.2 pp. 2-4, Section 3.2 Theorem 3.3 and Remarks \
        pp. 11-13" }
  ]
  theorems := [
    Cslib.Complexity.CleanRevSPACE_eq_DSPACE,
    Cslib.Complexity.CleanRevL_eq_L,
    Cslib.Complexity.CleanRevPSPACE_eq_PSPACE,
    Cslib.Complexity.RevSPACE_eq_DSPACE,
    Cslib.Complexity.RevL_eq_L,
    Cslib.Complexity.RevPSPACE_eq_PSPACE
  ]
  review := .recorded
  reviewNote := "Added CleanRevSPACE / CleanRevL / CleanRevPSPACE (garbage-free halting via \
    ComputesFunTidilyInTimeAndSpace plus reverse-halting at initCfg) and proved \
    CleanRevSPACE_eq_DSPACE, CleanRevL_eq_L, and CleanRevPSPACE_eq_PSPACE alongside preserved \
    uncleaned RevSPACE_eq_DSPACE, RevL_eq_L, and RevPSPACE_eq_PSPACE; newly added Lean \
    definitions and theorems await separate-context delta primary-source check against \
    LangeMcKenzieTapp2000 (lamcta99.ps, Sections 2.1-2.2 pp. 2-4, Section 3.2 Theorem 3.3 and \
    Remarks pp. 11-13)."
  scope := "Proves CleanRevSPACE enc s = DSPACE enc s for every space bound s : ℕ → ℕ and every \
    injective binary encoding enc : α ↪ List Bool (universe-polymorphic in α), \
    CleanRevPSPACE enc = PSPACE enc (also universe-polymorphic in α, matching PSPACE), and \
    CleanRevL enc = L enc (for α : Type, matching L), in the Boolean, input-saving, multitape \
    Turing.MultiTapeTM model (read-only input tape, k read-write Bool work tapes, and write-only \
    output tape). CleanRevSPACE requires IsReversible, garbage-free halting \
    (ComputesFunTidilyInTimeAndSpace: all work tapes blank, all work heads at 0, and input head \
    restored to its initial position, clearing the iterative-deepening fenceTape S₀ marker tapes \
    by exact step-by-step uncomputation), and zero live non-clamping predecessors of \
    tm.initCfg input; matching LangeMcKenzieTapp2000's reverse-halting Remark (Section 3.2, \
    pp. 12-13), both the source Remark and Lean start reverse execution from the output of a \
    forward computation and detect and halt at the initial configuration initCfg in input-saving \
    mode. Both CleanRevSPACE enc s and DSPACE enc s (as well as RevSPACE enc s) use a \
    machine-dependent affine visited work-tape space allowance c₁ * s n + c₂ (with \
    n = (enc a).length), and the constructed reversible simulator changes these constants \
    (mapping (c₁, c₂) on k work tapes to (4 * (k + 1) * c₁, 4 * (k + 1) * c₂ + 14 * (k + 1)) on \
    2 * (k + 1) work tapes), so the Lean result is a class equality at that affine allowance \
    rather than literal same-space accounting. Because the model has a read-only input tape and \
    the simulator performs reversible iterative deepening on the fence radius S = 0, 1, 2, ... \
    via an in-place Euler tour before uncomputing, no space-constructibility or log₂ ≤ s \
    hypothesis is required, matching LangeMcKenzieTapp2000's coverage of nonconstructible bounds \
    and read-only-input extension to sublinear space (Section 3.2, pp. 11-13). Also preserves the \
    uncleaned (dirty-halting) corollaries RevSPACE_eq_DSPACE, RevL_eq_L, and \
    RevPSPACE_eq_PSPACE (where RevSPACE uses RevDecidableInTimeAndSpace, permitting work-tape \
    garbage and unreset heads and omitting reverse-halting from the class predicate). Remaining \
    differences from LangeMcKenzieTapp2000 Theorem 3.3 and Remarks (pp. 11-13): the Boolean, \
    input-saving, multitape model deciding languages / Boolean indicators (rather than general \
    multi-bit space-bounded functions f), machine-dependent affine space accounting \
    c₁ * s n + c₂ rather than literal same-space accounting, and the preserved dirty-halting \
    RevSPACE corollaries."
