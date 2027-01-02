/-
Copyright (c) 2027 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.SetCover.NPComplete
import CslibFrontier.Computability.Complexity.Problems.SetPacking

/-! # NP-completeness of Set Packing and Set Cover (Karp's list) -/

register_result "karp-set-packing" where
  title := "Set Packing is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := Karp1972, theorem := "Main Theorem, problem 4 (SET PACKING)",
      locator := "pp. 94 (problem 4 in the list of the Main Theorem), 97 (CLIQUE ∝ SET PACKING); \
        definitions of ∝, NP and complete on pp. 88, 91 and 93" }
  ]
  theorems := [Cslib.Complexity.SetPacking_npComplete]
  corollaries := [
    Cslib.Complexity.SetPacking.mem_NP,
    Cslib.Complexity.polyTimeReducible_IndependentSet_SetPacking,
    Cslib.Complexity.SetPacking_npHard
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2027-01-01 read the scanned copy of \
    Karp1972 (https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf, SHA-256 \
    778c8b3507620a68, printed pp. 85-103) against SetPacking_npComplete, its corollaries and \
    the definitions they use at commit be3ac77935 \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293478193). \
    It passed all six points. Commit 4730c18b30 applies its locators and wording, and a delta \
    check by the same agent passed at 6202f95c50 \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293657694), \
    and commit 501031c96f applies its optional wording. After review, commit 056488833a made \
    the packing test reject out-of-range positions and gave SetCovering the instance structure \
    SetCoveringInstance; a second delta check by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293927378). \
    The checks did not inspect the Lean proofs or Garey and Johnson."
  scope := "Instances pair a list of sets of natural numbers (Karp's family {S_j}) with a binary \
    target k under encSetPacking; a yes-instance has at least k positions of the list whose \
    sets are pairwise disjoint. Any k is allowed (Karp takes a positive integer), and a set \
    listed twice occupies two positions, as in an indexed family. Native NP (a certificate \
    selects positions) and a native polynomial-time Karp reduction from IndependentSet: one \
    set per distinct declared vertex, listing the positions of the proper edges at that \
    vertex. The source's reduction from CLIQUE is the same construction on the complement \
    graph and is not stated separately. Garey and Johnson (Problem SP3) is cited in the module \
    but was not checked. Concrete witnesses are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/SetSystems.lean."

register_result "karp-set-cover" where
  title := "Set Covering is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := Karp1972, theorem := "Main Theorem, problem 6 (SET COVERING)",
      locator := "pp. 94 (problem 6 in the list of the Main Theorem), 98 (NODE COVER ∝ SET \
        COVERING); definitions of ∝, NP and complete on pp. 88, 91 and 93" }
  ]
  theorems := [
    Cslib.Complexity.SetCovering_npComplete,
    Cslib.Complexity.SetCover_npComplete
  ]
  corollaries := [
    Cslib.Complexity.polyTimeReducible_HittingSet_SetCovering,
    Cslib.Complexity.HittingSet.toSetCovering_mem_iff,
    Cslib.Complexity.polyTimeReducible_SetCovering_SetCover,
    Cslib.Complexity.polyTimeReducible_HittingSet_SetCover,
    Cslib.Complexity.SetCover_npHard
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check (not human review). A six-point check by a \
    separate-context Claude Code agent, not the author, on 2027-01-01 read the scanned copy of \
    Karp1972 (https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf, SHA-256 \
    778c8b3507620a68, printed pp. 85-103) against SetCover_npComplete, a since-replaced \
    restriction of SetCover to ground lists equal to the union, and the definitions they use \
    at commit be3ac77935 \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293478193). \
    It passed all six points and noted that the restriction matched Karp's SET COVERING only \
    up to an unformalized translation. Commit 4730c18b30 replaces it by SetCovering, Karp's \
    problem on its own instances, and SetCovering_npComplete, and applies the check's \
    locators and wording; a delta check by the same agent passed there at 6202f95c50 \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293657694), \
    finding SetCovering exactly Karp's problem 6 up to k = 0 and the list reading of the \
    family, and commit 501031c96f applies its optional wording. After review, commit \
    056488833a gave SetCovering the instance structure SetCoveringInstance, with encoded words \
    unchanged; a second delta check by the same agent passed there \
    (https://github.com/cslib-community/cslib-frontier/pull/25823#issuecomment-8293927378). \
    The checks did not inspect the Lean proofs or Garey and Johnson."
  scope := "SetCovering is Karp's SET COVERING on its own instances SetCoveringInstance: a \
    family of sets of natural numbers, as a list, and a binary budget k under encSetCovering; a \
    yes-instance has at most k members of the family, taken by position, whose union is the \
    union of the family. It is defined as SetCover with that union (List.flatten) as ground \
    list. SetCovering_npComplete is its NP-completeness. Any \
    k is allowed (Karp takes a positive integer). SetCover_npComplete is the NP-completeness \
    of SetCover itself, where a ground list is given separately and a cover must cover it; on \
    its own it does not give Karp's form. Hardness of both is a native polynomial-time Karp \
    reduction from HittingSet through the incidence dual HittingSet.toSetCover, whose elements \
    to cover are the positions of the listed subsets; HittingSet.toSetCovering keeps the \
    dual's family when every element of its ground list lies in one of its sets, so that the \
    ground list has exactly the members of the union, and otherwise returns the family [[0]] \
    with k = 0, which has no cover. NP membership of SetCovering \
    reduces to SetCover_mem_NP. The source's reduction from NODE COVER is not stated \
    separately. Garey and Johnson (Problem SP5) is cited in the module but was not checked. \
    Concrete witnesses are checked in \
    CslibFrontierTests/Computability/Complexity/Problems/SetSystems.lean."
