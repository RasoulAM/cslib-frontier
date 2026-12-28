/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TermGraphUnification

/-!
# Collected results on term DAGs and unrestricted unifiability of explicit terms
-/

register_result "term-dag-finite-unification" where
  title := "Finite unifiability on general and simple term DAGs is P-complete"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Theorems 1 and 2, finite decision parts",
      locator := "Definitions and the P upper bound in §§2.1–2.3, printed pp. 37–40 \
        (PDF pp. 3–6). General and simple DAGs in §§3–4, printed pp. 42 and 45 \
        (PDF pp. 8 and 11)" }
  ]
  theorems := [
    Cslib.Complexity.TermGraphUnification.unifiable_logSpaceComplete,
    Cslib.Complexity.TermGraphUnification.simpleUnifiable_logSpaceComplete
  ]
  corollaries := [
    Cslib.Complexity.TermGraphUnification.equations_unifiable_iff,
    Cslib.Complexity.TermGraphUnification.equations_logSpace,
    Cslib.Complexity.TermGraphUnification.logSpaceReducible,
    Cslib.Complexity.TermGraphUnification.toDAG_spec,
    Cslib.Complexity.TermGraphUnification.toDAG_logSpace,
    Cslib.Complexity.TermGraphQuery.prefixTraversal_eq,
    Cslib.Complexity.TermGraphQuery.prefixTraversal_logSpace,
    Cslib.Complexity.TermGraphQuery.listEncode_length_le,
    Cslib.Complexity.TermGraphUnification.fromDAG_logSpace,
    Cslib.Complexity.TermGraphUnification.fromDAG_eq,
    Cslib.Complexity.TermGraphUnification.fromDAG_toDAG,
    Cslib.Complexity.TermGraphUnification.enc_toDAG_mem_iff
  ]
  scope := "Deterministic logspace many-one P-completeness for one finite substitution on \
    both terms selected by a bit string. The table has unary indices and binary names. \
    A function symbol includes its arity. Both languages reject malformed words, out-of-range \
    indices and invalid DAGs. The simple case also checks that only leaves are shared."
  review := .recorded
  reviewNote := "Kept .recorded after the #23185 pass (commit f8f729208858; not human review): the \
    cited published JLP 1(1):35-50 (1984) printed/PDF page locators (pp. 37-40, 42, 45) in sources \
    could not be directly verified because Elsevier ScienceDirect returned HTTP 403. Lean \
    statements and definitions were inspected with zero internal defects and match the authors' \
    open technical report MIT/LCS/TM-257 (March 1984 DTIC scan \
    https://archive.org/download/DTIC_ADA139939/DTIC_ADA139939.pdf, SHA-256 ce17f4200fc412cc: \
    Sections 2.1-2.3 pp. 3-6, Theorem 1 p. 8, Theorem 2 p. 9; see also the Nov 1983 CSAIL copy \
    pinned in explicit-unrestricted-unification-logspace-p-complete). Model/conventions notes: the \
    reverse translation (§2.1, p. 38) recovers the exact equation bits in logspace on a valid \
    simple DAG when both selected terms use the fixed signature, with each term having at most \
    (rows + argument slots + 1) symbols. We do not prove a linear time bound; DKM use RAM \
    conventions and ask for a most general unifier graph on success, while our proof on multitape \
    machines reduces the rows to one explicit equation and transfers hardness by translating \
    fixed-signature prefix terms to a simple DAG."

register_result "term-dag-unrestricted-unification" where
  title := "Unrestricted unifiability on general and simple term DAGs is P-complete"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Proposition 1 and Theorems 1 and 2, unrestricted decision parts",
      locator := "Definitions and criterion in §§2.1–2.3, printed pp. 37–40 (PDF pp. 3–6). \
        Membership and hardness in §§3–4, printed pp. 42 and 45–46 \
        (PDF pp. 8 and 11–12)" }
  ]
  theorems := [
    Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_logSpaceComplete,
    Cslib.Complexity.TermGraphUnification.simpleUnrestrictedUnifiable_logSpaceComplete
  ]
  corollaries := [
    Cslib.Complexity.unifiable_subset_unrestrictedUnifiable,
    Cslib.Complexity.mem_unrestrictedUnifiable_iff_finite_support,
    Cslib.TermRewriting.TermGraph.Valid.unrestrictedUnifiable_iff,
    Cslib.Complexity.TermGraphUnification.noClash_iff,
    Cslib.Complexity.TermGraphUnification.computableInPolyTime_noClash,
    Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_mem_P,
    Cslib.Complexity.TermGraphUnification.simpleUnrestrictedUnifiable_mem_P
  ]
  scope := "Both languages use the same bit strings and validity conditions as their finite \
    counterparts. A single substitution may assign arbitrary infinite trees. Whenever a \
    solution exists, a finitely supported one exists. The input DAG is finite. Its quotient \
    by the least correspondence equivalence may have cycles. Only a clash of ranked function \
    symbols prevents a solution."
  review := .recorded
  reviewNote := "Kept .recorded after the #23185 pass (commit f8f729208858; not human review): the \
    cited published JLP 1(1):35-50 (1984) printed/PDF page locators (pp. 37-40, 42, 45-46) in \
    sources could not be directly verified because Elsevier ScienceDirect returned HTTP 403. Lean \
    statements and definitions were inspected with zero internal defects and match the authors' \
    open technical report MIT/LCS/TM-257 (March 1984 DTIC scan \
    https://archive.org/download/DTIC_ADA139939/DTIC_ADA139939.pdf, SHA-256 ce17f4200fc412cc: \
    Proposition 1 p. 5, Theorem 1 p. 8, Theorem 2 p. 9; see also the Nov 1983 CSAIL copy pinned in \
    explicit-unrestricted-unification-logspace-p-complete). Model/conventions notes: deterministic \
    logspace many-one reductions on multitape machines; we decide existence without returning a \
    most general unifier, and the same simple DAG construction proves both lower bounds because a \
    true circuit forces distinct constants to agree even for infinite images."

register_result "explicit-unrestricted-unification-logspace-p-complete" where
  title := "Unrestricted unifiability of explicit first-order terms is P-complete"
  topic := "structural complexity"
  sources := [
    { paper := DworkKanellakisMitchell1984,
      theorem := "Unrestricted unification on strings via the simple DAG translation and \
        Theorem 2 (decision part)",
      locator := "MIT-LCS-TM-257 (Nov 1983), Abstract (p. 1), Sections 1 (pp. 1-2), 2.1-2.3 \
        (pp. 3-6), and 4 Theorem 2 (pp. 9-10)" }
  ]
  theorems := [Cslib.Complexity.Unification.unrestrictedUnifiable_logSpaceComplete]
  corollaries := [
    Cslib.Complexity.cyclic_mem_unrestrictedUnifiable_diff_unifiable,
    Cslib.Complexity.unifiable_ssubset_unrestrictedUnifiable,
    Cslib.Complexity.TermGraphUnification.unrestrictedUnifiable_embed_iff,
    Cslib.Complexity.TermGraphUnification.enc_toDAG_mem_unrestricted_iff
  ]
  scope := "Deterministic logspace many-one P-completeness for two well-formed finite terms \
    over one binary constructor, two constants and natural-number variables. Each prefix \
    symbol is a framed binary number. One substitution may assign possibly infinite trees."
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    DworkKanellakisMitchell1984 MIT-LCS-TM-257 (Nov 1983, SHA-256 eb5d5b3e): verified Abstract (p. \
    1), Sec. 1 (pp. 1-2), Sec. 2.1-2.3 simple DAG translation and Proposition 1 (pp. 3-6), and \
    Sec. 4 Theorem 2 (pp. 9-10); typeset JLP 1(1) 1984 pagination (pp. 35-40, 45-46) was not \
    separately verified. unrestrictedUnifiable_logSpaceComplete and its 4 corollaries match with \
    documented multitape/decision-predicate conventions. Pinned source: Dwork-Kanellakis-Mitchell \
    MIT-LCS-TM-257 pre-publication technical report \
    (https://groups.csail.mit.edu/tds/papers/Dwork/TM-257.pdf, Nov 1983, 20 pp., SHA-256 \
    eb5d5b3e64d763a9). Model/conventions notes: we decide existence on encoded instances using \
    multitape machines; DKM use RAM conventions and also discuss producing a most general unifier \
    graph. Translating to simple DAGs preserves solvability even with extra symbols in the target \
    signature. The two outcomes in the proof of Theorem 2 (p. 45) give P-hardness for every \
    language between finite and unrestricted unifiability (see \
    Unification.mcvToUnification_mem_iff and Unification.logSpaceHard_of_subset in \
    explicit-finite-unification-logspace-p-complete)."
