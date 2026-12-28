/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.MachineLearning.OnlineLearning.SequentialShattering

/-!
# Collected results: Rakhlin–Sridharan–Tewari sequential Sauer–Shelah tree-covering bound
-/

register_result "rakhlin-sridharan-tewari-sequential-sauer-shelah" where
  title :=
    "Sequential Sauer–Shelah zero-covering bound in terms of scale-1 sequential fat-shattering"
  topic := "online learning"
  sources := [
    { paper := RakhlinSridharanTewari2015,
      theorem := "Theorem 5",
      locator := "author revised manuscript emp_proc_dep_revised.pdf, Section 6, Theorem 7, \
        p. 11 (published PTRF Theorem 5 numbering cross-verified in arXiv:1006.1138 p. 6)" }
  ]
  theorems := [
    Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_of_seqFatDim_le,
    Cslib.MachineLearning.OnlineLearning.exists_seqTree_cover_le_exp_pow,
    Cslib.MachineLearning.OnlineLearning.seqCoverSum_eq_add_one_pow_of_le,
    Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_of_littlestoneDim_le,
    Cslib.MachineLearning.OnlineLearning.exists_bool_seqTree_cover_le_exp_pow
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against \
    RakhlinSridharanTewari2015 (author revised manuscript emp_proc_dep_revised.pdf, Section 6 \
    Theorem 7 p. 11; published PTRF Theorem 5 numbering verified via authors' JMLR companion \
    arXiv:1006.1138 p. 6; SpringerLink typeset page p. 122 unavailable due to HTTP 503): all five \
    theorems faithfully formalize the sequential Sauer-Shelah zero-covering bound and its K = 1 \
    Littlestone specialization. Pinned source: Rakhlin, Sridharan & Tewari revised manuscript \
    (2013-09-19, PTRF 2015), https://www.mit.edu/~rakhlin/papers/emp_proc_dep_revised.pdf (SHA-256 \
    42f386ac14efce24); published Theorem 5 numbering cross-verified via authors' JMLR companion \
    https://arxiv.org/pdf/1006.1138.pdf (SHA-256 65a22266239c7597)."
  scope := "Arbitrary domain α, discrete {0, …, K}-valued class H : Set (α → Fin (K + 1)) with \
    scale-1 sequential fat-shattering dimension seqFatDim (finClassToReal H) 1 ≤ d (generalizing \
    fat₁(F, Z) = d to an upper bound; SeqFatShatters uses Definition 7 margin γ / 2), and any \
    depth-n complete binary instance tree x : SeqTree α n. Constructs a finite exact sequential \
    cover V : Finset (SeqTree (Fin (K + 1)) n) with V.card ≤ ∑_{i ≤ d} C(n, i) K^i for all \
    n, d ≥ 0 (per-tree form bounding N(0, F, n) = sup_z N(0, F, z)), giving \
    (V.card : ℝ) ≤ (e K n / d)^d for d ≤ n and 1 ≤ K, collapsing to (K + 1)^n for n ≤ d \
    (seqCoverSum_eq_add_one_pow_of_le), and specializing at K = 1 via \
    seqFatDim_bool_one_eq_littlestoneDim to Boolean classes with littlestoneDim H ≤ d."
