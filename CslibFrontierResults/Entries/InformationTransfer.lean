/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.DataStructure.PrefixSums.CellProbe.InformationTransfer

/-! # Pătraşcu–Demaine `Ω(log n)` dynamic partial sums cell-probe lower bound -/

register_result "patrascu-demaine-partial-sums-lower-bound" where
  title := "Pătraşcu–Demaine Ω(log n) cell-probe lower bound for dynamic partial sums"
  topic := "data structures"
  sources := [
    { paper := PatrascuDemaine2006,
      theorem := "Theorem 2.1 (symmetric update/sum bound)",
      locator := "arXiv:cs/0502041v2, §2.1, Theorem 2.1, p. 3 and §5.6, bit reversal, p. 13" }
  ]
  theorems := [
    Cslib.DataStructure.PrefixSums.CellProbe.card_mul_le_sum_seqProbes,
    Cslib.DataStructure.PrefixSums.CellProbe.exists_le_mul_seqProbes,
    Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_stateTransitionImpl,
    Cslib.DataStructure.PrefixSums.CellProbe.log_le_mul_amortized_of_stateTransitionImpl,
    Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedSeqProbes_of_randomized,
    Cslib.DataStructure.PrefixSums.CellProbe.exists_le_mul_expectedSeqProbes_of_randomized,
    Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_randomized_stateTransitionImpl,
    Cslib.DataStructure.PrefixSums.CellProbe.log_le_mul_amortized_of_randomized_stateTransitionImpl,
    Cslib.DataStructure.PrefixSums.CellProbe.le_mul_amortized_of_obliviousSequenceImpl
  ]
  corollaries := [
    Cslib.CellProbe.IndexedScheme.runInterval_transferOverlay_eq,
    Cslib.CellProbe.IndexedScheme.card_mul_le_sum_card_infoTransfer,
    Cslib.CellProbe.IndexedScheme.sum_nodeInfoTransfer_le_seqProbes
  ]
  scope := "Dynamic partial sums over ZMod (2 ^ w) (PrefixSums.spec (ZMod (2 ^ w))) on an array \
    of length n ≥ 1 in the cell-probe model with S ≤ 2 ^ (c * w) memory cells of w ≥ 1 bits. \
    Covers the symmetric amortized Ω(log n) lower bound Nat.log 2 n ≤ 4 * (c + 1) * (tu + tq) \
    (in particular Nat.log 2 n ≤ 8 * (tu + tq) when S ≤ 2 ^ w) with zero initial potential, for \
    deterministic step-indexed schemes (IndexedScheme), certified deterministic \
    StateTransitionImpls, and zero-error (Las Vegas) randomized schemes (Randomized.Scheme, \
    Randomized.StateTransitionImpl, ObliviousSequenceImpl), proved via the problem-independent \
    binary-tree information transfer framework and cell-probe Yao averaging. The hard sequences \
    fix the indices by bit reversal (§5.6) and randomize only update values. Each touched index \
    is updated once from zero, so addition agrees with assignment on these sequences. The \
    random-index interval bound of Lemma 5.1, asymmetric trade-offs, select queries, \
    bounded-error Monte Carlo schemes and dynamic connectivity reductions are outside this scope."
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    PatrascuDemaine2006 arXiv:cs/0502041v2 (SHA-256 5cf90f4d), recorded at \
    https://github.com/cslib-community/cslib-frontier/pull/11534#issuecomment-7454897009 \
    (agent review only). \
    Yao1977 is historical credit for the averaging argument (paywalled, unverified)."
