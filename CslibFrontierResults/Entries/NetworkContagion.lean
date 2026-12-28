/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Network.Contagion

/-!
# Collected results: networked coordination games and Morris's contagion threshold
-/

register_result "morris-progressive-nonprogressive-contagion" where
  title := "Equivalence of progressive and nonprogressive finite contagious sets"
  topic := "game theory"
  sources := [
    { paper := Kleinberg2007, theorem := "Theorem 24.1", locator := "Section 24.2, p. 617" },
    { paper := Morris2000,
      theorem := "Lemma 2 (equivalence of [3] and [4])",
      locator := "Review of Economic Studies 67(1), 2000, Appendix, p. 75" }
  ]
  theorems := [
    Cslib.GameTheory.Network.exists_finset_isContagious_bestResponseStep_iff_progressiveStep
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kleinberg2007 \
    (CUP 2007, Ch. 24, Section 24.2, Theorem 24.1, p. 617) and Morris2000 (Rev. Econ. Stud. 67(1), \
    2000, Appendix Lemma 2, p. 75): \
    exists_finset_isContagious_bestResponseStep_iff_progressiveStep faithfully formalizes the \
    equivalence between existence of finite progressive and nonprogressive contagious sets. Pinned \
    sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); \
    https://snap.stanford.edu/class/cs224w-readings/morris98contagion.pdf (SHA-256 \
    54d34c28003a31af)."
  scope := "Locally finite undirected simple graphs G : SimpleGraph V and real thresholds q ≤ 1 \
    (covering Kleinberg's standing assumptions of countably infinite locally finite graphs and \
    0 < q < 1). Uses the cross-multiplied best-response step h_q(S) = {v | q * d_v ≤ |N(v) ∩ S|} \
    (ties broken in favor of B) and progressive step h̄_q(S) = S ∪ h_q(S), with IsContagious \
    requiring eventual permanent conversion of every vertex (∀ w, ∃ k, ∀ j ≥ k, w ∈ step^[j] S). \
    Discarding isolated vertices from h̄_q^ℓ(S) yields a finite nonprogressive witness without \
    excluding isolated vertices."

register_result "morris-contagion-threshold-le-half" where
  title := "Morris's 1/2 upper bound on the contagion threshold of infinite graphs"
  topic := "game theory"
  sources := [
    { paper := Kleinberg2007,
      theorem := "Theorem 24.2",
      locator := "Chapter 24, Section 24.2, p. 618" },
    { paper := Morris2000,
      theorem := "Proposition 3 (and Definition 1)",
      locator := "Review of Economic Studies 67(1), 2000, Section 4, p. 69 \
        (Definition 1, Section 2, p. 61)" }
  ]
  theorems := [
    Cslib.GameTheory.Network.not_isContagious_progressiveStep_of_half_lt,
    Cslib.GameTheory.Network.not_isContagious_bestResponseStep_of_half_lt,
    Cslib.GameTheory.Network.contagionThreshold_le_half
  ]
  review := .agentReviewed
  reviewNote := "Separate-context non-author AI primary-source check (Gemini, 2026-12-27, commit \
    f8f729208858, #23185 / results/source-check-audit.md; not human review) against Kleinberg2007 \
    (CUP 2007, Ch. 24, Section 24.2, Theorem 24.2, p. 618) and Morris2000 (Rev. Econ. Stud. \
    67(1), 2000, Section 4 Proposition 3 p. 69 and Section 2 Definition 1 p. 61): all three \
    theorems match both sources cleanly; populated Morris2000 locator and corrected scope so \
    sSup is attributed as a formalization refinement rather than Morris's Definition 1 (which \
    writes max using his uniform degree bound M on p. 59). Pinned sources: \
    https://raw.githubusercontent.com/ImaginationZ/CGT-MD2013/master/Noam%20Nisan%2C%20Tim%20Roughgarden%2C%20Eva%20Tardos%2C%20Vijay%20V.%20Vazirani%20Algorithmic%20game%20theory%20%202007.pdf \
    (SHA-256 676e027e8455e608); \
    https://snap.stanford.edu/class/cs224w-readings/morris98contagion.pdf (SHA-256 \
    54d34c28003a31af)."
  scope := "Infinite locally finite simple graphs G : SimpleGraph V with no isolated vertices \
    (∀ v, 0 < G.degree v; implied by G.Connected on any infinite vertex type). Positive degree \
    makes the neighbor fraction d_v^B / d_v well-defined and rules out isolated vertices \
    trivially adopting B under the tie-breaking rule 0 ≥ q * 0 (on ⊥ : SimpleGraph ℕ, ∅ is \
    contagious for every q). The contagion threshold is formalized as sSup over q ∈ [0, 1] \
    admitting a finite contagious set, refining the maximum wording of Kleinberg (p. 615) and \
    Morris Definition 1 (p. 61 and Footnote 9, which assumes a uniform degree bound M on p. 59) \
    to general locally finite graphs without a uniform degree bound; it coincides with sSup over \
    (0, 1) on every locally finite graph."
