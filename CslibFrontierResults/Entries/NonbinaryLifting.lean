/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.Lifting.DagLifting.Nonbinary
import CslibFrontier.Logics.Propositional.CuttingPlanes.LinkedCliqueCollision

/-! # Index lifting with nonbinary output alphabets -/

register_result "nonbinary-index-triangle-lifting" where
  title := "Nonbinary index lifting for triangle DAGs"
  topic := "communication complexity"
  sources := [
    { paper := DeRezendeVinyals2025,
      theorem := "Theorem 11, equation (5)",
      locator := "CCC 2025, §2, p. 36:6, DOI 10.4230/LIPIcs.CCC.2025.36" }
  ]
  theorems := [Cslib.Communication.Lifting.nonbinary_lifting]
  corollaries := [Cslib.Logic.PL.CuttingPlanes.clique_communication_bound]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by reviewer-codex-edemaine-23943 at \
    commit 635d656211 against DeRezendeVinyals2025 (CCC 2025, LIPIcs 339, paper 36), §2 \
    p. 36:6, Theorem 11 (5) with the preceding model paragraphs, and §3 Lemma 19 for the grid: \
    https://github.com/cslib-community/cslib-frontier/pull/23943#issuecomment-8154374462. \
    The six points cover the model, randomness, gadget, alphabet, premises and constants for \
    (5); the linked proof corollary is an independent application. Agent review, not human \
    review."
  scope := "Finite positive n, m, c and width lower bound w. Narrow unfolds covering subcube \
    DAGs as trees of the same width. TriangleDag counts every node. Integer scores suffice \
    by ranking the finitely many row and column scores. The result gives \
    m^w ≤ 2s (72 c w (floor(log₂(mn))+1))^w, implying the stated form with A=288 for mn≥2. \
    The linked proof corollary is an application to the complete pigeonhole grid."
