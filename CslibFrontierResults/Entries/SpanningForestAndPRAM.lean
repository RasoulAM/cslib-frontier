/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM

/-!
# Logspace / `L`-uniform `NC²` minimum spanning forest and `CREW` Brent scheduling
-/

register_result "threshold-cycle-property-msf" where
  title := "Cycle-property threshold characterization of the canonical tie-broken minimum \
    spanning forest on weighted multigraphs"
  topic := "graph algorithms"
  sources := [
    { paper := NisanTaShma1995,
      theorem := "Section 2.3, Claim 2.4.1 (spanning-forest edge membership via non-connectivity \
        in strictly lighter subgraph, extended here to weighted multigraphs)",
      locator := "Chicago Journal of Theoretical Computer Science 1995, Article 1 \
        (cjtcs.cs.uchicago.edu/articles/1995/1/cj95-01.pdf), §2.3 p. 6 (PDF p. 8; §2.3 begins \
        on p. 5 / PDF p. 7)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF_isMinSpanningForest
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask_map_weightedEdges
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against NisanTaShma1995 CJTCS 1995 Art. 1 \
    (https://cjtcs.cs.uchicago.edu/articles/1995/1/cj95-01.pdf, SHA-256 514d5938, §2.3 \
    Claim 2.4.1 p. 6 / PDF p. 8), plus Lean declarations IsMinSpanningForest, \
    canonicalThresholdMSF_isMinSpanningForest, and canonicalMSFMask_map_weightedEdges. Background \
    reference Kruskal1956 (https://www.cmat.edu.uy/~marclan/TAG/Sellanes/Kruskal.pdf, SHA-256 \
    2f6272b0, visually inspected pp. 48–50 / PDF pp. 2–4) was moved out of sources because \
    sequential Construction A and uniqueness are not registered here; paywalled CLRS2009 Ch. 23 \
    was not inspected directly. Confirmed faithful."
  scope := "For every finite weighted multigraph edge list es : List (WeightedEdge n ℕ) (allowing \
    self-loops, parallel edges, equal weights, and disconnected components), selecting each \
    non-loop edge e_i whose endpoints are disconnected in strictLighterGraph es i (under \
    quadratic index tie-breaking msfTieWeight m w i = (m * m + 1) * w + i) yields an exact \
    IsMinSpanningForest with respect to the original weights. Kruskal1956 proves uniqueness and \
    optimality of Construction A on connected graphs with distinct positive real edge lengths; \
    NisanTaShma1995 Claim 2.4.1 states the non-connectivity edge characterization for the \
    unweighted lexicographically first spanning forest; textbook cycle-property presentation in \
    CLRS2009 Chapter 23 is uninspected locally."

register_result "msf-in-logspace-and-nc2" where
  title := "Minimum spanning forest search in FL and decision problems in L and L-uniform NC²"
  topic := "space complexity"
  sources := [
    { paper := NisanTaShma1995,
      theorem := "Section 2.3, Lemma 2.4 (spanning forest reduces to USTCON, extended here to \
        weighted MSF in FL / L / L-uniform NC²)",
      locator := "Chicago Journal of Theoretical Computer Science 1995, Article 1 \
        (cjtcs.cs.uchicago.edu/articles/1995/1/cj95-01.pdf), §2.3 p. 6 (PDF p. 8; §2.3 begins \
        on p. 5 / PDF p. 7)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.computableInLogSpace_canonicalMSFMask,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_mem_L,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_mem_L,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_image_mem_LUniformNC_two,
    Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_image_mem_LUniformNC_two
  ]
  corollaries := [
    Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFWeight_map_weightedEdges,
    Cslib.Circuits.Boolean.ParallelMSF.mem_minSpanningForestWeightLe_iff
  ]
  review := .recorded
  scope := "Unconditional deterministic MultiTapeTM logspace (FL / L) and fan-in-2 De Morgan \
    LogspaceUniformNC 2 membership for canonical tie-broken minimum spanning forest search \
    (canonicalMSFMask), edge-membership decision (MinSpanningForestEdgeMem), and total-weight \
    threshold decision (MinSpanningForestWeightLe) on binary-encoded multigraphs with nonnegative \
    natural-number (ℕ) weights only (RawWeightedMultigraph, WeightedGraphEdgeQuery, \
    WeightedGraphWeightBound via enc_structure, allowing self-loops, parallel edges, equal \
    weights, and disconnected components; signed or real weights are out of scope). Both decision \
    sets validate that every edge in edges has both endpoints strictly less than numVerts, \
    rejecting out-of-bounds raw instances; canonicalMSFMask and MinSpanningForestEdgeMem select \
    the unique canonical MSF under quadratic index tie-breaking (msfTieWeight), while \
    canonicalMSFWeight_map_weightedEdges and mem_minSpanningForestWeightLe_iff bridge \
    MinSpanningForestWeightLe to IsMinSpanningForest on well-typed List (WeightedEdge n ℕ) \
    inputs. Combines NisanTaShma1995's spanning-forest reduction to USTCON (extended to \
    ℕ-weighted multigraphs via quadratic tie-breaking), Reingold2008's USTCON ∈ L, and \
    Borodin1977's simulation L ⊆ NL ⊆ LogspaceUniformNC 2."

register_result "brent-crew-work-span-scheduling" where
  title := "Brent work-span scheduling bounds on synchronous CREW active-task DAGs"
  topic := "algorithms"
  sources := [
    { paper := Brent1974,
      theorem := "Section 4, Lemma 2 (p-processor scheduling bound t + (q - t) / p)",
      locator := "J. ACM 21(2):201–206 (April 1974), author PDF \
        (maths-people.anu.edu.au/~brent/pd/rpb022.pdf), §4 p. 204 (PDF p. 4)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.ParallelMSF.greedy_makespan_le_of_crewSchedule,
    Cslib.Circuits.Boolean.ParallelMSF.exists_brentSchedule_of_crewSchedule
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit 0d67ba64b3 by reviewer-t1-1c-shard4 (agent review, \
    not human review) against Brent1974 author PDF \
    (https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf, SHA-256 17548bc4, §4 Lemma 2 p. 204) \
    and Lean declarations CREWStage, crewPrec, crewActiveWork, greedy_makespan_le_of_crewSchedule, \
    and exists_brentSchedule_of_crewSchedule. Confirmed faithful. Paywalled CLRS2009 Thm. 27.1 \
    was not inspected directly and is omitted from sources."
  scope := "Instantiates Brent's scheduling lemma (CslibFrontier.Algorithms.Lean.Scheduling.Brent) \
    on the unit-time precedence DAG (crewPrec sched) of active tasks in any T-stage static-write \
    synchronous CREWStage P M schedule with active work W = crewActiveWork sched. For every \
    p ≥ 1, every greedy p-processor schedule completes in at most W / p + T steps \
    (greedy_makespan_le_of_crewSchedule), and there exists a feasible p-processor schedule with \
    p * makespan ≤ W + (p - 1) * T (exists_brentSchedule_of_crewSchedule). Does not cover \
    Brent1974 Theorem 1's arithmetic-expression tree restructuring; textbook reference CLRS2009 \
    Theorem 27.1 is uninspected locally."
