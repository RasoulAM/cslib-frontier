/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ChongHanLam.Threads

/-!
# The threads compute the minimum spanning forest (Chong, Han and Lam)
-/

register_result "chong-han-lam-threads-forest" where
  title := "The concurrent threads of Chong, Han and Lam report the stages of Borůvka's \
    algorithm, and so the minimum spanning forest"
  topic := "graph algorithms"
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Correctness of the algorithm of concurrent threads: Thread i, which \
        receives the edge sets B_(a_(j-1)+1) to B_(a_j) in Phase j for a_j = i - ⌊i / 2^j⌋ \
        and runs ⌊log i⌋ phases, reports an edge set B_i of procedure Iterative-MST, so \
        that B[1, ⌊log n⌋], the union of the reports, is the minimum spanning tree",
      locator := "Journal of the ACM 48(2): the stages and their union on p. 301, what \
        Thread i computes on p. 302, the schedule of §3.2 on pp. 303–304, the requirements \
        R1 to R5 of §4 on pp. 305–307 with the summary of what they give at the end of the \
        last phase on p. 307, the opening of §5 on pp. 307–308, which sets up the induction \
        over the phases that preserves them, and §5.4 with procedure Thread i on \
        pp. 316–317" }
  ]
  theorems := [
    Cslib.Algorithms.ChongHanLam.isStaged_report,
    Cslib.Algorithms.ChongHanLam.upTo_report_eq_msf
  ]
  corollaries := [
    Cslib.Algorithms.ChongHanLam.requirements_report
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-27 at commit da23fec73f by a Claude agent that did not write \
    the code, in a separate context (agent review, not human review), against \
    ChongHanLam2001, Journal of the ACM 48(2), pp. 300–308 and 316–317 \
    (https://doi.org/10.1145/375827.375847; PDF of the journal article, 27 pages, SHA-256 \
    69d3e5fe, statements read from page images), and the Lean declarations reach, cap, \
    lists, report, report_eq, reach_log, cap_log, State, output, Requirements, lighterAt, \
    initial, step, between, upTo, IsStaged, msf, the two registered theorems and the \
    corollary. The 6-point record is \
    https://github.com/cslib-community/cslib-frontier/pull/23136#issuecomment-8112968566; \
    the same agent checked the locator's pages for the requirements and the opening of §5 \
    at commit 5869f87da8, \
    https://github.com/cslib-community/cslib-frontier/pull/23136#issuecomment-8113535222. \
    Not checked: the proofs step by step, the build, and §6 of the paper. Confirmed faithful \
    with the deviations stated in scope."
  scope := "Graph facts only: no machine, no time and no processor bound. Not covered: \
    the supersteps at which the phases run (§3.2), the merging of lists by pointers (§3.3), \
    and the bounds of §6. reach i j = i - ⌊i / 2 ^ j⌋ is the paper's a_j, and cap i j = 2 ^ \
    ⌊i / 2 ^ j⌋ - 1 is the length bound of the lists of Thread i after Phase j. lists ends w \
    S bound B i j are the lists of Thread i after Phase j, given reports B. Phase 0 stores \
    at every vertex its cap i 0 = 2 ^ i - 1 lightest edges (initial, of the entry chong-han- \
    lam-thread-requirements, with the deviations stated there). Phase j + 1 is one step (of \
    the entry chong-han-lam-phase-preservation, with the deviations stated there) that \
    receives the reports reach i j + 1 to reach i (j + 1), drops a merged list with more \
    than bound (cap i j) entries, and cuts the lists to cap i (j + 1) entries. report ends w \
    S bound i is the report of Thread i: the edges stored below the threshold of their list \
    (output) after Phase ⌊log₂ i⌋, where the thread reads the reports of the threads before \
    it. It is defined by recursion on i, and report_eq is its equation. Deviation: the paper \
    drops a merged list with more than c ^ 2 entries, where c is the length bound before the \
    phase. Here bound is a parameter and the theorems ask for c ^ 2 ≤ bound c, so that a \
    program may test against a larger bound. isStaged_report: for injective w and S without \
    loops and parallel edges, the reports are stages in the sense of the entry chong-han- \
    lam-lightest-leaving-edge-stages. upTo_report_eq_msf: if moreover the vertex type is \
    finite and |V| < 2 ^ (n + 1), the union of the reports 1 to n is msf ends w S. The paper \
    takes a connected graph with distinct weights (p. 300) and has n = ⌊log₂ |V|⌋ (p. 301); \
    here the graph need not be connected and the result is the forest. requirements_report: \
    after every phase the lists of a thread satisfy Requirements for the reports it has \
    received, with length bound cap i j; it is stated for every j, also past the last phase \
    of the thread. The paper does not say that the graph has no loops or parallel edges; its \
    count of the edges at a vertex on p. 302 presupposes it, and both theorems fail with \
    either. With two vertices, the edge between them and a lighter loop, Thread 1 reports \
    the loop (n = 1). With vertices u, v, z, y, three parallel edges between u and v, three \
    between z and y, and one edge between v and z that is the heaviest, every vertex of \
    Thread 2 stores three parallel edges, all of them are removed as internal, and no thread \
    up to n = 2 reports the edge between v and z. These two arguments were made by hand on \
    the definitions and are not Lean statements."
