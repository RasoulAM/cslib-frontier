/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Distributed.Raft.Safety
import CslibFrontier.Computability.Distributed.Raft.Figure8Counterexample

/-!
# Result registry entries for Raft consensus
-/

register_result "raft-safety-properties" where
  title := "Fixed-cluster, non-recovery Raft consensus safety properties (Election Safety, \
    Leader Append-Only, Log Matching, Leader Completeness, and State Machine Safety)"
  topic := "distributed computing"
  original := true
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "Figure 3 safety properties (Election Safety, Leader Append-Only, Log Matching, \
        Leader Completeness, State Machine Safety; background)",
      locator := "Figure 2, p. 308; Figure 3 and Figure 4, p. 309; §§5.2-5.4.3, pp. 309-313" }
  ]
  theorems := [
    Cslib.Distributed.Raft.raft_electionSafety,
    Cslib.Distributed.Raft.raft_leaderAppendOnly,
    Cslib.Distributed.Raft.raft_logMatching,
    Cslib.Distributed.Raft.raft_leaderCompleteness,
    Cslib.Distributed.Raft.raft_stateMachineSafety
  ]
  corollaries := [
    Cslib.Distributed.Raft.raft_appliedAt_mono
  ]
  scope := "Independent fixed-cluster, non-recovery intermediate formalization (original := true) \
    toward Ongaro and Ousterhout (USENIX ATC 2014) over a fixed finite cluster \
    [Fintype P] [DecidableEq P] and arbitrary command type [DecidableEq V] in the ghost-free \
    Figure-2 operational Cslib.LTS raftLts (reusing strict-majority quorum intersection from \
    Paxos.majorityQuorums, restricting .startElection to followers and candidates per \
    Figure 2/4, and carrying matchIdx on RaftMsg.appendEntriesReply for asynchronous reply \
    matching). raft_leaderCompleteness uses CommittedInTrace, covering §5.3 commitments in both \
    trace orders (xl₁ <+: xl₂ ∨ xl₂ <+: xl₁) including majority reply completion after the \
    term-t leader steps down. AppliedAt models local commitment at 1 ≤ i ≤ commitIndex (with \
    raft_appliedAt_mono proving persistence of a single committed log entry once \
    i ≤ commitIndex, from which commitIndex monotonicity follows at i = commitIndex) without an \
    explicit lastApplied counter or client state-machine execution transition. Correspondence to \
    Figure 2 with volatile-memory crash-recovery restarts, explicit client state-machine \
    execution (lastApplied), universal fair-execution or timed post-GST liveness (§5.6, \
    pp. 313-314; Liveness.lean proves only constructive sole-candidate finite reachability), \
    dynamic cluster membership changes (§6, pp. 314-315), and log compaction (extended technical \
    report [29] §7; USENIX ATC 2014 §7 on p. 315 is a 6-line omission stub) remains open under \
    #23389."

register_result "raft-figure8-counterexample" where
  title := "Necessity of Raft's current-term commit rule via Figure-8 safety counterexample \
    (non-recovery Figure-2 model)"
  topic := "distributed computing"
  original := true
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "Figure 8 safety violation when committing entries from previous terms \
        (background)",
      locator := "§5.4.2, Figure 8, p. 312" }
  ]
  theorems := [
    Cslib.Distributed.Raft.exists_raft_figure8_safety_violation
  ]
  scope := "Independent fixed-cluster, non-recovery formulation (original := true): explicit \
    reachable Fin 5 execution in RaftNoCurrentTermCommit (identical to raftLts except \
    advanceCommitIndex omits logTerm st.log k = st.currentTerm, using strictly Figure-2 \
    transitions with .startElection restricted to followers and candidates) adapting Figure 8 \
    (a) -> (b) -> (c) -> (d). Because volatile-memory crash-recovery restarts are not modeled \
    (tracked in #23389), the paper's crashes and restarts are replaced by higher-term \
    RequestVote step-downs (with LogUpToDate vote denial): S1 (0) commits term-2 entry ⟨2, 20⟩ \
    at index 2 in term 4 (which exact raftLts rejects), and S5 (4) later wins term 5 with votes \
    from S2 (1), S3 (2), and itself ({S2, S3, S5}), overwrites index 2 on S2 and S3, and commits \
    ⟨3, 30⟩ at index 2."
