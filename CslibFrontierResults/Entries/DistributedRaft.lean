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
import CslibFrontier.Computability.Distributed.Raft.Liveness
import CslibFrontier.Computability.Distributed.Raft.ClientSM
import CslibFrontier.Computability.Distributed.Raft.Linearizability
import CslibFrontier.Computability.Distributed.Raft.FairLiveness
import CslibFrontier.Computability.Distributed.Raft.TimedLiveness
import CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs
import CslibFrontier.Computability.Distributed.Raft.Reconfig.Figure10Counterexample
import CslibFrontier.Computability.Distributed.Raft.Reconfig.Safety
import CslibFrontier.Computability.Distributed.Raft.Snapshot.Safety

/-!
# Result registry entries for Raft consensus
-/

register_result "raft-safety-properties" where
  title := "Crash-recovery Raft consensus safety properties (Election Safety, Leader Append-Only, \
    Log Matching, Leader Completeness, and State Machine Safety)"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "Figure 3 safety properties (Election Safety, Leader Append-Only, Log Matching, \
        Leader Completeness, State Machine Safety)",
      locator := "Figure 2, p. 308; Figure 3 and Figure 4, p. 309; §§5.2-5.5, pp. 309-313" }
  ]
  theorems := [
    Cslib.Distributed.Raft.raft_electionSafety,
    Cslib.Distributed.Raft.raft_leaderAppendOnly,
    Cslib.Distributed.Raft.raft_logMatching,
    Cslib.Distributed.Raft.raft_leaderCompleteness,
    Cslib.Distributed.Raft.raft_stateMachineSafety
  ]
  corollaries := [
    Cslib.Distributed.Raft.raft_committed_log_durable,
    Cslib.Distributed.Raft.raft_appliedAt_mono_of_noRestart,
    Cslib.Distributed.Raft.raftSM_lastApplied_le_commitIndex,
    Cslib.Distributed.Raft.raftSM_smState_eq_execLog,
    Cslib.Distributed.Raft.raftSM_smrLogAgreement,
    Cslib.Distributed.Raft.raftSM_stateMachineSafety
  ]
  review := .recorded
  scope := "Fixed-cluster crash-recovery Raft formalization over [Fintype P] [DecidableEq P] and \
    arbitrary command type [DecidableEq V] in the ghost-free Figure-2 operational Cslib.LTS \
    raftLts (reusing strict-majority quorum intersection from Paxos.majorityQuorums, restricting \
    .startElection to followers and candidates per Figure 2/4, modeling arbitrary volatile-memory \
    crash-recovery restarts via .restart / ServerState.restartStep per Figure 2 and §5.5 that \
    preserve persistent (currentTerm, votedFor, log) while resetting volatile fields, and carrying \
    explicit matchIdx on RaftMsg.appendEntriesReply for asynchronous reply matching). \
    raft_leaderCompleteness uses CommittedInTrace across both trace orders \
    (xl₁ <+: xl₂ ∨ xl₂ <+: xl₁), including majority reply completion after the term-t leader steps \
    down or crashes. AppliedAt models local commitment at 1 ≤ i ≤ commitIndex \
    (raft_committed_log_durable proves unconditional log durability across restarts; \
    raft_appliedAt_mono_of_noRestart proves AppliedAt persistence along restart-free \
    continuations), while ClientSM.lean extends raftLts with explicit volatile lastApplied, \
    deterministic Consensus.SMRSpec execution, and restart-replay equivalence \
    (raftSM_smState_eq_execLog, raftSM_smrLogAgreement, raftSM_stateMachineSafety)."

register_result "raft-figure8-counterexample" where
  title := "Necessity of Raft's current-term commit rule via Figure-8 safety counterexample"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "Figure 8 safety violation when committing entries from previous terms",
      locator := "§5.4.2, Figure 8, p. 312" }
  ]
  theorems := [
    Cslib.Distributed.Raft.exists_raft_figure8_safety_violation
  ]
  review := .recorded
  scope := "Explicit reachable Fin 5 execution in RaftNoCurrentTermCommit (identical to raftLts \
    except advanceCommitIndex omits logTerm st.log k = st.currentTerm, using strictly Figure-2 \
    transitions with .startElection restricted to followers and candidates and genuine \
    .restart 0 / .restart 4 volatile crash-recovery transitions) matching literal Figure 8 \
    (a) -> (b) -> (c) -> (d): S1 (0) commits term-2 entry ⟨2, 20⟩ at index 2 in term 4 (which \
    exact raftLts rejects), S1 crashes and recovers (.restart 0), and S5 (4) wins term 5 with \
    votes from {S2, S3, S4, S5}, overwrites index 2 on S2 and S3, and commits ⟨3, 30⟩ at \
    index 2."

register_result "raft-client-linearizability" where
  title := "Herlihy-Wing linearizability of crash-recovery Raft client state-machine replication \
    (serial deduplication and ReadIndex reads)"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014Extended,
      theorem := "§8 linearizable client interaction (serial-number deduplication and ReadIndex \
        read-only queries)",
      locator := "§8, p. 13" },
    { paper := HerlihyWing1990,
      theorem := "Linearizability (L1-L2)",
      locator := "§2.2, pp. 468-469" },
    { paper := SelaHerlihyPetrank2021,
      theorem := "Definition 4.1 (amended L2 linearizability)",
      locator := "§4, p. 6 (arXiv:2105.06737v2)" }
  ]
  theorems := [
    Cslib.Distributed.Raft.raftSM_isLinearizable,
    Cslib.Distributed.Raft.exists_stale_read_without_heartbeat
  ]
  corollaries := [
    Cslib.Distributed.Raft.raftSM_dedup_idempotent,
    Cslib.Distributed.Raft.raftSM_readIndex_ge_prior_commit,
    Cslib.Distributed.Raft.raftSM_effectiveLogAgreement
  ]
  review := .recorded
  scope := "History-instrumented crash-recovery Raft client SMR (raftHistLts over arbitrary \
    Consensus.SMRSpec State Cmd Output, RaftClientCmd noop/clientOp, volatile lastApplied, \
    smState, per-client serial deduplication sessions, and ReadIndex readTickets) proved \
    ConcurrentObjects.IsLinearizable against SeqSpec.ofMachine (raftSeqSpec spec), using amended \
    L2 (SelaHerlihyPetrank2021 Definition 4.1; sequential consistency follows via \
    IsLinearizable.isSequentiallyConsistent). Three safety-preserving modeling abstractions \
    relative to the paper text are explicit: (1) .confirmReadHeartbeat p q cid checks \
    (s.raft.servers q).currentTerm ≤ rt.term atomically without placing AppendEntries heartbeat \
    packets in msgs or mutating q.currentTerm (any concrete asynchronous heartbeat round trip \
    answered positively refines into this step); (2) HasCurrentTermCommit permits .startRead once \
    any current-term entry is committed rather than requiring a dedicated start-of-term .noop; \
    and (3) .returnWrite p cid allows any server holding the cached session entry to reply. \
    exists_stale_read_without_heartbeat gives a concrete Fin 3 negative witness showing omitting \
    the majority heartbeat check breaks IsLinearizable."

register_result "raft-fair-gst-liveness" where
  title := "Universal fair-execution and timed post-GST Raft election, follower catch-up, and \
    commit liveness"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "§5.6 timing and availability (post-stabilization election stability and commit \
        liveness under broadcastTime << electionTimeout << MTBF)",
      locator := "§5.6, pp. 313-314; Figure 2, p. 308" },
    { paper := DworkLynchStockmeyer1988,
      theorem := "Partial synchrony (post-GST message delay bound Δ)",
      locator := "§2.1, pp. 293-294; §4.1, pp. 303-304" }
  ]
  theorems := [
    Cslib.Distributed.Raft.raft_timed_heartbeat_stability,
    Cslib.Distributed.Raft.raft_timed_postGST_election_bound,
    Cslib.Distributed.Raft.raft_timed_follower_catchUp,
    Cslib.Distributed.Raft.raft_timed_postGST_commit_bound,
    Cslib.Distributed.Raft.raft_timed_postGST_commit_bound_caughtUp,
    Cslib.Distributed.Raft.exists_raft_heartbeat_timeout_violation
  ]
  corollaries := [
    Cslib.Distributed.Raft.CausalDelayBounded.toMaxDelayBounded,
    Cslib.Distributed.Raft.maxDelayBounded_to_causal_of_strictMono,
    Cslib.Distributed.Raft.exists_max_logUpToDate_in_quorum,
    Cslib.Distributed.Raft.raft_fair_election_liveness,
    Cslib.Distributed.Raft.raft_fair_follower_catchUp,
    Cslib.Distributed.Raft.raft_fair_commit_liveness,
    Cslib.Distributed.Raft.exists_fair_raft_omegaExecution,
    Cslib.Distributed.Raft.exists_raft_splitVote_livelock,
    Cslib.Distributed.Raft.raft_sole_candidate_elects_and_commits
  ]
  review := .recorded
  scope := "Universal OmegaExecution fair-delivery and timed post-GST liveness over crash-recovery \
    raftLts. Randomized election timeouts are abstracted into an operational strict-majority \
    isolation window (RaftPostStabilizationWindow / RaftPostStabilizationFair: from step k₀, an \
    up-to-date candidate L ∈ Q starts term t with no restarts, competing elections, or higher-term \
    interference on Q). TimedLiveness projects timestamped executions onto Consensus.TimedTrace \
    via AsyncNet.Envelope, bridging CausalDelayBounded to Consensus.MaxDelayBounded \
    (PartialSyncTiming.lean): proves §5.6 heartbeat leadership retention under hInt + Δ < eTimeout \
    (raft_timed_heartbeat_stability), bounded post-GST election (≤ 2 * Δ + c_el), follower \
    nextIndex backtracking catch-up (≤ D * (2 * Δ + c_send)), and bounded post-GST commit \
    (≤ (2 * D + 3) * Δ + (D + 2) * c_send + c_comm, or ≤ 3 * Δ + 2 * c_send + c_comm when caught \
    up), under explicit local leader reaction bounds (RaftTimedCommitReacts, PeriodicHeartbeats, \
    TimeoutRespectsContact). Includes non-vacuity witness exists_fair_raft_omegaExecution (Fin 3) \
    and negative witnesses exists_raft_splitVote_livelock (Fin 2 crash-free drop-free infinite \
    split-vote livelock) and exists_raft_heartbeat_timeout_violation (when 0 < hInt and \
    eTimeout ≤ hInt + Δ)."

register_result "raft-joint-consensus-reconfig" where
  title := "Joint-consensus Raft cluster membership reconfiguration safety and Figure-10 \
    direct-switch split-brain counterexample"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014,
      theorem := "§6 cluster membership changes via joint consensus (Figures 10-11, Figure 3 \
        safety across C_old -> C_{old,new} -> C_new, and Issue 2 removed-leader step-down)",
      locator := "§6, pp. 314-315, Figures 10-11; Figure 3, p. 309" }
  ]
  theorems := [
    Cslib.Distributed.Raft.reconfig_electionSafety,
    Cslib.Distributed.Raft.reconfig_leaderAppendOnly,
    Cslib.Distributed.Raft.reconfig_logMatching,
    Cslib.Distributed.Raft.reconfig_leaderCompleteness,
    Cslib.Distributed.Raft.reconfig_stateMachineSafety,
    Cslib.Distributed.Raft.reconfig_no_disjoint_active_quorums,
    Cslib.Distributed.Raft.reconfig_leader_stepDown_on_removal
  ]
  corollaries := [
    Cslib.Distributed.Raft.reconfig_embeds_fixed_raft,
    Cslib.Distributed.Raft.exists_direct_reconfig_split_brain
  ]
  review := .recorded
  scope := "Operational joint-consensus Raft LTS (reconfigLts initCfg over ReconfigPayload V P \
    with RaftConfig.single / RaftConfig.joint, reusing strict-majority quorum intersection from \
    Paxos.majorityQuorums): servers follow activeConfig (latest committed or uncommitted log \
    config entry), leaders enforce at-most-one-uncommitted-config two-phase transitions \
    (CanProposeJoint: single C_old -> joint C_old C_new; CanProposeNew: joint -> single C_new) \
    and non-voting catch-up replication to arbitrary dst : P (§6 Issue 1), self-removed leaders \
    step down immediately upon committing C_new without counting themselves in C_new majorities \
    (reconfig_leader_stepDown_on_removal, §6 Issue 2), and servers may crash and recover via \
    .restart. Proves all five Figure-3 safety properties plus Figure-11 \
    reconfig_no_disjoint_active_quorums by coupled strong induction on term, embeds fixed-cluster \
    raftLts conservatively (reconfig_embeds_fixed_raft), and exhibits the Figure-10 Fin 5 \
    split-brain counterexample under unsafe direct switches \
    (exists_direct_reconfig_split_brain). Section 6 Issue 3 (disregarding RequestVote within a \
    minimum election timeout) is a liveness guard not modeled in the untimed safety LTS, and \
    reconfiguration is formalized separately from log compaction (Snapshot.*)."

register_result "raft-log-compaction-snapshots" where
  title := "Raft log compaction, InstallSnapshot RPC safety, and snapshot-restart replay \
    equivalence"
  topic := "distributed computing"
  sources := [
    { paper := OngaroOusterhout2014Extended,
      theorem := "§7 log compaction and InstallSnapshot RPC (Figures 12-13, Figure 3 safety, and \
        state-machine snapshot replay)",
      locator := "§7, pp. 11-13, Figures 12-13; Figure 3, p. 5" }
  ]
  theorems := [
    Cslib.Distributed.Raft.snap_snapshotState_eq_execLog,
    Cslib.Distributed.Raft.snap_electionSafety,
    Cslib.Distributed.Raft.snap_leaderAppendOnly,
    Cslib.Distributed.Raft.snap_logMatching,
    Cslib.Distributed.Raft.snap_leaderCompleteness,
    Cslib.Distributed.Raft.snap_stateMachineSafety,
    Cslib.Distributed.Raft.snap_smState_agree,
    Cslib.Distributed.Raft.snap_restart_replay_equiv
  ]
  review := .recorded
  scope := "Fixed-cluster crash-recovery Raft with log compaction and InstallSnapshot RPC \
    (snapLts spec over [Fintype P] [DecidableEq P] and arbitrary deterministic \
    Consensus.SMRSpec State Cmd Output; USENIX ATC 2014 §7 on p. 315 is an omission stub pointing \
    to OngaroOusterhout2014Extended §7). Persistent server state stores \
    (currentTerm, votedFor, snapshotIndex, snapshotTerm, snapshotState, suffix log), and .restart \
    resets volatile commitIndex/lastApplied to snapshotIndex and smState to snapshotState. \
    Formal-setting deviations noted explicitly: (1) SnapMsg.installSnapshot transfers \
    snapshotState atomically in a single message rather than via Figure-13 byte-chunk framing \
    (offset, data[], done, receiver steps 2-4), while modeling Figure-13 receiver steps 1 and 5-8 \
    (stale-term rejection, stale-snapshot ignore guard lastIncludedIndex ≤ snapshotIndex, Step-6 \
    suffix retention on matching index/term, and Step-7/8 full log discard plus state-machine \
    reset); (2) SnapMsg.installSnapshotReply carries explicit success and lastIncludedIndex \
    fields for asynchronous reply correlation; and (3) fixed-cluster snapshots are formalized \
    separately from §6 dynamic cluster membership changes (lastConfig in Figure 12; reconfig \
    lives in Raft.Reconfig.*)."
