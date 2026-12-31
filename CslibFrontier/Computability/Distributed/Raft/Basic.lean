/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
public import CslibFrontier.Computability.Distributed.Raft.Safety
public import CslibFrontier.Computability.Distributed.Raft.Figure8Counterexample
public import CslibFrontier.Computability.Distributed.Raft.Liveness
public import CslibFrontier.Computability.Distributed.Raft.ClientSM
public import CslibFrontier.Computability.Distributed.Raft.Linearizability
public import CslibFrontier.Computability.Distributed.Raft.FairLiveness
public import CslibFrontier.Computability.Distributed.Raft.TimedLiveness
public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Defs
public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Figure10Counterexample
public import CslibFrontier.Computability.Distributed.Raft.Reconfig.Safety
public import CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs
public import CslibFrontier.Computability.Distributed.Raft.Snapshot.Safety

/-!
# Ongaro-Ousterhout Raft Consensus Algorithm

Barrel module re-exporting the Raft consensus formalization covering [OngaroOusterhout2014] and
[OngaroOusterhout2014Extended]:
* Core crash-recovery Raft state machine (`Defs`), all five Figure-3 safety properties and
  crash-recovery durability (`Safety`), the Figure-8 crash-recovery counterexample
  (`Figure8Counterexample`), and constructive sole-candidate finite reachability (`Liveness`).
* Explicit volatile state-machine execution (`lastApplied`, `smState`), client serial-number
  deduplication, and ReadIndex tickets (`ClientSM`), together with Herlihy-Wing linearizability
  and a stale-read negative witness (`Linearizability`).
* Universal fair-execution election and commit liveness with split-vote livelock (`FairLiveness`),
  and timed post-GST election/commit bounds and heartbeat stability under `MaxDelayBounded`
  (`TimedLiveness`).
* Dynamic cluster membership changes via joint consensus `C_old -> C_{old,new} -> C_new`
  (`Reconfig.Defs`), the Figure-10 unsafe direct-switch counterexample
  (`Reconfig.Figure10Counterexample`), and full Figure-3 plus Figure-11 / Issue-2 safety across
  reconfigurations and restarts (`Reconfig.Safety`).
* Log compaction and `InstallSnapshot` RPC over an arbitrary deterministic `Consensus.SMRSpec`
  (`Snapshot.Defs`), with Figure-3 safety, state-machine agreement, and snapshot-restart replay
  equivalence (`Snapshot.Safety`).

All internal shadow simulations and stratified inductive invariants (`LogLemmas`, `Shadow`,
`TermInvariant`, `LogReplInvariant`, `CoreInvariant`, `Reconfig.Invariant`, `Snapshot.Invariant`)
remain private.

**Model scope and formal-setting notes:**
* Strict-majority quorum intersection is reused from
  `CslibFrontier.Computability.Distributed.Paxos.Quorums` (`Paxos.majorityQuorums`). The core
  asynchronous `Cslib.LTS` (`raftLts`) allows arbitrary message reordering, duplication, packet
  loss (`.drop`), stuttering (`.stutter`), and volatile crash-recovery restarts (`.restart`,
  preserving persistent `currentTerm`, `votedFor`, and `log` while resetting volatile fields),
  restricts `.startElection` to followers and candidates (`role ≠ .leader`), and carries explicit
  `matchIdx` on `RaftMsg.appendEntriesReply` (and `success`/`lastIncludedIndex` on
  `SnapMsg.installSnapshotReply`) for asynchronous reply correlation.
* In `ClientSM` and `Linearizability`, `.confirmReadHeartbeat` models ReadIndex majority heartbeat
  confirmation as an atomic cross-server check (`currentTerm ≤ rt.term`, refined by concrete
  asynchronous heartbeat rounds), `HasCurrentTermCommit` generalizes a dedicated start-of-term
  `.noop` commit to any current-term committed entry, and `.returnWrite` permits any server with
  the cached session entry to reply. `IsLinearizable` uses amended L2 ([SelaHerlihyPetrank2021],
  Definition 4.1).
* In `FairLiveness` and `TimedLiveness`, randomized election timeouts are abstracted into an
  operational majority isolation window (`RaftPostStabilizationWindow` /
  `RaftPostStabilizationFair`), and post-GST message delivery bounds reuse
  `Consensus.MaxDelayBounded` (`PartialSyncTiming.lean`).
* In `Snapshot.Defs` and `Snapshot.Safety`, `SnapMsg.installSnapshot` transfers `snapshotState`
  atomically rather than via Figure-13 byte-chunk framing (`offset`, `data[]`, `done`, receiver
  steps 2-4), while modeling receiver steps 1 and 5-8 (stale-term rejection, stale-snapshot
  ignore guard, Step-6 suffix retention, and Step-7/8 log discard and state-machine reset).
* Joint-consensus reconfiguration (`Reconfig.*`, §6) and log compaction / snapshots
  (`Snapshot.*`, extended §7) are formalized as separate tracks over fixed-cluster crash-recovery
  Raft rather than a combined reconfiguration-plus-snapshot composition (`lastConfig` in
  Figure 12); §6 Issue 3 (minimum-election-timeout `RequestVote` disregard) is a liveness guard
  not modeled in the untimed `reconfigLts` safety model.

## Main definitions

* `Cslib.Distributed.Raft.LogEntry`, `ServerRole`, `ServerState`, `RaftMsg`, `raftLts`,
  `RaftReachable`, `CommittedAt`, `CommittedInTrace`, `AppliedAt`, `RaftNoCurrentTermCommit`:
  core crash-recovery Raft LTS, commitment predicates, and Figure-8 unsafe variant.
* `Cslib.Distributed.Raft.RaftClientCmd`, `dedupSMRSpec`, `ReadTicket`, `RaftSMState`,
  `raftSMLts`, `raftSeqSpec`, `RaftHistState`, `raftHistLts`, `RaftHistNoHeartbeat`: client
  state-machine execution, deduplication, ReadIndex, and history-instrumented linearizability LTS.
* `Cslib.Distributed.Raft.RaftPostStabilizationWindow`, `RaftPostStabilizationFair`,
  `raftTimedTrace`, `CausalDelayBounded`, `TimeoutRespectsContact`, `PeriodicHeartbeats`,
  `RaftTimedCommitReacts`: fair-execution and timed post-GST liveness predicates.
* `Cslib.Distributed.Raft.RaftConfig`, `ReconfigPayload`, `activeConfig`, `lastConfigIndex`,
  `reconfigLts`, `ReconfigReachable`, `ReconfigCommittedInTrace`, `DirectReconfigLts`: joint
  consensus reconfiguration LTS and unsafe direct-switch variant.
* `Cslib.Distributed.Raft.SnapServerState`, `SnapMsg`, `SnapState`, `SnapAction`,
  `compactedLastIndex`, `compactedLogEntry?`, `compactedLogTerm`, `snapLts`, `SnapReachable`,
  `SnapCommittedInTrace`, `SnapAppliedAt`: compacted-log and `InstallSnapshot` LTS.

## Main results

* Core safety and Figure 8: `raft_electionSafety`, `raft_leaderAppendOnly`, `raft_logMatching`,
  `raft_leaderCompleteness`, `raft_stateMachineSafety`, `raft_committed_log_durable`,
  `raft_appliedAt_mono_of_noRestart`, `exists_raft_figure8_safety_violation`.
* Client SMR and linearizability: `raftSM_lastApplied_le_commitIndex`, `raftSM_smState_eq_execLog`,
  `raftSM_smrLogAgreement`, `raftSM_effectiveLogAgreement`, `raftSM_stateMachineSafety`,
  `raftSM_dedup_idempotent`, `raftSM_readIndex_ge_prior_commit`, `raftSM_isLinearizable`,
  `exists_stale_read_without_heartbeat`.
* Fair and timed GST liveness: `raft_sole_candidate_elects_and_commits`,
  `exists_max_logUpToDate_in_quorum`, `raft_fair_election_liveness`, `raft_fair_follower_catchUp`,
  `raft_fair_commit_liveness`, `exists_fair_raft_omegaExecution`,
  `exists_raft_splitVote_livelock`, `CausalDelayBounded.toMaxDelayBounded`,
  `raft_timed_heartbeat_stability`, `raft_timed_postGST_election_bound`,
  `raft_timed_follower_catchUp`, `raft_timed_postGST_commit_bound`,
  `raft_timed_postGST_commit_bound_caughtUp`, `exists_raft_heartbeat_timeout_violation`.
* Joint-consensus reconfiguration: `quorum_inter_single`, `quorum_inter_joint_left`,
  `quorum_inter_joint_right`, `quorum_inter_joint_both`, `reconfig_embeds_fixed_raft`,
  `exists_direct_reconfig_split_brain`, `reconfig_electionSafety`, `reconfig_leaderAppendOnly`,
  `reconfig_logMatching`, `reconfig_leaderCompleteness`, `reconfig_stateMachineSafety`,
  `reconfig_no_disjoint_active_quorums`, `reconfig_leader_stepDown_on_removal`.
* Log compaction and snapshots: `snap_snapshotState_eq_execLog`, `snap_electionSafety`,
  `snap_leaderAppendOnly`, `snap_logMatching`, `snap_leaderCompleteness`,
  `snap_stateMachineSafety`, `snap_smState_agree`, `snap_restart_replay_equiv`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], pp. 305-319 (Figure 2, p. 308; Figures 3-4, p. 309;
  §§5.2-5.6, pp. 309-314; Figure 8, p. 312; §6, pp. 314-315, Figures 10-11; §7 omission stub,
  p. 315)
* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm (Extended
  Version)*, Stanford University Technical Report, May 20, 2014][OngaroOusterhout2014Extended],
  pp. 1-18 (§7, pp. 11-13, Figures 12-13; §8, p. 13)
* [M. P. Herlihy and J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*, ACM TOPLAS 12(3), 1990][HerlihyWing1990], §2.2, pp. 468-469
* [G. Sela, M. Herlihy, and E. Petrank, *Brief Announcement: Linearizability: A Typo*,
  PODC 2021][SelaHerlihyPetrank2021], §4, Definition 4.1, p. 6
* [C. Dwork, N. Lynch, and L. Stockmeyer, *Consensus in the Presence of Partial Synchrony*,
  JACM 35(2), 1988][DworkLynchStockmeyer1988], §2.1, pp. 293-294; §4.1, pp. 303-304
* [L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*,
  CACM 21(7), 1978][Lamport1978]
-/
