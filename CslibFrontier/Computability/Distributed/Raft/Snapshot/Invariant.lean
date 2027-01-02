/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs
public import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Internal Ghost Virtual Full-Log Simulation and Invariant for Raft Snapshots

Internal non-dropping ghost shadow simulation (`SnapShadow`, `snapShadowStep`, `snapShadowLts`)
and inductive invariant (`SnapInvariant`) coupling `snapLts` directly to M1's virtual full-log
shadow LTS (`RaftShadow`, `RaftInvariant` in
`CslibFrontier.Computability.Distributed.Raft.CoreInvariant`); not re-exported by
`CslibFrontier.Computability.Distributed.Raft.Basic`.

Each server's uncompacted virtual full log is `sh.fullLog p := (sh.raft.state.servers p).log`,
satisfying `(sh.fullLog p).drop snapshotIndex = log`, `logTerm (sh.fullLog p) snapshotIndex =
snapshotTerm`, `snapshotState = spec.execLog (((sh.fullLog p).take snapshotIndex).map cmd)`, and
`smState = spec.execLog (((sh.fullLog p).take lastApplied).map cmd)`. Local `.applyNext` and
`.takeSnapshot` stutter on `sh.raft`, while `.recvInstallSnapshot` simulates either a Step-6/stale
empty-`AppendEntries` stutter or a Step-7 prefix reset `L_is.take lastIncludedIndex`.

## Main definitions

* `Cslib.Distributed.Raft.SnapShadow`, `Cslib.Distributed.Raft.SnapShadow.fullLog`,
  `Cslib.Distributed.Raft.snapShadowInit`, `Cslib.Distributed.Raft.snapShadowStep`,
  `Cslib.Distributed.Raft.snapShadowLts`: ghost virtual full-log shadow state and LTS.
* `Cslib.Distributed.Raft.SnapServerProj`, `Cslib.Distributed.Raft.SnapMsgValid`,
  `Cslib.Distributed.Raft.SnapInvariant`, `Cslib.Distributed.Raft.SnapShadowSimResult`:
  operational-to-virtual projection invariant and simulation witness.

## Main results

* `Cslib.Distributed.Raft.snapMTr_sim_shadow`, `Cslib.Distributed.Raft.snapInvariant_init`,
  `Cslib.Distributed.Raft.snapInvariant_of_mTr`, `Cslib.Distributed.Raft.snapShadow_mTr_mono`,
  `Cslib.Distributed.Raft.snapShadow_mTr_leaderLog_suffix`,
  `Cslib.Distributed.Raft.two_state_snapShadows`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figures 2-3 (pp. 308-309), §§5.2-5.5, §7 stub (p. 315)
* D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm (Extended
  Version)*, Technical Report, Stanford University, May 20, 2014, §7 (pp. 11-13, Figures 12-13)
* In-repo foundations (`Copyright (c) 2026 Samuel Schlesinger`, `Authors: Samuel Schlesinger`):
  `CslibFrontier.Computability.Distributed.Raft.CoreInvariant` and
  `CslibFrontier.Computability.Distributed.Raft.Snapshot.Defs`
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Term-step-down and `execLog` prefix helpers -/

section Helpers

variable {P State Cmd Output : Type*}

private lemma snapStepTermDown_field {α : Type*} (f : SnapServerState P State Cmd → α)
    (hf : ∀ st t, f { st with
      currentTerm := t, role := .follower, votedFor := none, votesGranted := ∅ } = f st)
    (st : SnapServerState P State Cmd) (term : ℕ) : f (snapStepTermDown st term) = f st := by
  by_cases h : st.currentTerm < term <;> simp [snapStepTermDown, h, hf]

private lemma snapStepTermDown_snapshotIndex (st : SnapServerState P State Cmd) (term : ℕ) :
    (snapStepTermDown st term).snapshotIndex = st.snapshotIndex :=
  snapStepTermDown_field SnapServerState.snapshotIndex (fun _ _ => rfl) st term

private lemma snapStepTermDown_snapshotTerm (st : SnapServerState P State Cmd) (term : ℕ) :
    (snapStepTermDown st term).snapshotTerm = st.snapshotTerm :=
  snapStepTermDown_field SnapServerState.snapshotTerm (fun _ _ => rfl) st term

private lemma snapStepTermDown_log (st : SnapServerState P State Cmd) (term : ℕ) :
    (snapStepTermDown st term).log = st.log :=
  snapStepTermDown_field SnapServerState.log (fun _ _ => rfl) st term

private lemma snapStepTermDown_currentTerm_of_not_lt {st : SnapServerState P State Cmd} {term : ℕ}
    (h : ¬ term < (snapStepTermDown st term).currentTerm) :
    (snapStepTermDown st term).currentTerm = term ∧ st.currentTerm ≤ term := by
  by_cases hlt : st.currentTerm < term <;> simp [snapStepTermDown, hlt] at h ⊢ <;> omega

private lemma execLog_take_add (spec : Consensus.SMRSpec State Cmd Output)
    (fl : List (LogEntry Cmd)) {a b : ℕ} (hab : a ≤ b) :
    spec.execLog ((fl.take b).map LogEntry.cmd) =
      spec.execLogFrom (spec.execLog ((fl.take a).map LogEntry.cmd))
        (((fl.drop a).take (b - a)).map LogEntry.cmd) := by
  rw [← spec.execLog_append, ← List.map_append, ← List.take_add, Nat.add_sub_of_le hab]

private lemma execLog_take_succ (spec : Consensus.SMRSpec State Cmd Output)
    {fl : List (LogEntry Cmd)} {n : ℕ} {e : LogEntry Cmd} (he : logEntry? fl (n + 1) = some e) :
    (spec.step (spec.execLog ((fl.take n).map LogEntry.cmd)) e.cmd).1 =
      spec.execLog ((fl.take (n + 1)).map LogEntry.cmd) := by
  obtain ⟨hln, hget⟩ := List.getElem?_eq_some_iff.mp he
  rw [List.take_succ_eq_append_getElem hln, hget, List.map_append, List.map_singleton,
    spec.execLog_append, spec.execLogFrom_cons, spec.execLogFrom_nil]

end Helpers

/-! ### Coupled ghost virtual full-log shadow state and LTS -/

section ShadowDefs

variable {P State Cmd Output : Type*} [DecidableEq P] [DecidableEq Cmd]

/-- Ghost shadow state pairing non-dropping operational `SnapState` with an M1 `RaftShadow` whose
per-server logs `(raft.state.servers p).log` represent the uncompacted virtual full logs. -/
structure SnapShadow (P State Cmd : Type*) where
  /-- Operational state evolved via non-dropping `snapStepCore false`. -/
  state : SnapState P State Cmd
  /-- Coupled M1 virtual full-log shadow state. -/
  raft : RaftShadow P Cmd

/-- Ghost virtual full log of server `p` in shadow state `sh`. -/
@[expose] def SnapShadow.fullLog (sh : SnapShadow P State Cmd) (p : P) : List (LogEntry Cmd) :=
  (sh.raft.state.servers p).log

/-- Initial ghost shadow state. -/
@[expose] def snapShadowInit (spec : Consensus.SMRSpec State Cmd Output) :
    SnapShadow P State Cmd := ⟨snapInitState spec, shadowInit⟩

/-- M1 shadow restart step on `p` that retains volatile `commitIndex := snapIdx`. -/
private def raftRestartSnap (rsh : RaftShadow P Cmd) (p : P) (snapIdx : ℕ) : RaftShadow P Cmd :=
  let rsh₁ := shadowStep rsh (.restart p)
  { rsh₁ with state := { rsh₁.state with servers := fun q =>
    { rsh₁.state.servers q with
      commitIndex := if q = p then snapIdx else (rsh₁.state.servers q).commitIndex } } }

private def raftInsertMsg (rsh : RaftShadow P Cmd) (m : RaftMsg P Cmd) : RaftShadow P Cmd :=
  { rsh with state := { rsh.state with msgs := insert m rsh.state.msgs } }

/-- Step-6 suffix-retention guard: compacted log reaches `li` with matching term `lt`. -/
private abbrev SnapInstallMatch (st : SnapServerState P State Cmd) (li lt : ℕ) : Prop :=
  li ≤ compactedLastIndex st.snapshotIndex st.log ∧
    compactedLogTerm st.snapshotIndex st.snapshotTerm st.log li = lt

private def installSnapKeepsLog (st : SnapServerState P State Cmd)
    (term lastIdx lastTerm : ℕ) : Bool :=
  let st₁ := snapStepTermDown st term
  decide (term < st₁.currentTerm) || decide (lastIdx ≤ st₁.snapshotIndex) ||
    (decide (lastIdx ≤ compactedLastIndex st₁.snapshotIndex st₁.log) &&
      decide (compactedLogTerm st₁.snapshotIndex st₁.snapshotTerm st₁.log lastIdx = lastTerm))

omit [DecidableEq P] [DecidableEq Cmd] in
private lemma installSnapKeepsLog_eq_false {st : SnapServerState P State Cmd}
    {term lastIdx lastTerm : ℕ} (hrej : ¬ term < (snapStepTermDown st term).currentTerm)
    (hstale : ¬ lastIdx ≤ st.snapshotIndex) (hno6 : ¬ SnapInstallMatch st lastIdx lastTerm) :
    installSnapKeepsLog st term lastIdx lastTerm = false := by
  simp only [installSnapKeepsLog, snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
    snapStepTermDown_log, hrej, hstale, decide_false, Bool.false_or, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  exact not_and_or.mp hno6

private def snapToRaftStep (sh : SnapShadow P State Cmd) (act : SnapAction P State Cmd) :
    RaftShadow P Cmd :=
  match act with
  | .startElection p => shadowStep sh.raft (.startElection p)
  | .recvRequestVote p t c i lt => shadowStep sh.raft (.recvRequestVote p t c i lt)
  | .recvRequestVoteReply p t v g => shadowStep sh.raft (.recvRequestVoteReply p t v g)
  | .becomeLeader p => shadowStep sh.raft (.becomeLeader p)
  | .clientRequest p cmd => shadowStep sh.raft (.clientRequest p cmd)
  | .sendAppendEntries p dst count =>
    let st := sh.state.servers p
    let prevIdx := min (st.nextIndex dst - 1) (compactedLastIndex st.snapshotIndex st.log)
    raftInsertMsg sh.raft (.appendEntries st.currentTerm p dst prevIdx
      (compactedLogTerm st.snapshotIndex st.snapshotTerm st.log prevIdx)
      ((st.log.drop (prevIdx - st.snapshotIndex)).take count) st.commitIndex)
  | .recvAppendEntries p t l pi pt es lc =>
    shadowStep sh.raft (.recvAppendEntries p t l pi pt es lc)
  | .recvAppendEntriesReply p t f s m => shadowStep sh.raft (.recvAppendEntriesReply p t f s m)
  | .advanceCommitIndex p k => shadowStep sh.raft (.advanceCommitIndex p k)
  | .applyNext _ | .takeSnapshot _ _ | .drop _ | .stutter => sh.raft
  | .sendInstallSnapshot p dst =>
    let st := sh.state.servers p
    raftInsertMsg
      (raftInsertMsg sh.raft (.appendEntries st.currentTerm p dst 0 0
        ((sh.fullLog p).take st.snapshotIndex) st.snapshotIndex))
      (.appendEntries st.currentTerm p dst st.snapshotIndex st.snapshotTerm [] st.snapshotIndex)
  | .recvInstallSnapshot p term leader lastIdx lastTerm _ =>
    if installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm then
      shadowStep sh.raft (.recvAppendEntries p term leader lastIdx lastTerm [] lastIdx)
    else
      let entries := (sh.raft.leaderLog term).elim [] fun L => L.take lastIdx
      shadowStep sh.raft (.recvAppendEntries p term leader 0 0 entries lastIdx)
  | .recvInstallSnapshotReply p term follower succ lastIdx =>
    let st := sh.state.servers p
    if st.currentTerm < term ∨ (term = st.currentTerm ∧ st.role = .leader ∧ succ = true) then
      shadowStep sh.raft (.recvAppendEntriesReply p term follower succ lastIdx)
    else sh.raft
  | .restart p => raftRestartSnap sh.raft p (sh.state.servers p).snapshotIndex

/-- One non-dropping shadow transition of `SnapShadow` for action `act`. -/
def snapShadowStep [DecidableEq State] (spec : Consensus.SMRSpec State Cmd Output)
    (sh : SnapShadow P State Cmd) (act : SnapAction P State Cmd) : SnapShadow P State Cmd :=
  ⟨snapStepCore spec false sh.state act, snapToRaftStep sh act⟩

/-- Non-dropping shadow labelled transition system for Raft with snapshots. -/
def snapShadowLts [Fintype P] [DecidableEq State] (spec : Consensus.SMRSpec State Cmd Output) :
    LTS (SnapShadow P State Cmd) (SnapAction P State Cmd) :=
  ⟨fun sh act sh' => snapEnabled sh.state act ∧ sh' = snapShadowStep spec sh act⟩

end ShadowDefs

/-! ### Operational-to-shadow simulation -/

section ShadowSim

variable {P State Cmd Output : Type*}
  [Fintype P] [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]

omit [DecidableEq P] [DecidableEq State] [DecidableEq Cmd] in
private lemma snapEnabled_mono_msgs {s₁ s₂ : SnapState P State Cmd} {act : SnapAction P State Cmd}
    (hen : snapEnabled s₁ act) (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    snapEnabled s₂ act := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> simp only [snapEnabled] at hen ⊢ <;>
    first | exact hen | exact hsub hen | exact ⟨hen.1, hsub hen.2⟩

omit [Fintype P] in
private lemma snapStepCore_sim (spec : Consensus.SMRSpec State Cmd Output)
    {s₁ s₂ : SnapState P State Cmd} (act : SnapAction P State Cmd)
    (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    (snapStep spec s₁ act).msgs ⊆ (snapStepCore spec false s₂ act).msgs ∧
      (snapStep spec s₁ act).servers = (snapStepCore spec false s₂ act).servers := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> refine ⟨?_, rfl⟩ <;> dsimp only [snapStep, snapStepCore] <;>
    first | exact hsub | exact Finset.insert_subset_insert _ hsub |
      exact (Finset.erase_subset _ _).trans hsub

/-- Result of simulating a `snapLts` multi-step trace into `snapShadowLts`. -/
structure SnapShadowSimResult (spec : Consensus.SMRSpec State Cmd Output)
    (sh₀ : SnapShadow P State Cmd) (xl : List (SnapAction P State Cmd))
    (s : SnapState P State Cmd) : Prop where
  /-- Multi-step shadow trace witness. -/
  mtr : (snapShadowLts spec).MTr sh₀ xl (xl.foldl (snapShadowStep spec) sh₀)
  /-- Live operational messages are a subset of the non-dropping shadow messages. -/
  msgs_sub : s.msgs ⊆ (xl.foldl (snapShadowStep spec) sh₀).state.msgs
  /-- Server states agree identically between operational and shadow executions. -/
  servers_eq : s.servers = (xl.foldl (snapShadowStep spec) sh₀).state.servers
  /-- Shadow operational state equals the non-dropping fold `snapStepCore spec false`. -/
  state_eq :
    (xl.foldl (snapShadowStep spec) sh₀).state = xl.foldl (snapStepCore spec false) sh₀.state

/-- Every finite `snapLts` trace simulates into `snapShadowLts` with identical server states,
a superset of live messages, and operational state matching `snapStepCore spec false`. -/
theorem snapMTr_sim_shadow {spec : Consensus.SMRSpec State Cmd Output}
    {s₀ s : SnapState P State Cmd} {xl : List (SnapAction P State Cmd)}
    (hmtr : (snapLts spec).MTr s₀ xl s) (sh₀ : SnapShadow P State Cmd)
    (hsub : s₀.msgs ⊆ sh₀.state.msgs) (hserv : s₀.servers = sh₀.state.servers) :
    SnapShadowSimResult spec sh₀ xl s := by
  induction hmtr generalizing sh₀ with
  | refl => exact ⟨LTS.MTr.refl, hsub, hserv, rfl⟩
  | @stepL _ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hsub', hserv'⟩ := snapStepCore_sim spec act hsub hserv
    obtain ⟨hmtr', hs', hsv', hfold'⟩ := ih (snapShadowStep spec sh₀ act) hsub' hserv'
    exact ⟨LTS.MTr.stepL ⟨snapEnabled_mono_msgs hen hsub hserv, rfl⟩ hmtr', hs', hsv', hfold'⟩

end ShadowSim

/-! ### Coupled inductive invariant `SnapInvariant` -/

section InvariantDefs

variable {P State Cmd Output : Type*} [Fintype P] [DecidableEq P] [DecidableEq State]
  [DecidableEq Cmd]

/-- Per-server projection linking operational `SnapServerState` fields to the virtual full-log
`ServerState` in `sh.raft` and deterministic `spec.execLog` execution. -/
structure SnapServerProj (spec : Consensus.SMRSpec State Cmd Output)
    (st : SnapServerState P State Cmd) (rs : ServerState P Cmd) : Prop where
  /-- Operational and virtual `currentTerm` agree. -/
  currentTerm_eq : st.currentTerm = rs.currentTerm
  /-- Operational and virtual `votedFor` agree. -/
  votedFor_eq : st.votedFor = rs.votedFor
  /-- Operational and virtual `role` agree. -/
  role_eq : st.role = rs.role
  /-- Operational and virtual `votesGranted` agree. -/
  votesGranted_eq : st.votesGranted = rs.votesGranted
  /-- Operational and virtual `commitIndex` agree. -/
  commitIndex_eq : st.commitIndex = rs.commitIndex
  /-- Operational and virtual `matchIndex` agree. -/
  matchIndex_eq : st.matchIndex = rs.matchIndex
  /-- Snapshot boundary never exceeds `lastApplied`. -/
  snap_le_applied : st.snapshotIndex ≤ st.lastApplied
  /-- Applied index never exceeds `commitIndex`. -/
  applied_le_commit : st.lastApplied ≤ st.commitIndex
  /-- Uncompacted suffix `st.log` equals `rs.log.drop st.snapshotIndex`. -/
  log_eq_drop : rs.log.drop st.snapshotIndex = st.log
  /-- Snapshot boundary term equals `logTerm rs.log st.snapshotIndex`. -/
  snapTerm_eq : logTerm rs.log st.snapshotIndex = st.snapshotTerm
  /-- Snapshot state equals `spec.execLog` over the compacted prefix commands. -/
  snapState_eq : st.snapshotState = spec.execLog ((rs.log.take st.snapshotIndex).map LogEntry.cmd)
  /-- Volatile `smState` equals `spec.execLog` over the applied prefix commands. -/
  smState_eq : st.smState = spec.execLog ((rs.log.take st.lastApplied).map LogEntry.cmd)

/-- Pointwise validity predicate projecting each operational `SnapMsg` onto corresponding `RaftMsg`
witnesses in `rsh`. -/
@[expose] def SnapMsgValid (spec : Consensus.SMRSpec State Cmd Output)
    (rsh : RaftShadow P Cmd) : SnapMsg P State Cmd → Prop
  | .requestVote t c idx lt => RaftMsg.requestVote t c idx lt ∈ rsh.state.msgs
  | .requestVoteReply t v c g => RaftMsg.requestVoteReply t v c g ∈ rsh.state.msgs
  | .appendEntries t l d pi pt es lc => RaftMsg.appendEntries t l d pi pt es lc ∈ rsh.state.msgs
  | .appendEntriesReply t f l s m => RaftMsg.appendEntriesReply t f l s m ∈ rsh.state.msgs
  | .installSnapshotReply t f l s m => RaftMsg.appendEntriesReply t f l s m ∈ rsh.state.msgs
  | .installSnapshot t l d li lt ss =>
    1 ≤ li ∧ ∃ L, rsh.leaderLog t = some L ∧ li ≤ L.length ∧ lt = logTerm L li ∧
      ss = spec.execLog ((L.take li).map LogEntry.cmd) ∧
      RaftMsg.appendEntries t l d 0 0 (L.take li) li ∈ rsh.state.msgs ∧
      RaftMsg.appendEntries t l d li lt [] li ∈ rsh.state.msgs

/-- Combined inductive invariant for Raft with log compaction and `InstallSnapshot`:
M1's four-layer `RaftInvariant` on the coupled virtual full-log shadow `sh.raft`, together with
per-server projection `SnapServerProj` and pointwise message projection `SnapMsgValid`. -/
structure SnapInvariant (spec : Consensus.SMRSpec State Cmd Output)
    (sh : SnapShadow P State Cmd) : Prop where
  /-- M1 four-layer Raft safety invariant on the coupled virtual full-log shadow. -/
  raft_inv : RaftInvariant sh.raft
  /-- Every server's compacted operational state projects faithfully from `sh.raft`. -/
  server_proj : ∀ p, SnapServerProj spec (sh.state.servers p) (sh.raft.state.servers p)
  /-- Every operational packet projects faithfully into `sh.raft`. -/
  msg_proj : ∀ m ∈ sh.state.msgs, SnapMsgValid spec sh.raft m

end InvariantDefs

/-! ### Coupled M1 `RaftShadow` preservation lemmas -/

section RaftHelpers

variable {P Cmd : Type*} [Fintype P] [DecidableEq P] [DecidableEq Cmd]

private lemma raftInvariant_insert_ae {rsh : RaftShadow P Cmd} (hinv : RaftInvariant rsh)
    {p dst : P} {pi lc : ℕ} {es : List (LogEntry Cmd)}
    (hlead : (rsh.state.servers p).role = .leader)
    (hlen : pi + es.length ≤ (rsh.state.servers p).log.length)
    (hent : es = ((rsh.state.servers p).log.drop pi).take es.length)
    (hlc : lc ≤ (rsh.state.servers p).commitIndex) :
    let m := RaftMsg.appendEntries (rsh.state.servers p).currentTerm p dst pi
      (logTerm (rsh.state.servers p).log pi) es lc
    RaftInvariant (raftInsertMsg rsh m) := by
  intro m
  have hsub : rsh.state.msgs ⊆ insert m rsh.state.msgs := Finset.subset_insert _ _
  have hne : ∀ {x}, x ∈ insert m rsh.state.msgs → x ≠ m → x ∈ rsh.state.msgs := fun hx h =>
    (Finset.mem_insert.mp hx).resolve_left h
  have htc_ins : ∀ t k, TermCommitted rsh t k → TermCommitted (raftInsertMsg rsh m) t k := by
    rintro t k ⟨q, L, hel, hL, hk1, hkL, hkt, Q, hQ, hrep⟩
    exact ⟨q, L, hel, hL, hk1, hkL, hkt, Q, hQ, fun v hv =>
      (hrep v hv).imp id fun ⟨k', hk', hm⟩ => ⟨k', hk', hsub hm⟩⟩
  refine ⟨⟨hinv.term.votedIn_bound, hinv.term.votedFor_eq, hinv.term.candLog_inv,
      fun t c i lt hm => hinv.term.rv_msg_inv t c i lt (hne hm (by simp [m])),
      hinv.term.voterLog_inv, fun t v c hm => hinv.term.rv_reply_inv t v c (hne hm (by simp [m])),
      hinv.term.cand_inv, hinv.term.leader_inv, hinv.term.elected_inv,
      hinv.term.leaderLog_elected⟩,
    ⟨hinv.log.server_goodLog, hinv.log.leader_goodLog, hinv.log.cand_goodLog,
      hinv.log.voter_goodLog, fun t l d pi' pt' es' lc' hm => ?_,
      fun t f l k hm => hinv.log.ae_reply_inv t f l k (hne hm (by simp [m]))⟩,
    ⟨fun t q L k v hel hL hk1 hkL hkt hrep => hinv.repl.replicated_current t q L k v hel hL hk1
        hkL hkt (hrep.imp id fun ⟨k', hk', hm⟩ => ⟨k', hk', hne hm (by simp [m])⟩),
      fun t' v c Lv hv hLv t q L k hlt hel hL hk1 hkL hkt hrep =>
        hinv.repl.replicated_at_vote t' v c Lv hv hLv t q L k hlt hel hL hk1 hkL hkt
          (hrep.imp id fun ⟨k', hk', hm⟩ => ⟨k', hk', hne hm (by simp [m])⟩)⟩,
    ⟨fun q r hr hm => (hinv.commit.matchIndex_inv q r hr hm).imp id fun ⟨k', hk', hmem⟩ =>
        ⟨k', hk', hsub hmem⟩,
      hinv.commit.commit_le_len,
      fun q i hi1 hici =>
        let ⟨tc, k, Lc, h1, h2, h3, h4, h5⟩ := hinv.commit.commit_source q i hi1 hici
        ⟨tc, k, Lc, h1, htc_ins tc k h2, h3, h4, h5⟩,
      fun t l d pi' pt' es' lc' L hm hL i hi1 hilc => ?_⟩⟩
  · rcases Finset.mem_insert.mp hm with h_eq | hold
    · simp only [m, RaftMsg.appendEntries.injEq] at h_eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h_eq
      exact ⟨hinv.term.leader_elected hlead, _, hinv.term.leader_log hlead, hlen, rfl, hent⟩
    · exact hinv.log.ae_msg_inv t l d pi' pt' es' lc' hold
  · rcases Finset.mem_insert.mp hm with h_eq | hold
    · simp only [m, RaftMsg.appendEntries.injEq] at h_eq
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h_eq
      obtain rfl := Option.some.inj (hL.symm.trans (hinv.term.leader_log hlead))
      obtain ⟨tc, k, Lc, h1, h2, h3, h4, h5⟩ :=
        hinv.commit.commit_source l i hi1 (le_trans hilc hlc)
      exact ⟨tc, k, Lc, h1, htc_ins tc k h2, h3, h4, h5⟩
    · obtain ⟨tc, k, Lc, h1, h2, h3, h4, h5⟩ :=
        hinv.commit.ae_commit_source t l d pi' pt' es' lc' L hold hL i hi1 hilc
      exact ⟨tc, k, Lc, h1, htc_ins tc k h2, h3, h4, h5⟩

/-- Restarting server `p` in M1's shadow while retaining `commitIndex := snapIdx` preserves
`RaftInvariant` whenever `snapIdx ≤ (rsh.state.servers p).commitIndex`. -/
private theorem raftInvariant_restart_snap {rsh : RaftShadow P Cmd} (hinv : RaftInvariant rsh)
    (p : P) {snapIdx : ℕ} (hle : snapIdx ≤ (rsh.state.servers p).commitIndex) :
    RaftInvariant (raftRestartSnap rsh p snapIdx) := by
  have hinv₁ : RaftInvariant (shadowStep rsh (.restart p)) :=
    raftInvariant_of_mTr (LTS.MTr.stepL (show shadowLts.Tr rsh (.restart p) _ from ⟨trivial, rfl⟩)
      LTS.MTr.refl) hinv
  refine ⟨⟨hinv₁.term.votedIn_bound, hinv₁.term.votedFor_eq, hinv₁.term.candLog_inv,
      hinv₁.term.rv_msg_inv, hinv₁.term.voterLog_inv, hinv₁.term.rv_reply_inv,
      hinv₁.term.cand_inv, hinv₁.term.leader_inv, hinv₁.term.elected_inv,
      hinv₁.term.leaderLog_elected⟩,
    ⟨hinv₁.log.server_goodLog, hinv₁.log.leader_goodLog, hinv₁.log.cand_goodLog,
      hinv₁.log.voter_goodLog, hinv₁.log.ae_msg_inv, hinv₁.log.ae_reply_inv⟩,
    ⟨hinv₁.repl.replicated_current, hinv₁.repl.replicated_at_vote⟩,
    ⟨hinv₁.commit.matchIndex_inv, fun q => ?_, fun q i hi1 hici => ?_,
      hinv₁.commit.ae_commit_source⟩⟩
  · by_cases hqp : q = p
    · subst hqp
      simpa [raftRestartSnap, shadowStep_state, raftStepCore] using
        le_trans hle (hinv.commit.commit_le_len q)
    · simpa [raftRestartSnap, hqp] using hinv₁.commit.commit_le_len q
  · by_cases hqp : q = p
    · subst hqp
      obtain ⟨tc, k, Lc, h1, h2, h3, h4, h5⟩ := hinv.commit.commit_source q i hi1
        (le_trans (by simpa [raftRestartSnap] using hici) hle)
      exact ⟨tc, k, Lc, by simpa [raftRestartSnap, shadowStep_state, raftStepCore] using h1,
        termCommitted_mono hinv.term (act := .restart q) trivial h2, h3, h4,
        by simpa [raftRestartSnap, shadowStep_state, raftStepCore] using h5⟩
    · obtain ⟨tc, k, Lc, h1, h2, h3, h4, h5⟩ := hinv₁.commit.commit_source q i hi1
        (by simpa [raftRestartSnap, hqp] using hici)
      exact ⟨tc, k, Lc, by simpa [raftRestartSnap, hqp] using h1, h2, h3, h4,
        by simpa [raftRestartSnap, hqp] using h5⟩

omit [DecidableEq P] [DecidableEq Cmd] in
private lemma committed_prefix_eq_leaderLog {rsh : RaftShadow P Cmd} (hinv : RaftInvariant rsh)
    {p : P} {idx term : ℕ} {L : List (LogEntry Cmd)}
    (hle_ci : idx ≤ (rsh.state.servers p).commitIndex)
    (hle_t : (rsh.state.servers p).currentTerm ≤ term) (hL : rsh.leaderLog term = some L) :
    idx ≤ L.length ∧ (rsh.state.servers p).log.take idx = L.take idx := by
  rcases Nat.eq_zero_or_pos idx with rfl | hpos
  · exact ⟨Nat.zero_le _, rfl⟩
  · obtain ⟨tc, k, Lc, htc_le, htc, hik, hLc, htk⟩ := hinv.commit.commit_source p idx hpos hle_ci
    have ⟨_, L₁, hel_c, hL₁, hk1, hkL, hkt, Q, hQ, hrep⟩ := htc
    obtain rfl := Option.some.inj (hLc.symm.trans hL₁)
    rcases eq_or_lt_of_le (le_trans htc_le hle_t) with rfl | hlt
    · obtain rfl := Option.some.inj (hL.symm.trans hLc)
      exact ⟨le_trans hik hkL, htk⟩
    · have hp := hasPrefix_mono hik
        (leaderCompleteness_of_inv hinv.term hinv.log hinv.repl hel_c hLc hk1 hkL hkt hQ hrep
          term L hlt hL)
      exact ⟨hp.1, htk.trans hp.2.symm⟩

end RaftHelpers

/-! ### Projection and message-validity helpers -/

section ProjHelpers

variable {P State Cmd Output : Type*} {spec : Consensus.SMRSpec State Cmd Output}

private lemma serverProj_same_log {st st' : SnapServerState P State Cmd}
    {rs rs' : ServerState P Cmd} (hp : SnapServerProj spec st rs)
    (hct : st'.currentTerm = rs'.currentTerm) (hvf : st'.votedFor = rs'.votedFor)
    (hrole : st'.role = rs'.role) (hvg : st'.votesGranted = rs'.votesGranted)
    (hci : st'.commitIndex = rs'.commitIndex) (hmi : st'.matchIndex = rs'.matchIndex)
    (hsnap : st'.snapshotIndex = st.snapshotIndex := by rfl)
    (hsnapT : st'.snapshotTerm = st.snapshotTerm := by rfl)
    (hsnapS : st'.snapshotState = st.snapshotState := by rfl)
    (hlog : st'.log = st.log := by rfl) (happ : st'.lastApplied = st.lastApplied := by rfl)
    (hsm : st'.smState = st.smState := by rfl) (hrlog : rs'.log = rs.log := by rfl)
    (hge_ci : st.commitIndex ≤ st'.commitIndex := by exact le_rfl) :
    SnapServerProj spec st' rs' :=
  ⟨hct, hvf, hrole, hvg, hci, hmi, hsnap ▸ happ ▸ hp.snap_le_applied,
    happ ▸ le_trans hp.applied_le_commit hge_ci, hrlog ▸ hsnap ▸ hlog ▸ hp.log_eq_drop,
    hrlog ▸ hsnap ▸ hsnapT ▸ hp.snapTerm_eq, hrlog ▸ hsnap ▸ hsnapS ▸ hp.snapState_eq,
    hrlog ▸ happ ▸ hsm ▸ hp.smState_eq⟩

private lemma stepTermDown_proj {st : SnapServerState P State Cmd} {rs : ServerState P Cmd}
    (hp : SnapServerProj spec st rs) (term : ℕ) :
    SnapServerProj spec (snapStepTermDown st term) (stepTermDown rs term) := by
  by_cases h : st.currentTerm < term
  · have hr : rs.currentTerm < term := hp.currentTerm_eq ▸ h
    simp only [snapStepTermDown, stepTermDown, h, hr, ↓reduceIte]
    exact serverProj_same_log hp rfl rfl rfl rfl hp.commitIndex_eq hp.matchIndex_eq
  · have hr : ¬ rs.currentTerm < term := hp.currentTerm_eq ▸ h
    simpa [snapStepTermDown, stepTermDown, h, hr] using hp

private lemma msgValid_mono {rsh rsh' : RaftShadow P Cmd} {m : SnapMsg P State Cmd}
    (hm : SnapMsgValid spec rsh m) (hsub : rsh.state.msgs ⊆ rsh'.state.msgs)
    (hL_mono : ∀ t L, rsh.leaderLog t = some L → ∃ L', rsh'.leaderLog t = some L' ∧ L <+: L') :
    SnapMsgValid spec rsh' m := by
  cases m with
  | requestVote | requestVoteReply | appendEntries | appendEntriesReply | installSnapshotReply =>
    exact hsub hm
  | installSnapshot t l d li lt ss =>
    obtain ⟨h1, L, hL, hlen, hlt, hss, hAE1, hAE2⟩ := hm
    obtain ⟨_, hL', ⟨r, rfl⟩⟩ := hL_mono t L hL
    exact ⟨h1, L ++ r, hL', le_trans hlen (by simp),
      by rw [hlt, logTerm_append_left hlen],
      by rw [hss, List.take_append_of_le_length hlen],
      (List.take_append_of_le_length hlen).symm ▸ hsub hAE1, hsub hAE2⟩

private lemma msgValid_insert [DecidableEq P] [DecidableEq State] [DecidableEq Cmd]
    {msgs : Finset (SnapMsg P State Cmd)} {rsh rsh' : RaftShadow P Cmd}
    {mNew : SnapMsg P State Cmd}
    (hold : ∀ m ∈ msgs, SnapMsgValid spec rsh m) (hsub : rsh.state.msgs ⊆ rsh'.state.msgs)
    (hL_mono : ∀ t L, rsh.leaderLog t = some L → ∃ L', rsh'.leaderLog t = some L' ∧ L <+: L')
    (hnew : SnapMsgValid spec rsh' mNew) :
    ∀ m ∈ insert mNew msgs, SnapMsgValid spec rsh' m := fun m hm =>
  (Finset.mem_insert.mp hm).elim (fun h => h ▸ hnew) fun h =>
    msgValid_mono (hold m h) hsub hL_mono

end ProjHelpers

section ProjectionLemmas

variable {P State Cmd Output : Type*} [Fintype P] {spec : Consensus.SMRSpec State Cmd Output}

private lemma snapProj_bounds {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh) (p : P) :
    (sh.state.servers p).snapshotIndex ≤ (sh.raft.state.servers p).log.length ∧
      compactedLastIndex (sh.state.servers p).snapshotIndex (sh.state.servers p).log =
        (sh.raft.state.servers p).log.length ∧
      compactedLastTerm (sh.state.servers p).snapshotIndex (sh.state.servers p).snapshotTerm
        (sh.state.servers p).log = lastLogTerm (sh.raft.state.servers p).log := by
  have hp := hinv.server_proj p
  have hlen : (sh.state.servers p).snapshotIndex ≤ (sh.raft.state.servers p).log.length :=
    le_trans hp.snap_le_applied (le_trans hp.applied_le_commit
      (hp.commitIndex_eq ▸ hinv.raft_inv.commit.commit_le_len p))
  exact ⟨hlen, by rw [← hp.log_eq_drop, compactedLastIndex_drop hlen],
    by rw [← hp.log_eq_drop, ← hp.snapTerm_eq, compactedLastTerm_drop hlen]⟩

private lemma recvRequestVote_grant_iff {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p cand : P) (term idx lt : ℕ) :
    let st₁ := snapStepTermDown (sh.state.servers p) term
    (term = st₁.currentTerm ∧ (st₁.votedFor = none ∨ st₁.votedFor = some cand) ∧
        LogUpToDate lt idx (compactedLastTerm st₁.snapshotIndex st₁.snapshotTerm st₁.log)
          (compactedLastIndex st₁.snapshotIndex st₁.log)) ↔
      rvGrantPred (sh.raft.state.servers p) term cand idx lt := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  have ⟨_, hli, hlt⟩ := snapProj_bounds hinv p
  simp only [rvGrantPred, hp₁.currentTerm_eq, hp₁.votedFor_eq, snapStepTermDown_snapshotIndex,
    snapStepTermDown_snapshotTerm, snapStepTermDown_log, stepTermDown_log, hli, hlt, lastLogIndex]

private lemma recvAppendEntries_match_iff {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term pi pt lc : ℕ} {es : List (LogEntry Cmd)}
    (hen : snapEnabled sh.state (.recvAppendEntries p term leader pi pt es lc))
    (hle : (sh.state.servers p).currentTerm ≤ term) :
    compactedLogMatchAt (sh.state.servers p).snapshotIndex (sh.state.servers p).snapshotTerm
        (sh.state.servers p).log pi pt ↔
      LogMatchAt (sh.raft.state.servers p).log pi pt := by
  have hp := hinv.server_proj p
  have ⟨hsnap_len, _, _⟩ := snapProj_bounds hinv p
  by_cases hge : (sh.state.servers p).snapshotIndex ≤ pi
  · rw [← hp.log_eq_drop, ← hp.snapTerm_eq]
    exact compactedLogMatchAt_drop_iff hsnap_len hge
  · have hlt : pi < (sh.state.servers p).snapshotIndex := Nat.lt_of_not_le hge
    obtain ⟨_, L_ae, hL_ae, _, hpt_ae, _⟩ :=
      hinv.raft_inv.log.ae_msg_inv _ _ _ _ _ _ _ (hinv.msg_proj _ hen.2)
    have ⟨_, htk⟩ := committed_prefix_eq_leaderLog hinv.raft_inv
      (hp.commitIndex_eq ▸ le_trans hp.snap_le_applied hp.applied_le_commit)
      (hp.currentTerm_eq ▸ hle) hL_ae
    have hlogt : logTerm (sh.raft.state.servers p).log pi = pt := by
      rw [hpt_ae, ← logTerm_take_of_le (le_of_lt hlt), htk, logTerm_take_of_le (le_of_lt hlt)]
    exact ⟨fun _ => ⟨le_trans (le_of_lt hlt) hsnap_len, hlogt⟩, fun _ => Or.inl hlt⟩

private lemma recvAppendEntries_drop_merge {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p : P} {pi : ℕ} {es L_ae : List (LogEntry Cmd)}
    (hent_ae : es = (L_ae.drop pi).take es.length)
    (htk_ci : (sh.raft.state.servers p).log.take (sh.raft.state.servers p).commitIndex =
      L_ae.take (sh.raft.state.servers p).commitIndex) :
    (mergeLog (sh.raft.state.servers p).log pi es).drop (sh.state.servers p).snapshotIndex =
      compactedMergeLog (sh.state.servers p).snapshotIndex (sh.state.servers p).log pi es := by
  have hp := hinv.server_proj p
  have hsnap_ci := hp.commitIndex_eq ▸ le_trans hp.snap_le_applied hp.applied_le_commit
  rw [← hp.log_eq_drop]
  refine compactedMergeLog_drop (le_trans hsnap_ci (hinv.raft_inv.commit.commit_le_len p))
    fun _ => List.ext_getElem? fun r => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with hr
  · have hlt_ci : pi + r < (sh.raft.state.servers p).commitIndex := by omega
    have hpr := congrArg (fun l => l[pi + r]?) htk_ci
    simp only [List.getElem?_take, hlt_ci, ↓reduceIte] at hpr
    conv_rhs => rw [hent_ae]
    simpa only [List.getElem?_take, List.getElem?_drop, (lt_min_iff.mp hr).2, ↓reduceIte] using hpr
  · rfl

private lemma installSnap_stale_match {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p : P} {term lastIdx lastTerm : ℕ} {L_is : List (LogEntry Cmd)}
    (hle : (sh.state.servers p).currentTerm ≤ term) (hL_is : sh.raft.leaderLog term = some L_is)
    (hlt_eq : lastTerm = logTerm L_is lastIdx)
    (hstale : lastIdx ≤ (sh.state.servers p).snapshotIndex) :
    lastIdx ≤ (sh.raft.state.servers p).commitIndex ∧
      LogMatchAt (sh.raft.state.servers p).log lastIdx lastTerm := by
  have hp := hinv.server_proj p
  have ⟨hsnap_len, _, _⟩ := snapProj_bounds hinv p
  have hci_ge : lastIdx ≤ (sh.raft.state.servers p).commitIndex :=
    hp.commitIndex_eq ▸ le_trans hstale (le_trans hp.snap_le_applied hp.applied_le_commit)
  have ⟨_, htk⟩ := committed_prefix_eq_leaderLog hinv.raft_inv hci_ge
    (hp.currentTerm_eq ▸ hle) hL_is
  exact ⟨hci_ge, le_trans hstale hsnap_len, by
    rw [hlt_eq, ← logTerm_take_of_le (le_rfl : lastIdx ≤ lastIdx), htk, logTerm_take_of_le le_rfl]⟩

private lemma installSnap_step6_match {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p : P} {lastIdx lastTerm : ℕ}
    (hgt_snap : (sh.state.servers p).snapshotIndex < lastIdx)
    (hstep6 : SnapInstallMatch (sh.state.servers p) lastIdx lastTerm) :
    LogMatchAt (sh.raft.state.servers p).log lastIdx lastTerm := by
  have hp := hinv.server_proj p
  have ⟨_, hli, _⟩ := snapProj_bounds hinv p
  exact ⟨hli ▸ hstep6.1, by
    simpa [← hp.log_eq_drop, ← hp.snapTerm_eq,
      compactedLogTerm_drop (le_of_lt hgt_snap)] using hstep6.2⟩

private lemma installSnap_step7_commit_lt {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p : P} {term lastIdx lastTerm : ℕ} {L_is : List (LogEntry Cmd)}
    (hle : (sh.state.servers p).currentTerm ≤ term) (hL_is : sh.raft.leaderLog term = some L_is)
    (hlt_eq : lastTerm = logTerm L_is lastIdx)
    (hgt_snap : (sh.state.servers p).snapshotIndex < lastIdx)
    (hno6 : ¬ SnapInstallMatch (sh.state.servers p) lastIdx lastTerm) :
    (sh.raft.state.servers p).commitIndex < lastIdx := by
  have hp := hinv.server_proj p
  have ⟨_, hli, _⟩ := snapProj_bounds hinv p
  by_contra hge_ci
  have hle_ci := Nat.le_of_not_lt hge_ci
  have ⟨_, htk⟩ := committed_prefix_eq_leaderLog hinv.raft_inv hle_ci
    (hp.currentTerm_eq ▸ hle) hL_is
  have hterm_eq : logTerm (sh.raft.state.servers p).log lastIdx = lastTerm := by
    rw [hlt_eq, ← logTerm_take_of_le (le_rfl : lastIdx ≤ lastIdx), htk, logTerm_take_of_le le_rfl]
  exact hno6 ⟨hli.symm ▸ le_trans hle_ci (hinv.raft_inv.commit.commit_le_len p), by
    simpa [← hp.log_eq_drop, ← hp.snapTerm_eq, compactedLogTerm_drop (le_of_lt hgt_snap)]
      using hterm_eq⟩

private lemma installSnap_step7_merge_eq {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p : P} {term lastIdx lastTerm : ℕ} {L_is : List (LogEntry Cmd)}
    (hL_is : sh.raft.leaderLog term = some L_is) (hli_len : lastIdx ≤ L_is.length)
    (hlt_eq : lastTerm = logTerm L_is lastIdx)
    (hgt_snap : (sh.state.servers p).snapshotIndex < lastIdx)
    (hno6 : ¬ SnapInstallMatch (sh.state.servers p) lastIdx lastTerm) :
    mergeLog (sh.raft.state.servers p).log 0 (L_is.take lastIdx) = L_is.take lastIdx := by
  have hp := hinv.server_proj p
  have ⟨_, hli, _⟩ := snapProj_bounds hinv p
  obtain ⟨hdisj, htk_m, _⟩ := (hinv.raft_inv.log.server_goodLog p).1.mergeLog_dichotomy
    (entries := L_is.take lastIdx) (hinv.raft_inv.log.leader_goodLog term L_is hL_is).1
    ⟨Nat.zero_le _, rfl⟩ (by simp [hli_len]) (by simp [Nat.min_eq_left hli_len])
  rw [Nat.zero_add, List.length_take, Nat.min_eq_left hli_len] at hdisj htk_m
  refine hdisj.resolve_left fun hsame => hno6 ⟨?_, ?_⟩
  · have hle_l := le_length_mergeLog (entries := L_is.take lastIdx)
      (Nat.zero_le (sh.raft.state.servers p).log.length)
    simpa [hsame, hli, Nat.min_eq_left hli_len] using hle_l
  · have ht_eq : logTerm (sh.raft.state.servers p).log lastIdx = lastTerm := by
      rw [hlt_eq, ← logTerm_take_of_le (le_rfl : lastIdx ≤ lastIdx), ← hsame, htk_m,
        logTerm_take_of_le le_rfl]
    simpa [← hp.log_eq_drop, ← hp.snapTerm_eq, compactedLogTerm_drop (le_of_lt hgt_snap)]
      using ht_eq

private lemma serverProj_recvRequestVote [DecidableEq P] {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p cand : P) (term idx lt : ℕ) :
    SnapServerProj spec ((sh.state.servers p).recvRequestVoteStep p term cand idx lt).1
      ((sh.raft.state.servers p).recvRequestVoteStep p term cand idx lt).1 := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  simp only [SnapServerState.recvRequestVoteStep, recvRequestVoteStep_def,
    recvRequestVote_grant_iff hinv p cand term idx lt]
  split_ifs
  · exact serverProj_same_log hp₁ hp₁.currentTerm_eq rfl hp₁.role_eq hp₁.votesGranted_eq
      hp₁.commitIndex_eq hp₁.matchIndex_eq
  · exact hp₁

private lemma serverProj_recvRequestVoteReply [DecidableEq P] {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p voter : P) (term : ℕ) (granted : Bool) :
    SnapServerProj spec ((sh.state.servers p).recvRequestVoteReplyStep term voter granted)
      ((sh.raft.state.servers p).recvRequestVoteReplyStep term voter granted) := by
  have hp := hinv.server_proj p
  simp only [SnapServerState.recvRequestVoteReplyStep, ServerState.recvRequestVoteReplyStep,
    hp.currentTerm_eq, hp.role_eq]
  split_ifs
  · exact serverProj_same_log hp rfl rfl rfl rfl hp.commitIndex_eq hp.matchIndex_eq
  · exact serverProj_same_log hp rfl hp.votedFor_eq rfl (by rw [hp.votesGranted_eq])
      hp.commitIndex_eq hp.matchIndex_eq
  · exact hp

private lemma serverProj_clientRequest [DecidableEq P] {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p : P) (cmd : Cmd) :
    SnapServerProj spec ((sh.state.servers p).clientRequestStep p cmd)
      ((sh.raft.state.servers p).clientRequestStep p cmd) := by
  have hp := hinv.server_proj p
  have ⟨hsnap_len, hli, _⟩ := snapProj_bounds hinv p
  have happ_len := le_trans hp.applied_le_commit
    (hp.commitIndex_eq ▸ hinv.raft_inv.commit.commit_le_len p)
  simp only [SnapServerState.clientRequestStep, ServerState.clientRequestStep]
  exact ⟨hp.currentTerm_eq, hp.votedFor_eq, hp.role_eq, hp.votesGranted_eq, hp.commitIndex_eq,
    by simp [hli, hp.matchIndex_eq], hp.snap_le_applied, hp.applied_le_commit,
    by rw [List.drop_append_of_le_length hsnap_len, hp.log_eq_drop, hp.currentTerm_eq],
    by rw [logTerm_append_left hsnap_len, hp.snapTerm_eq],
    by rw [List.take_append_of_le_length hsnap_len, hp.snapState_eq],
    by rw [List.take_append_of_le_length happ_len, hp.smState_eq]⟩

private lemma serverProj_recvAppendEntriesReply [DecidableEq P] {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p follower : P) (term m : ℕ) (succ : Bool) :
    SnapServerProj spec ((sh.state.servers p).recvAppendEntriesReplyStep term follower succ m)
      ((sh.raft.state.servers p).recvAppendEntriesReplyStep term follower succ m) := by
  have hp := hinv.server_proj p
  simp only [SnapServerState.recvAppendEntriesReplyStep, ServerState.recvAppendEntriesReplyStep,
    hp.currentTerm_eq, hp.role_eq]
  split_ifs
  · exact serverProj_same_log hp rfl rfl rfl rfl hp.commitIndex_eq hp.matchIndex_eq
  · exact serverProj_same_log hp rfl hp.votedFor_eq rfl hp.votesGranted_eq hp.commitIndex_eq
      (by rw [hp.matchIndex_eq])
  · exact serverProj_same_log hp rfl hp.votedFor_eq rfl hp.votesGranted_eq hp.commitIndex_eq
      hp.matchIndex_eq
  · exact hp

private lemma serverProj_applyNext {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {p : P} (hen : snapEnabled sh.state (.applyNext p)) :
    SnapServerProj spec ((sh.state.servers p).applyNextStep spec) (sh.raft.state.servers p) := by
  have hp := hinv.server_proj p
  have hgt : (sh.state.servers p).snapshotIndex < (sh.state.servers p).lastApplied + 1 :=
    Nat.lt_succ_of_le hp.snap_le_applied
  have hle_len : (sh.state.servers p).lastApplied + 1 ≤ (sh.raft.state.servers p).log.length :=
    le_trans hen (hp.commitIndex_eq ▸ hinv.raft_inv.commit.commit_le_len p)
  obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds (Nat.succ_pos _) hle_len
  have hce : compactedLogEntry? (sh.state.servers p).snapshotIndex (sh.state.servers p).log
      ((sh.state.servers p).lastApplied + 1) = some e := by
    rw [← hp.log_eq_drop, compactedLogEntry?_drop hgt, he]
  simp only [SnapServerState.applyNextStep, hce]
  exact ⟨hp.currentTerm_eq, hp.votedFor_eq, hp.role_eq, hp.votesGranted_eq, hp.commitIndex_eq,
    hp.matchIndex_eq, le_of_lt hgt, hen, hp.log_eq_drop, hp.snapTerm_eq, hp.snapState_eq,
    by rw [hp.smState_eq, execLog_take_succ spec he]⟩

private lemma serverProj_takeSnapshot {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {p : P} {k : ℕ} (hen : snapEnabled sh.state (.takeSnapshot p k)) :
    SnapServerProj spec ((sh.state.servers p).takeSnapshotStep spec k)
      (sh.raft.state.servers p) := by
  have hp := hinv.server_proj p
  simp only [SnapServerState.takeSnapshotStep]
  exact ⟨hp.currentTerm_eq, hp.votedFor_eq, hp.role_eq, hp.votesGranted_eq, hp.commitIndex_eq,
    hp.matchIndex_eq, hen.2, hp.applied_le_commit,
    by rw [← hp.log_eq_drop, List.drop_drop, Nat.add_sub_of_le (le_of_lt hen.1)],
    by rw [← hp.log_eq_drop, ← hp.snapTerm_eq, compactedLogTerm_drop (le_of_lt hen.1)],
    by rw [hp.snapState_eq, ← hp.log_eq_drop,
      ← execLog_take_add spec (sh.raft.state.servers p).log (le_of_lt hen.1)],
    hp.smState_eq⟩

/-- Accepting an `AppendEntries` RPC with matching `(pi, pt)` preserves `SnapServerProj`. -/
private theorem snapServerProj_recvAppendEntries_accept {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term pi pt lc : ℕ} {es : List (LogEntry Cmd)}
    (hen : snapEnabled sh.state (.recvAppendEntries p term leader pi pt es lc))
    (hle : (sh.state.servers p).currentTerm ≤ term)
    (hmat : LogMatchAt (sh.raft.state.servers p).log pi pt) :
    let st₁ := snapStepTermDown (sh.state.servers p) term
    let rs₁ := stepTermDown (sh.raft.state.servers p) term
    SnapServerProj spec
      { st₁ with
        role := .follower, log := compactedMergeLog st₁.snapshotIndex st₁.log pi es,
        commitIndex := max st₁.commitIndex (min lc (pi + es.length)) }
      { rs₁ with
        role := .follower, log := mergeLog rs₁.log pi es,
        commitIndex := max rs₁.commitIndex (min lc (pi + es.length)) } := by
  have hp := hinv.server_proj p
  have hp₁ := stepTermDown_proj hp term
  obtain ⟨_, L_ae, hL_ae, _, _, hent_ae⟩ :=
    hinv.raft_inv.log.ae_msg_inv _ _ _ _ _ _ _ (hinv.msg_proj _ hen.2)
  have ⟨_, htk_ci⟩ := committed_prefix_eq_leaderLog hinv.raft_inv le_rfl
    (hp.currentTerm_eq ▸ hle) hL_ae
  have hmp := mergeLog_preserves_common_prefix hmat.1 hent_ae
    (hinv.raft_inv.commit.commit_le_len p) htk_ci
  have htk_le : ∀ {k}, k ≤ (sh.raft.state.servers p).commitIndex →
      (mergeLog (sh.raft.state.servers p).log pi es).take k =
        (sh.raft.state.servers p).log.take k := fun {k} hk => by
    simpa [List.take_take, Nat.min_eq_left hk] using congrArg (List.take k) hmp.2
  have htk_snap := htk_le (hp.commitIndex_eq ▸ le_trans hp.snap_le_applied hp.applied_le_commit)
  have htk_app := htk_le (hp.commitIndex_eq ▸ hp.applied_le_commit)
  refine ⟨hp₁.currentTerm_eq, hp₁.votedFor_eq, rfl, hp₁.votesGranted_eq,
    congrArg (fun c => max c (min lc (pi + es.length))) hp₁.commitIndex_eq, hp₁.matchIndex_eq,
    hp₁.snap_le_applied, le_trans hp₁.applied_le_commit (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · simpa only [stepTermDown_log, snapStepTermDown_snapshotIndex, snapStepTermDown_log] using
      recvAppendEntries_drop_merge hinv hent_ae htk_ci
  · simp only [stepTermDown_log, snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm]
    rw [← logTerm_take_of_le le_rfl, htk_snap, logTerm_take_of_le le_rfl, hp.snapTerm_eq]
  · simp only [stepTermDown_log, snapStepTermDown_snapshotIndex,
      snapStepTermDown_field SnapServerState.snapshotState (fun _ _ => rfl)]
    rw [htk_snap, hp.snapState_eq]
  · simp only [stepTermDown_log,
      snapStepTermDown_field SnapServerState.lastApplied (fun _ _ => rfl),
      snapStepTermDown_field SnapServerState.smState (fun _ _ => rfl)]
    rw [htk_app, hp.smState_eq]

end ProjectionLemmas

/-! ### Unified M1 simulation step classification `RaftSimStep` -/

section RaftSim

variable {P State Cmd Output : Type*} [Fintype P] [DecidableEq P] [DecidableEq Cmd]
  {spec : Consensus.SMRSpec State Cmd Output}

private inductive RaftSimStep (sh : SnapShadow P State Cmd) (rsh' : RaftShadow P Cmd) : Prop
  | single (ract : RaftAction P Cmd) :
      raftEnabled sh.raft.state ract → rsh' = shadowStep sh.raft ract → RaftSimStep sh rsh'
  | preserve :
      RaftInvariant rsh' → sh.raft.state.msgs ⊆ rsh'.state.msgs →
      rsh'.elected = sh.raft.elected → rsh'.leaderLog = sh.raft.leaderLog →
      RaftSimStep sh rsh'

private lemma RaftSimStep.raft_inv {sh : SnapShadow P State Cmd} {rsh' : RaftShadow P Cmd}
    (hinv : RaftInvariant sh.raft) (hs : RaftSimStep sh rsh') : RaftInvariant rsh' :=
  match hs with
  | .single _ hen_r heq =>
    heq ▸ raftInvariant_of_mTr (LTS.MTr.stepL ⟨hen_r, rfl⟩ LTS.MTr.refl) hinv
  | .preserve hi _ _ _ => hi

private lemma RaftSimStep.mono {sh : SnapShadow P State Cmd} {rsh' : RaftShadow P Cmd}
    (hinv : RaftInvariant sh.raft) (hs : RaftSimStep sh rsh') :
    sh.raft.state.msgs ⊆ rsh'.state.msgs ∧
      (∀ t p, sh.raft.elected t = some p → rsh'.elected t = some p) ∧
      (∀ t L, sh.raft.leaderLog t = some L → ∃ L', rsh'.leaderLog t = some L' ∧ L <+: L') ∧
      (∀ t k, TermCommitted sh.raft t k → TermCommitted rsh' t k) := by
  rcases hs with ⟨ract, hen_r, rfl⟩ | ⟨_, hsub, hel, hll⟩
  · exact shadow_mTr_mono (LTS.MTr.stepL ⟨hen_r, rfl⟩ LTS.MTr.refl) hinv
  · exact ⟨hsub, fun _ _ h => hel.symm ▸ h, fun _ L h => ⟨L, hll.symm ▸ h, List.prefix_refl _⟩,
      fun _ _ ⟨q, L, h1, h2, h3, h4, h5, Q, hQ, hr⟩ =>
        ⟨q, L, hel.symm ▸ h1, hll.symm ▸ h2, h3, h4, h5, Q, hQ, fun v hv =>
          (hr v hv).imp id fun ⟨m, hm, hmem⟩ => ⟨m, hm, hsub hmem⟩⟩⟩

private lemma RaftSimStep.leaderLog_suffix {sh : SnapShadow P State Cmd} {rsh' : RaftShadow P Cmd}
    (hinv : RaftInvariant sh.raft) (hs : RaftSimStep sh rsh') {t : ℕ} {L : List (LogEntry Cmd)}
    (hL : sh.raft.leaderLog t = some L) :
    ∃ r, rsh'.leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t := by
  rcases hs with ⟨ract, hen_r, rfl⟩ | ⟨_, _, _, hll⟩
  · exact shadow_mTr_leaderLog_suffix (LTS.MTr.stepL ⟨hen_r, rfl⟩ LTS.MTr.refl) hinv hL
  · exact ⟨[], by simp [hll, hL], by simp⟩

private lemma sendAppendEntries_sim {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {p dst : P} {count : ℕ} :
    snapEnabled sh.state (.sendAppendEntries p dst count) →
    RaftSimStep sh (snapToRaftStep sh (.sendAppendEntries p dst count))
  | ⟨hlead, _, hgt⟩ => by
    have hp := hinv.server_proj p
    have ⟨_, hli, _⟩ := snapProj_bounds hinv p
    set pi := min ((sh.state.servers p).nextIndex dst - 1)
      (compactedLastIndex (sh.state.servers p).snapshotIndex (sh.state.servers p).log)
    have hpi_ge : (sh.state.servers p).snapshotIndex ≤ pi :=
      le_min (Nat.le_sub_one_of_lt hgt) (le_compactedLastIndex _ _)
    have hdrop : (sh.state.servers p).log.drop (pi - (sh.state.servers p).snapshotIndex) =
        (sh.raft.state.servers p).log.drop pi := by
      rw [← hp.log_eq_drop, List.drop_drop, Nat.add_sub_of_le hpi_ge]
    refine .preserve ?_ (Finset.subset_insert _ _) rfl rfl
    simpa [snapToRaftStep, pi, hp.currentTerm_eq, hdrop, hp.commitIndex_eq,
        hp.log_eq_drop ▸ hp.snapTerm_eq ▸ compactedLogTerm_drop hpi_ge] using
      raftInvariant_insert_ae hinv.raft_inv (dst := dst) (hp.role_eq ▸ hlead)
        (Nat.add_le_of_le_sub' (hli ▸ (min_le_right _ _ : pi ≤ _))
          ((List.length_take_le' count _).trans_eq (List.length_drop ..)))
        (by rw [List.length_take, ← List.take_take, List.take_length]) le_rfl

private lemma sendInstallSnapshot_sim {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {p dst : P} (hen : snapEnabled sh.state (.sendInstallSnapshot p dst)) :
    RaftSimStep sh (snapToRaftStep sh (.sendInstallSnapshot p dst)) := by
  have hp := hinv.server_proj p
  have hsnap_ci : (sh.state.servers p).snapshotIndex ≤ (sh.raft.state.servers p).commitIndex :=
    hp.commitIndex_eq ▸ le_trans hp.snap_le_applied hp.applied_le_commit
  have hsnap_len : (sh.state.servers p).snapshotIndex ≤ (sh.raft.state.servers p).log.length :=
    le_trans hsnap_ci (hinv.raft_inv.commit.commit_le_len p)
  have hinv₁ := raftInvariant_insert_ae hinv.raft_inv (dst := dst) (hp.role_eq ▸ hen.1)
    (pi := 0) (es := (sh.raft.state.servers p).log.take (sh.state.servers p).snapshotIndex)
    (by simp [hsnap_len]) (by simp [Nat.min_eq_left hsnap_len]) hsnap_ci
  have hinv₂ := raftInvariant_insert_ae hinv₁ (dst := dst) (hp.role_eq ▸ hen.1)
    (pi := (sh.state.servers p).snapshotIndex) (es := []) hsnap_len rfl hsnap_ci
  refine .preserve ?_ ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) rfl rfl
  simpa [snapToRaftStep, SnapShadow.fullLog, raftInsertMsg, hp.currentTerm_eq, hp.snapTerm_eq]
    using hinv₂

private lemma snapToRaftStep_sim {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {act : SnapAction P State Cmd} (hen : snapEnabled sh.state act) :
    RaftSimStep sh (snapToRaftStep sh act) := by
  cases act with
  | startElection p =>
    exact .single (.startElection p) (by simpa [raftEnabled, raftEnabledCore, snapEnabled,
      (hinv.server_proj p).role_eq] using hen) rfl
  | recvRequestVote p t c i lt =>
    exact .single (.recvRequestVote p t c i lt) (hinv.msg_proj _ hen) rfl
  | recvRequestVoteReply p t v g =>
    exact .single (.recvRequestVoteReply p t v g) (hinv.msg_proj _ hen) rfl
  | becomeLeader p =>
    exact .single (.becomeLeader p) ⟨(hinv.server_proj p).role_eq ▸ hen.1,
      (hinv.server_proj p).votesGranted_eq ▸ hen.2⟩ rfl
  | clientRequest p cmd =>
    exact .single (.clientRequest p cmd) (by simpa [raftEnabled, raftEnabledCore, snapEnabled,
      (hinv.server_proj p).role_eq] using hen) rfl
  | sendAppendEntries p dst count => exact sendAppendEntries_sim hinv hen
  | recvAppendEntries p t l pi pt es lc =>
    exact .single (.recvAppendEntries p t l pi pt es lc) ⟨hen.1, hinv.msg_proj _ hen.2⟩ rfl
  | recvAppendEntriesReply p t f s m =>
    exact .single (.recvAppendEntriesReply p t f s m) (hinv.msg_proj _ hen) rfl
  | advanceCommitIndex p k =>
    obtain ⟨hlead, hgt, hle, hterm, hq⟩ := hen
    have hp := hinv.server_proj p
    have ⟨_, hli, _⟩ := snapProj_bounds hinv p
    have hk_gt := lt_of_le_of_lt (le_trans hp.snap_le_applied hp.applied_le_commit) hgt
    refine .single (.advanceCommitIndex p k) ⟨hp.role_eq ▸ hlead, hp.commitIndex_eq ▸ hgt,
      hli ▸ hle, fun _ => ?_, hp.matchIndex_eq ▸ hq⟩ rfl
    simpa [← hp.log_eq_drop, ← hp.snapTerm_eq, compactedLogTerm_drop (le_of_lt hk_gt),
      hp.currentTerm_eq] using hterm
  | sendInstallSnapshot p dst => exact sendInstallSnapshot_sim hinv hen
  | recvInstallSnapshot p t l li lt ss =>
    obtain ⟨_, L_is, hL_is, _, _, _, hAE_pre, hAE_emp⟩ := hinv.msg_proj _ hen.2
    dsimp only [snapToRaftStep]
    split_ifs
    · exact .single (.recvAppendEntries p t l li lt [] li) ⟨hen.1, hAE_emp⟩ rfl
    · exact .single (.recvAppendEntries p t l 0 0 (L_is.take li) li) ⟨hen.1, hAE_pre⟩
        (by simp [hL_is])
  | recvInstallSnapshotReply p t f s li =>
    dsimp only [snapToRaftStep]
    split_ifs
    · exact .single (.recvAppendEntriesReply p t f s li) (hinv.msg_proj _ hen) rfl
    · exact .preserve hinv.raft_inv Finset.Subset.rfl rfl rfl
  | restart p =>
    have hp := hinv.server_proj p
    have hci := hp.commitIndex_eq ▸ le_trans hp.snap_le_applied hp.applied_le_commit
    exact .preserve (raftInvariant_restart_snap hinv.raft_inv p hci)
      (by simp [snapToRaftStep, raftRestartSnap, shadowStep_state, raftStepCore])
      (by simp [snapToRaftStep, raftRestartSnap, shadowStep])
      (by simp [snapToRaftStep, raftRestartSnap, shadowStep])
  | applyNext _ | takeSnapshot _ _ | drop _ | stutter =>
    exact .preserve hinv.raft_inv Finset.Subset.rfl rfl rfl

end RaftSim

/-! ### Step-by-step preservation of `SnapInvariant` -/

section StepPreservation

variable {P State Cmd Output : Type*} [Fintype P] [DecidableEq P] [DecidableEq State]
  [DecidableEq Cmd] {spec : Consensus.SMRSpec State Cmd Output}

/-- Receiving an `AppendEntries` RPC preserves `SnapServerProj` on server `p`. -/
private theorem snapServerProj_recvAppendEntries {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term pi pt lc : ℕ} {es : List (LogEntry Cmd)}
    (hen : snapEnabled sh.state (.recvAppendEntries p term leader pi pt es lc)) :
    let a := SnapAction.recvAppendEntries p term leader pi pt es lc
    SnapServerProj spec ((snapShadowStep spec sh a).state.servers p)
      ((snapShadowStep spec sh a).raft.state.servers p) := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  simp only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
    ↓reduceIte, SnapServerState.recvAppendEntriesStep, recvAppendEntriesStep_def]
  by_cases hrej : term < (snapStepTermDown (sh.state.servers p) term).currentTerm
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    simpa only [hrej, hrej_r, ↓reduceIte] using hp₁
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    have hle := (snapStepTermDown_currentTerm_of_not_lt hrej).2
    have hm_iff : compactedLogMatchAt (snapStepTermDown (sh.state.servers p) term).snapshotIndex
        (snapStepTermDown (sh.state.servers p) term).snapshotTerm
        (snapStepTermDown (sh.state.servers p) term).log pi pt ↔
        LogMatchAt (stepTermDown (sh.raft.state.servers p) term).log pi pt := by
      simpa only [snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
        snapStepTermDown_log, stepTermDown_log] using recvAppendEntries_match_iff hinv hen hle
    simp only [hrej, hrej_r, ↓reduceIte, hm_iff]
    by_cases hmat : LogMatchAt (stepTermDown (sh.raft.state.servers p) term).log pi pt
    · simp only [hmat, ↓reduceIte]
      exact snapServerProj_recvAppendEntries_accept hinv hen hle
        (by simpa only [stepTermDown_log] using hmat)
    · simp only [hmat, ↓reduceIte]
      exact serverProj_same_log hp₁ hp₁.currentTerm_eq hp₁.votedFor_eq rfl hp₁.votesGranted_eq
        hp₁.commitIndex_eq hp₁.matchIndex_eq

/-- Step-6 suffix-retention branch of `recvInstallSnapshot` preserves `SnapServerProj`. -/
private theorem snapServerProj_recvInstallSnapshot_step6 {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term lastIdx lastTerm : ℕ} {snapState : State}
    (hen : snapEnabled sh.state (.recvInstallSnapshot p term leader lastIdx lastTerm snapState))
    (hrej : ¬ term < (snapStepTermDown (sh.state.servers p) term).currentTerm)
    (hstale : ¬ lastIdx ≤ (sh.state.servers p).snapshotIndex)
    (hstep6 : SnapInstallMatch (sh.state.servers p) lastIdx lastTerm) :
    let a := SnapAction.recvInstallSnapshot p term leader lastIdx lastTerm snapState
    SnapServerProj spec ((snapShadowStep spec sh a).state.servers p)
      ((snapShadowStep spec sh a).raft.state.servers p) := by
  have hp := hinv.server_proj p
  have hp₁ := stepTermDown_proj hp term
  obtain ⟨hli_pos, L_is, hL_is, hli_len, hlt_eq, hss_eq, _, _⟩ := hinv.msg_proj _ hen.2
  have hrej_r := hp₁.currentTerm_eq ▸ hrej
  have hgt_snap := Nat.lt_of_not_le hstale
  have hmat := installSnap_step6_match hinv hgt_snap hstep6
  have htk_eq : (sh.raft.state.servers p).log.take lastIdx = L_is.take lastIdx := by
    obtain ⟨e₁, he₁⟩ := logEntry?_isSome_of_bounds hli_pos hmat.1
    obtain ⟨e₂, he₂⟩ := logEntry?_isSome_of_bounds hli_pos hli_len
    exact (hinv.raft_inv.log.server_goodLog p).1.logMatching
      (hinv.raft_inv.log.leader_goodLog term L_is hL_is).1 he₁ he₂
      ((logTerm_eq_of_logEntry?_some he₁).symm.trans
        (hmat.2.trans (hlt_eq.trans (logTerm_eq_of_logEntry?_some he₂))))
  have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
    simp [installSnapKeepsLog, snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
      snapStepTermDown_log, hstep6]
  simp only [snapShadowStep, snapStepCore, snapToRaftStep, hk, shadowStep_state, raftStepCore,
    ↓reduceIte, SnapServerState.recvInstallSnapshotStep, recvAppendEntriesStep_def,
    snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm, snapStepTermDown_log,
    hrej, hrej_r, hstale, hstep6, and_self, stepTermDown_log, hmat, mergeLog_nil,
    List.length_nil, Nat.add_zero, min_self]
  refine ⟨hp₁.currentTerm_eq, hp₁.votedFor_eq, rfl, hp₁.votesGranted_eq,
    congrArg (fun c => max c lastIdx) hp₁.commitIndex_eq, hp₁.matchIndex_eq,
    le_max_right _ _, max_le_max hp₁.applied_le_commit le_rfl,
    by rw [← hp.log_eq_drop, List.drop_drop, Nat.add_sub_of_le (le_of_lt hgt_snap)],
    hmat.2, by rw [htk_eq, hss_eq], ?_⟩
  split_ifs with hlt_app
  · rw [Nat.max_eq_right (le_of_lt hlt_app), htk_eq, hss_eq]
  · rw [Nat.max_eq_left (Nat.le_of_not_lt hlt_app)]
    simpa [stepTermDown_log] using hp₁.smState_eq

/-- Step-7 full-log-discard branch of `recvInstallSnapshot` preserves `SnapServerProj`. -/
private theorem snapServerProj_recvInstallSnapshot_step7 {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term lastIdx lastTerm : ℕ} {snapState : State}
    (hen : snapEnabled sh.state (.recvInstallSnapshot p term leader lastIdx lastTerm snapState))
    (hrej : ¬ term < (snapStepTermDown (sh.state.servers p) term).currentTerm)
    (hstale : ¬ lastIdx ≤ (sh.state.servers p).snapshotIndex)
    (hno6 : ¬ SnapInstallMatch (sh.state.servers p) lastIdx lastTerm) :
    let a := SnapAction.recvInstallSnapshot p term leader lastIdx lastTerm snapState
    SnapServerProj spec ((snapShadowStep spec sh a).state.servers p)
      ((snapShadowStep spec sh a).raft.state.servers p) := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  obtain ⟨_, L_is, hL_is, hli_len, hlt_eq, hss_eq, _, _⟩ := hinv.msg_proj _ hen.2
  have hrej_r := hp₁.currentTerm_eq ▸ hrej
  have hle := (snapStepTermDown_currentTerm_of_not_lt hrej).2
  have hgt_snap := Nat.lt_of_not_le hstale
  have hci_lt := installSnap_step7_commit_lt hinv hle hL_is hlt_eq hgt_snap hno6
  have hmerge_eq := installSnap_step7_merge_eq hinv hL_is hli_len hlt_eq hgt_snap hno6
  have hk := installSnapKeepsLog_eq_false hrej hstale hno6
  simp only [snapShadowStep, snapStepCore, snapToRaftStep, hk, hL_is, Option.elim_some,
    shadowStep_state, raftStepCore, ↓reduceIte, Bool.false_eq_true,
    SnapServerState.recvInstallSnapshotStep, recvAppendEntriesStep_def,
    snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
    snapStepTermDown_log, hrej, hrej_r, hstale, hno6, stepTermDown_log, stepTermDown_commitIndex,
    logMatchAt_zero, hmerge_eq, Nat.zero_add, List.length_take, Nat.min_eq_left hli_len, min_self,
    Nat.max_eq_right (le_of_lt hci_lt)]
  exact ⟨hp₁.currentTerm_eq, hp₁.votedFor_eq, rfl, hp₁.votesGranted_eq, rfl, hp₁.matchIndex_eq,
    le_rfl, le_rfl, by simp, by rw [logTerm_take_of_le le_rfl, hlt_eq],
    by simp [List.take_take, hss_eq], by simp [List.take_take, hss_eq]⟩

/-- Receiving an `InstallSnapshot` RPC preserves `SnapServerProj` across all four Figure 13
branches (stale term, stale snapshot, Step-6 suffix retention, and Step-7 full log discard). -/
private theorem snapServerProj_recvInstallSnapshot {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term lastIdx lastTerm : ℕ} {snapState : State}
    (hen : snapEnabled sh.state (.recvInstallSnapshot p term leader lastIdx lastTerm snapState)) :
    let a := SnapAction.recvInstallSnapshot p term leader lastIdx lastTerm snapState
    SnapServerProj spec ((snapShadowStep spec sh a).state.servers p)
      ((snapShadowStep spec sh a).raft.state.servers p) := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  obtain ⟨_, L_is, hL_is, _, hlt_eq, _, _, _⟩ := hinv.msg_proj _ hen.2
  by_cases hrej : term < (snapStepTermDown (sh.state.servers p) term).currentTerm
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
      simp [installSnapKeepsLog, hrej]
    simpa only [snapShadowStep, snapStepCore, snapToRaftStep, hk, shadowStep_state,
      raftStepCore, ↓reduceIte, SnapServerState.recvInstallSnapshotStep,
      recvAppendEntriesStep_def, hrej, hrej_r] using hp₁
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    have hle := (snapStepTermDown_currentTerm_of_not_lt hrej).2
    by_cases hstale : lastIdx ≤ (sh.state.servers p).snapshotIndex
    · obtain ⟨hci_ge, hmat⟩ := installSnap_stale_match hinv hle hL_is hlt_eq hstale
      have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
        simp [installSnapKeepsLog, snapStepTermDown_snapshotIndex, hstale]
      have hst : lastIdx ≤ (snapStepTermDown (sh.state.servers p) term).snapshotIndex := by
        simpa only [snapStepTermDown_snapshotIndex] using hstale
      simp only [snapShadowStep, snapStepCore, snapToRaftStep, hk, shadowStep_state, raftStepCore,
        ↓reduceIte, SnapServerState.recvInstallSnapshotStep, recvAppendEntriesStep_def, hrej,
        hrej_r, hst, stepTermDown_log, hmat, mergeLog_nil, List.length_nil, Nat.add_zero, min_self,
        stepTermDown_commitIndex, Nat.max_eq_left hci_ge]
      exact serverProj_same_log hp₁ hp₁.currentTerm_eq hp₁.votedFor_eq rfl hp₁.votesGranted_eq
        (by simpa [stepTermDown_commitIndex] using hp₁.commitIndex_eq) hp₁.matchIndex_eq
        (hrlog := (stepTermDown_log (sh.raft.state.servers p) term).symm)
    · by_cases hstep6 : SnapInstallMatch (sh.state.servers p) lastIdx lastTerm
      · exact snapServerProj_recvInstallSnapshot_step6 hinv hen hrej hstale hstep6
      · exact snapServerProj_recvInstallSnapshot_step7 hinv hen hrej hstale hstep6

/-- The reply produced by `recvInstallSnapshot` satisfies `SnapMsgValid` in the stepped shadow. -/
private theorem snapMsgValid_recvInstallSnapshot {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {p leader : P} {term lastIdx lastTerm : ℕ} {snapState : State}
    (hen : snapEnabled sh.state (.recvInstallSnapshot p term leader lastIdx lastTerm snapState)) :
    SnapMsgValid spec
      (snapShadowStep spec sh
        (.recvInstallSnapshot p term leader lastIdx lastTerm snapState)).raft
      ((sh.state.servers p).recvInstallSnapshotStep
        p term leader lastIdx lastTerm snapState).2 := by
  have hp₁ := stepTermDown_proj (hinv.server_proj p) term
  obtain ⟨_, L_is, hL_is, hli_len, hlt_eq, _, _, _⟩ := hinv.msg_proj _ hen.2
  by_cases hrej : term < (snapStepTermDown (sh.state.servers p) term).currentTerm
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
      simp [installSnapKeepsLog, hrej]
    simp [snapShadowStep, snapToRaftStep, hk, SnapServerState.recvInstallSnapshotStep, hrej_r,
      SnapMsgValid, shadowStep_state, raftStepCore, recvAppendEntriesStep_def, hp₁.currentTerm_eq]
  · have hrej_r := hp₁.currentTerm_eq ▸ hrej
    have hle := (snapStepTermDown_currentTerm_of_not_lt hrej).2
    by_cases hstale : lastIdx ≤ (sh.state.servers p).snapshotIndex
    · obtain ⟨_, hmat⟩ := installSnap_stale_match hinv hle hL_is hlt_eq hstale
      have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
        simp [installSnapKeepsLog, snapStepTermDown_snapshotIndex, hstale]
      simp [snapShadowStep, snapToRaftStep, hk, SnapServerState.recvInstallSnapshotStep,
        snapStepTermDown_snapshotIndex, hrej_r, hstale, hmat, SnapMsgValid,
        shadowStep_state, raftStepCore, recvAppendEntriesStep_def, hp₁.currentTerm_eq]
    · by_cases hstep6 : SnapInstallMatch (sh.state.servers p) lastIdx lastTerm
      · have hmat := installSnap_step6_match hinv (Nat.lt_of_not_le hstale) hstep6
        have hk : installSnapKeepsLog (sh.state.servers p) term lastIdx lastTerm = true := by
          simp [installSnapKeepsLog, snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
            snapStepTermDown_log, hstep6]
        simp [snapShadowStep, snapToRaftStep, hk, SnapServerState.recvInstallSnapshotStep,
          snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm, snapStepTermDown_log,
          hrej_r, hstale, hstep6, hmat, SnapMsgValid, shadowStep_state, raftStepCore,
          recvAppendEntriesStep_def, hp₁.currentTerm_eq]
      · have hk := installSnapKeepsLog_eq_false hrej hstale hstep6
        simp [snapShadowStep, snapToRaftStep, hk, hL_is, SnapServerState.recvInstallSnapshotStep,
          snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm, snapStepTermDown_log,
          hrej_r, hstale, hstep6, SnapMsgValid, shadowStep_state, raftStepCore,
          recvAppendEntriesStep_def, Nat.min_eq_left hli_len, hp₁.currentTerm_eq]

private lemma serverProj_step_other {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {act : SnapAction P State Cmd} {q : P} (hq : act.target? ≠ some q) :
    SnapServerProj spec ((snapShadowStep spec sh act).state.servers q)
      ((snapShadowStep spec sh act).raft.state.servers q) := by
  have hs_eq : (snapShadowStep spec sh act).state.servers q = sh.state.servers q :=
    snapStepCore_servers_ne spec false sh.state act hq
  have hr_eq : (snapShadowStep spec sh act).raft.state.servers q = sh.raft.state.servers q := by
    cases act <;> simp only [SnapAction.target?, ne_eq, Option.some.injEq] at hq
    all_goals
      simp only [snapShadowStep, snapToRaftStep, raftInsertMsg, raftRestartSnap]
      try split_ifs
      all_goals simp_all [shadowStep_state, raftStepCore, Ne.symm hq]
  rw [hs_eq, hr_eq]
  exact hinv.server_proj q

/-- Receiving an `InstallSnapshotReply` preserves `SnapServerProj` on server `p`. -/
private theorem snapServerProj_recvInstallSnapshotReply {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) (p follower : P) (term li : ℕ) (succ : Bool) :
    let a := SnapAction.recvInstallSnapshotReply p term follower succ li
    SnapServerProj spec ((snapShadowStep spec sh a).state.servers p)
      ((snapShadowStep spec sh a).raft.state.servers p) := by
  have hp := hinv.server_proj p
  simp only [snapShadowStep, snapStepCore, snapToRaftStep, ↓reduceIte,
    SnapServerState.recvInstallSnapshotReplyStep]
  by_cases h1 : (sh.state.servers p).currentTerm < term
  · simp only [h1, hp.currentTerm_eq ▸ h1, true_or, ↓reduceIte, shadowStep_state, raftStepCore,
      ServerState.recvAppendEntriesReplyStep]
    exact serverProj_same_log hp rfl rfl rfl rfl hp.commitIndex_eq hp.matchIndex_eq
  · by_cases h2 : term = (sh.state.servers p).currentTerm ∧
        (sh.state.servers p).role = .leader ∧ succ = true
    · obtain ⟨ht, hrl, rfl⟩ := h2
      simp only [ht, hrl, hp.role_eq ▸ hrl, lt_irrefl, and_self, or_true, ↓reduceIte,
        shadowStep_state, raftStepCore, ServerState.recvAppendEntriesReplyStep, hp.currentTerm_eq]
      exact serverProj_same_log hp rfl hp.votedFor_eq rfl hp.votesGranted_eq hp.commitIndex_eq
        (by rw [hp.matchIndex_eq])
    · simpa only [h1, h2, or_self, ↓reduceIte] using hp

/-- Every enabled `snapShadowStep` preserves `SnapServerProj` on every server `q`. -/
private theorem snapInvariant_serverProj_step {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {act : SnapAction P State Cmd}
    (hen : snapEnabled sh.state act) (q : P) :
    SnapServerProj spec ((snapShadowStep spec sh act).state.servers q)
      ((snapShadowStep spec sh act).raft.state.servers q) := by
  by_cases hq : act.target? ≠ some q
  · exact serverProj_step_other hinv hq
  · rw [not_ne_iff] at hq
    cases act <;> simp only [SnapAction.target?, Option.some.injEq] at hq <;> try subst hq
    case sendAppendEntries | sendInstallSnapshot | drop | stutter => cases hq
    case startElection p =>
      have hp := hinv.server_proj p
      simp only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte, SnapServerState.startElectionStep, ServerState.startElectionStep]
      exact serverProj_same_log hp (by simp [hp.currentTerm_eq]) rfl rfl rfl hp.commitIndex_eq
        hp.matchIndex_eq
    case recvRequestVote p term cand idx lt =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte] using serverProj_recvRequestVote hinv p cand term idx lt
    case recvRequestVoteReply p term voter granted =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte] using serverProj_recvRequestVoteReply hinv p voter term granted
    case becomeLeader p =>
      have hp := hinv.server_proj p
      have ⟨_, hli, _⟩ := snapProj_bounds hinv p
      simp only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte, SnapServerState.becomeLeaderStep, ServerState.becomeLeaderStep]
      exact serverProj_same_log hp hp.currentTerm_eq hp.votedFor_eq rfl hp.votesGranted_eq
        hp.commitIndex_eq (by simp [hli])
    case clientRequest p cmd =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte] using serverProj_clientRequest hinv p cmd
    case recvAppendEntries => exact snapServerProj_recvAppendEntries hinv hen
    case recvAppendEntriesReply p term follower succ m =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte] using serverProj_recvAppendEntriesReply hinv p follower term m succ
    case advanceCommitIndex p k =>
      obtain ⟨_, hgt, _⟩ := hen
      have hp := hinv.server_proj p
      simp only [snapShadowStep, snapStepCore, snapToRaftStep, shadowStep_state, raftStepCore,
        ↓reduceIte]
      exact serverProj_same_log hp hp.currentTerm_eq hp.votedFor_eq hp.role_eq hp.votesGranted_eq
        rfl hp.matchIndex_eq (hge_ci := le_of_lt hgt)
    case applyNext p =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, ↓reduceIte] using
        serverProj_applyNext hinv hen
    case takeSnapshot p k =>
      simpa only [snapShadowStep, snapStepCore, snapToRaftStep, ↓reduceIte] using
        serverProj_takeSnapshot hinv hen
    case recvInstallSnapshot => exact snapServerProj_recvInstallSnapshot hinv hen
    case recvInstallSnapshotReply p term follower succ li =>
      exact snapServerProj_recvInstallSnapshotReply hinv p follower term li succ
    case restart p =>
      have hp := hinv.server_proj p
      simp only [snapShadowStep, snapStepCore, snapToRaftStep, raftRestartSnap, shadowStep_state,
        raftStepCore, ↓reduceIte, SnapServerState.restartStep, ServerState.restartStep]
      exact ⟨hp.currentTerm_eq, hp.votedFor_eq, rfl, rfl, rfl, rfl, le_rfl, le_rfl,
        hp.log_eq_drop, hp.snapTerm_eq, hp.snapState_eq, hp.snapState_eq⟩

/-- Every enabled `snapShadowStep` preserves pointwise message validity `SnapMsgValid`. -/
private theorem snapInvariant_msgValid_step {sh : SnapShadow P State Cmd}
    (hinv : SnapInvariant spec sh) {act : SnapAction P State Cmd}
    (hen : snapEnabled sh.state act) :
    ∀ m ∈ (snapShadowStep spec sh act).state.msgs,
      SnapMsgValid spec (snapShadowStep spec sh act).raft m := by
  have hsim := snapToRaftStep_sim hinv hen
  obtain ⟨hsub, _, hL_mono, _⟩ := hsim.mono hinv.raft_inv
  cases act with
  | startElection p =>
    refine msgValid_insert hinv.msg_proj hsub hL_mono ?_
    have hp := hinv.server_proj p
    have ⟨_, hli, hlt⟩ := snapProj_bounds hinv p
    simp [snapShadowStep, snapToRaftStep, shadowStep_state, raftStepCore,
      SnapServerState.startElectionStep, ServerState.startElectionStep, SnapMsgValid,
      hp.currentTerm_eq, hli, hlt, lastLogIndex]
  | recvRequestVote p term cand idx lt =>
    refine msgValid_insert hinv.msg_proj hsub hL_mono ?_
    have hp₁ := stepTermDown_proj (hinv.server_proj p) term
    simp only [snapShadowStep, snapToRaftStep, SnapServerState.recvRequestVoteStep,
      recvRequestVote_grant_iff hinv p cand term idx lt]
    split_ifs with h1 <;>
      simp [SnapMsgValid, shadowStep_state, raftStepCore, recvRequestVoteStep_def, h1,
        hp₁.currentTerm_eq]
  | sendAppendEntries _ _ _ =>
    exact msgValid_insert hinv.msg_proj hsub hL_mono (Finset.mem_insert_self _ _)
  | recvAppendEntries p term leader pi pt es lc =>
    refine msgValid_insert hinv.msg_proj hsub hL_mono ?_
    have hp₁ := stepTermDown_proj (hinv.server_proj p) term
    simp only [snapShadowStep, snapToRaftStep, SnapServerState.recvAppendEntriesStep]
    by_cases hrej : term < (snapStepTermDown (sh.state.servers p) term).currentTerm
    · have hrej_r := hp₁.currentTerm_eq ▸ hrej
      simp [hrej_r, SnapMsgValid, shadowStep_state, raftStepCore, recvAppendEntriesStep_def,
        hp₁.currentTerm_eq]
    · have hrej_r := hp₁.currentTerm_eq ▸ hrej
      have hle := (snapStepTermDown_currentTerm_of_not_lt hrej).2
      simp only [hrej, ↓reduceIte, snapStepTermDown_snapshotIndex, snapStepTermDown_snapshotTerm,
        snapStepTermDown_log, recvAppendEntries_match_iff hinv hen hle]
      by_cases hmat : LogMatchAt (sh.raft.state.servers p).log pi pt <;>
        simp [hmat, hrej_r, SnapMsgValid, shadowStep_state, raftStepCore,
          recvAppendEntriesStep_def, stepTermDown_log, hp₁.currentTerm_eq]
  | sendInstallSnapshot p dst =>
    refine msgValid_insert hinv.msg_proj hsub hL_mono ?_
    obtain ⟨hlead, _, hpos, _⟩ := hen
    have hp := hinv.server_proj p
    have ⟨hsnap_len, _, _⟩ := snapProj_bounds hinv p
    exact ⟨hpos, (sh.raft.state.servers p).log,
      hp.currentTerm_eq ▸ hinv.raft_inv.term.leader_log (hp.role_eq ▸ hlead), hsnap_len,
      hp.snapTerm_eq.symm, hp.snapState_eq,
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩
  | recvInstallSnapshot _ _ _ _ _ _ =>
    exact msgValid_insert hinv.msg_proj hsub hL_mono (snapMsgValid_recvInstallSnapshot hinv hen)
  | recvRequestVoteReply _ _ _ _ | becomeLeader _ | clientRequest _ _
  | recvAppendEntriesReply _ _ _ _ _ | advanceCommitIndex _ _ | applyNext _
  | takeSnapshot _ _ | recvInstallSnapshotReply _ _ _ _ _ | restart _ | drop _ | stutter =>
    exact fun m hm => msgValid_mono (hinv.msg_proj m hm) hsub hL_mono

private lemma snapInvariant_step {sh : SnapShadow P State Cmd} (hinv : SnapInvariant spec sh)
    {act : SnapAction P State Cmd} (hen : snapEnabled sh.state act) :
    SnapInvariant spec (snapShadowStep spec sh act) :=
  ⟨(snapToRaftStep_sim hinv hen).raft_inv hinv.raft_inv,
   snapInvariant_serverProj_step hinv hen,
   snapInvariant_msgValid_step hinv hen⟩

omit [DecidableEq P] [DecidableEq State] [DecidableEq Cmd] in
/-- `SnapInvariant` holds in the initial shadow configuration `snapShadowInit`. -/
theorem snapInvariant_init (spec : Consensus.SMRSpec State Cmd Output) :
    SnapInvariant spec (snapShadowInit (P := P) spec) :=
  ⟨raftInvariant_init, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl⟩,
    fun _ hm => absurd hm (Finset.notMem_empty _)⟩

/-- `SnapInvariant` holds at the end of every multi-step `snapShadowLts` execution starting from a
state satisfying `SnapInvariant`. -/
theorem snapInvariant_of_mTr {sh₀ sh : SnapShadow P State Cmd} {xl : List (SnapAction P State Cmd)}
    (hmtr : (snapShadowLts spec).MTr sh₀ xl sh) (hinv : SnapInvariant spec sh₀) :
    SnapInvariant spec sh := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (htr.2.symm ▸ snapInvariant_step hinv htr.1)

/-! ### Monotonicity and two-state shadow lifting -/

private lemma snapShadowStep_snapshotIndex_le {sh : SnapShadow P State Cmd}
    {act : SnapAction P State Cmd} (hen : snapEnabled sh.state act) (p : P) :
    (sh.state.servers p).snapshotIndex ≤
      ((snapShadowStep spec sh act).state.servers p).snapshotIndex := by
  by_cases hq : act.target? ≠ some p
  · rw [snapShadowStep, snapStepCore_servers_ne spec false sh.state act hq]
  · rw [not_ne_iff] at hq
    cases act <;> simp only [SnapAction.target?, Option.some.injEq] at hq <;> try subst hq
    case sendAppendEntries | sendInstallSnapshot | drop | stutter => cases hq
    case takeSnapshot k =>
      simpa [snapShadowStep, snapStepCore, SnapServerState.takeSnapshotStep] using le_of_lt hen.1
    case recvInstallSnapshot p term leader li lt ss =>
      simp only [snapShadowStep, snapStepCore, ↓reduceIte, SnapServerState.recvInstallSnapshotStep]
      split_ifs with h1 h2 <;> simp only [snapStepTermDown_snapshotIndex] at * <;> omega
    case applyNext =>
      simp only [snapShadowStep, snapStepCore, ↓reduceIte, SnapServerState.applyNextStep]
      cases compactedLogEntry? _ _ _ <;> exact le_rfl
    all_goals
      simp only [snapShadowStep, snapStepCore, ↓reduceIte, SnapServerState.startElectionStep,
        SnapServerState.recvRequestVoteStep, SnapServerState.recvRequestVoteReplyStep,
        SnapServerState.becomeLeaderStep, SnapServerState.clientRequestStep,
        SnapServerState.recvAppendEntriesStep, SnapServerState.recvAppendEntriesReplyStep,
        SnapServerState.recvInstallSnapshotReplyStep, SnapServerState.restartStep]
      try split_ifs
      all_goals simp [snapStepTermDown_snapshotIndex]

/-- Monotone history invariants relating an earlier shadow state `sh₁` to a later state `sh₂`. -/
structure SnapShadowMono (sh₁ sh₂ : SnapShadow P State Cmd) : Prop where
  /-- Non-dropping virtual message set grows monotonically. -/
  msgs_sub : sh₁.raft.state.msgs ⊆ sh₂.raft.state.msgs
  /-- Elected leader history is preserved. -/
  elected_mono : ∀ t p, sh₁.raft.elected t = some p → sh₂.raft.elected t = some p
  /-- Virtual leader logs grow monotonically by prefix extension. -/
  leaderLog_mono :
    ∀ t L, sh₁.raft.leaderLog t = some L → ∃ L', sh₂.raft.leaderLog t = some L' ∧ L <+: L'
  /-- Term-committed log prefixes remain committed. -/
  termCommitted_mono : ∀ t k, TermCommitted sh₁.raft t k → TermCommitted sh₂.raft t k
  /-- Operational snapshot boundaries never decrease. -/
  snapshotIndex_le : ∀ p, (sh₁.state.servers p).snapshotIndex ≤ (sh₂.state.servers p).snapshotIndex

/-- Multi-step monotonicity of shadow history and `snapshotIndex` along `snapShadowLts`. -/
theorem snapShadow_mTr_mono {sh₁ sh₂ : SnapShadow P State Cmd} {xl : List (SnapAction P State Cmd)}
    (hmtr : (snapShadowLts spec).MTr sh₁ xl sh₂) (hinv₁ : SnapInvariant spec sh₁) :
    SnapShadowMono sh₁ sh₂ := by
  induction hmtr with
  | refl =>
    exact ⟨Finset.Subset.rfl, fun _ _ h => h, fun _ L h => ⟨L, h, List.prefix_refl _⟩,
      fun _ _ h => h, fun _ => le_rfl⟩
  | @stepL s₁ act _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hm1, hel1, hL1, htc1⟩ := (snapToRaftStep_sim hinv₁ hen).mono hinv₁.raft_inv
    have h2 := ih (snapInvariant_step hinv₁ hen)
    refine ⟨hm1.trans h2.msgs_sub, fun t p hp => h2.elected_mono t p (hel1 t p hp),
      fun t L hL => ?_, fun t k htc => h2.termCommitted_mono t k (htc1 t k htc),
      fun p => le_trans (snapShadowStep_snapshotIndex_le hen p) (h2.snapshotIndex_le p)⟩
    obtain ⟨L', hL', hp1⟩ := hL1 t L hL
    exact (h2.leaderLog_mono t L' hL').imp fun _ ⟨hL'', hp2⟩ => ⟨hL'', hp1.trans hp2⟩

/-- Along any `snapShadowLts` execution preserving `SnapInvariant`, every entry appended to virtual
`leaderLog t` carries term `t`. -/
theorem snapShadow_mTr_leaderLog_suffix {sh₁ sh₂ : SnapShadow P State Cmd}
    {xl : List (SnapAction P State Cmd)} (hmtr : (snapShadowLts spec).MTr sh₁ xl sh₂)
    (hinv₁ : SnapInvariant spec sh₁) {t : ℕ} {L : List (LogEntry Cmd)}
    (hL : sh₁.raft.leaderLog t = some L) :
    ∃ r, sh₂.raft.leaderLog t = some (L ++ r) ∧ ∀ e ∈ r, e.term = t := by
  induction hmtr generalizing L with
  | refl => exact ⟨[], by simp [hL], by simp⟩
  | @stepL sh a _ _ _ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨r₁, hL₁, hr₁⟩ := (snapToRaftStep_sim hinv₁ hen).leaderLog_suffix hinv₁.raft_inv hL
    obtain ⟨r₂, hL₂, hr₂⟩ := ih (snapInvariant_step hinv₁ hen) hL₁
    exact ⟨r₁ ++ r₂, by simpa [List.append_assoc] using hL₂,
      fun e he => (List.mem_append.mp he).elim (hr₁ e) (hr₂ e)⟩

/-- Lifts any two reachable states `s₁ ⟶* s₂` along a `snapLts` execution to shadow states
`sh₁, sh₂` satisfying `SnapInvariant` with matching operational servers and monotone history. -/
theorem two_state_snapShadows {s₁ s₂ : SnapState P State Cmd}
    (hr₁ : SnapReachable spec s₁) (hreach : (snapLts spec).CanReach s₁ s₂) :
    ∃ sh₁ sh₂ : SnapShadow P State Cmd,
      SnapInvariant spec sh₁ ∧ SnapInvariant spec sh₂ ∧
      s₁.servers = sh₁.state.servers ∧ s₂.servers = sh₂.state.servers ∧
      SnapShadowMono sh₁ sh₂ := by
  obtain ⟨xl₁, hmtr₁⟩ := hr₁
  obtain ⟨xl₂, hmtr₂⟩ := hreach
  have h1 := snapMTr_sim_shadow hmtr₁ (snapShadowInit spec) Finset.Subset.rfl rfl
  have hinv₁ := snapInvariant_of_mTr h1.mtr (snapInvariant_init spec)
  have h2 := snapMTr_sim_shadow hmtr₂ _ h1.msgs_sub h1.servers_eq
  exact ⟨_, _, hinv₁, snapInvariant_of_mTr h2.mtr hinv₁, h1.servers_eq, h2.servers_eq,
    snapShadow_mTr_mono h2.mtr hinv₁⟩

end StepPreservation
end Cslib.Distributed.Raft
