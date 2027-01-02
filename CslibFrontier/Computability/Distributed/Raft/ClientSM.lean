/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Raft.Safety
public import CslibFrontier.Computability.Distributed.Consensus.SMR
import CslibFrontier.Computability.Distributed.Raft.CoreInvariant

/-!
# Raft Client State-Machine Execution, Deduplication, and ReadIndex

Wraps the crash-recovery Raft LTS (`Raft.Defs`) over `RaftClientCmd` (`.noop` and
`.clientOp cid seq cmd`) and an arbitrary `Cslib.Distributed.Consensus.SMRSpec State Cmd Output`,
adding explicit volatile execution (`lastApplied`, `smState`), client serial-number deduplication
(`sessions`), and ReadIndex tickets (`readTickets`, requiring a current-term commit and majority
heartbeat confirmation, [OngaroOusterhout2014], Fig. 2-3, pp. 308-309, extended tech. report [29],
May 20, 2014, §8, p. 13). On `.restart p`, volatile fields reset while persistent
`(currentTerm, votedFor, log)` survives and `.applyNext p` replays committed entries identically.

**Model scope and abstractions:** Two modeling abstractions relative to the paper text are noted
explicitly (cf. `Raft.Defs`). First, `.confirmReadHeartbeat p q cid` models the ReadIndex
heartbeat confirmation as an atomic cross-server safety abstraction: it directly inspects
`(s.raft.servers q).currentTerm ≤ rt.term` and inserts `q` into `rt.acks` without placing
`AppendEntries` heartbeat RPC packets in `s.raft.msgs` or updating `q.currentTerm`. Any
asynchronous heartbeat round trip sent after the ticket opens and answered positively by `q` while
`q.currentTerm ≤ rt.term` refines into this atomic step, so ReadIndex freshness and linearizability
proved here hold a fortiori for concrete asynchronous heartbeat RPC rounds. Second,
`HasCurrentTermCommit` permits `.startRead` once the leader has committed any current-term entry
(`logTerm st.log st.commitIndex = st.currentTerm`, whether a blank start-of-term `.noop` or a
client entry), strictly generalizing a dedicated start-of-term `.noop` commit.

## Main definitions

* `Cslib.Distributed.Raft.RaftClientCmd`, `dedupStep`, `dedupSMRSpec`, `seenAfterAux`,
  `effectiveCmdsAux`, `effectiveCmds`: deduplicating `Consensus.SMRSpec` bridge.
* `Cslib.Distributed.Raft.HasCurrentTermCommit`, `ReadTicket`, `RaftSMState`, `RaftSMAction`,
  `raftSMLtsCore`, `raftSMLts`, `RaftSMReachable`, `appliedCmdLog`, `appliedEffectiveLog`,
  `raftSMTraceState`: client-SMR operational Raft LTS and applied logs.

## Main results

* `Cslib.Distributed.Raft.dedupSMRSpec_execLog_fst`, `raftSM_raft_reachable`,
  `raftSM_lastApplied_le_commitIndex`, `raftSM_smState_eq_execLog`, `raftSM_commitPrefix_eq`,
  `raftSM_smrLogAgreement`, `raftSM_effectiveLogAgreement`, `raftSM_stateMachineSafety`,
  `raftSM_dedup_idempotent`, `raftSM_readIndex_ge_prior_commit`.

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Fig. 2-3 (pp. 308-309), §5.5 (p. 313), and extended
  tech. report [29] (Stanford University, May 20, 2014), §8 (p. 13)
* [L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*][Lamport1978]
-/

public section

namespace Cslib.Distributed.Raft

open Cslib Cslib.Distributed.Consensus

/-! ### Client command payloads, deduplication, and `SMRSpec` bridge -/

/-- Log entry payload: a blank start-of-term `.noop` or a deduplicated `.clientOp cid seq cmd`. -/
inductive RaftClientCmd (ClientId Cmd : Type*) where
  /-- Blank no-op entry appended by a leader at the start of its term. -/
  | noop
  /-- Client command `cmd` issued by `cid` with per-client serial number `seq`. -/
  | clientOp (cid : ClientId) (seq : ℕ) (cmd : Cmd)
  deriving @[expose] DecidableEq

/-- Deterministic single-entry transition with per-client serial deduplication. -/
@[expose] def dedupStep {State Cmd Output ClientId : Type*} [DecidableEq ClientId]
    (spec : SMRSpec State Cmd Output)
    (st : State × (ClientId → Option (ℕ × Output))) (c : RaftClientCmd ClientId Cmd) :
    (State × (ClientId → Option (ℕ × Output))) × Option Output :=
  match c with
  | .noop => (st, none)
  | .clientOp cid seq cmd =>
    let res := spec.step st.1 cmd
    let fresh := ((res.1, Function.update st.2 cid (some (seq, res.2))), some res.2)
    match st.2 cid with
    | some (lastSeq, out) =>
      if seq ≤ lastSeq then (st, if seq = lastSeq then some out else none) else fresh
    | none => fresh

/-- Deduplicating `Consensus.SMRSpec` over `RaftClientCmd` wrapping `spec`. -/
@[expose] def dedupSMRSpec {State Cmd Output ClientId : Type*} [DecidableEq ClientId]
    (spec : SMRSpec State Cmd Output) :
    SMRSpec (State × (ClientId → Option (ℕ × Output)))
      (RaftClientCmd ClientId Cmd) (Option Output) :=
  ⟨(spec.init, fun _ => none), dedupStep spec⟩

/-- Per-client highest executed serial numbers after processing a command list from `seen`. -/
@[expose] def seenAfterAux {ClientId Cmd : Type*} [DecidableEq ClientId]
    (seen : ClientId → Option ℕ) : List (RaftClientCmd ClientId Cmd) → (ClientId → Option ℕ)
  | [] => seen
  | .noop :: rest => seenAfterAux seen rest
  | .clientOp cid seq _ :: rest =>
    match seen cid with
    | some lastSeq => if seq ≤ lastSeq then seenAfterAux seen rest
        else seenAfterAux (Function.update seen cid (some seq)) rest
    | none => seenAfterAux (Function.update seen cid (some seq)) rest

/-- Non-duplicate client commands executed from a `RaftClientCmd` list starting from `seen`. -/
@[expose] def effectiveCmdsAux {ClientId Cmd : Type*} [DecidableEq ClientId]
    (seen : ClientId → Option ℕ) : List (RaftClientCmd ClientId Cmd) → List Cmd
  | [] => []
  | .noop :: rest => effectiveCmdsAux seen rest
  | .clientOp cid seq cmd :: rest =>
    match seen cid with
    | some lastSeq => if seq ≤ lastSeq then effectiveCmdsAux seen rest
        else cmd :: effectiveCmdsAux (Function.update seen cid (some seq)) rest
    | none => cmd :: effectiveCmdsAux (Function.update seen cid (some seq)) rest

/-- Deduplicated client command log executed from a list of Raft log entries. -/
@[expose] def effectiveCmds {ClientId Cmd : Type*} [DecidableEq ClientId]
    (entries : List (LogEntry (RaftClientCmd ClientId Cmd))) : List Cmd :=
  effectiveCmdsAux (fun _ => none) (entries.map LogEntry.cmd)

/-! ### 4-tier `simp` / `scoped grind` API for deduplication -/

section DedupAPI

variable {State Cmd Output ClientId : Type*} [DecidableEq ClientId]

/-- Applying `.noop` leaves `(st, sess)` unchanged and emits `none`. -/
@[simp, scoped grind =] theorem dedupStep_noop (spec : SMRSpec State Cmd Output)
    (st : State × (ClientId → Option (ℕ × Output))) : dedupStep spec st .noop = (st, none) := rfl
/-- Applying a client command with no session record executes `spec.step` once. -/
@[scoped grind =] theorem dedupStep_clientOp_none (spec : SMRSpec State Cmd Output)
    {st : State} {sess : ClientId → Option (ℕ × Output)} {cid : ClientId} {seq : ℕ} {cmd : Cmd}
    (h : sess cid = none) :
    dedupStep spec (st, sess) (.clientOp cid seq cmd) =
      (((spec.step st cmd).1, Function.update sess cid (some (seq, (spec.step st cmd).2))),
        some (spec.step st cmd).2) := by simp [dedupStep, h]
/-- Applying a duplicate client command (`seq ≤ lastSeq`) leaves `(st, sess)` unchanged. -/
theorem dedupStep_clientOp_dup (spec : SMRSpec State Cmd Output)
    {st : State} {sess : ClientId → Option (ℕ × Output)} {cid : ClientId}
    {seq lastSeq : ℕ} {cmd : Cmd} {out : Output}
    (h : sess cid = some (lastSeq, out)) (hle : seq ≤ lastSeq) :
    dedupStep spec (st, sess) (.clientOp cid seq cmd) =
      ((st, sess), if seq = lastSeq then some out else none) := by simp [dedupStep, h, hle]
/-- Applying a fresh client command (`lastSeq < seq`) executes `spec.step` and updates `sess`. -/
theorem dedupStep_clientOp_fresh (spec : SMRSpec State Cmd Output)
    {st : State} {sess : ClientId → Option (ℕ × Output)} {cid : ClientId}
    {seq lastSeq : ℕ} {cmd : Cmd} {out : Output}
    (h : sess cid = some (lastSeq, out)) (hlt : lastSeq < seq) :
    dedupStep spec (st, sess) (.clientOp cid seq cmd) =
      (((spec.step st cmd).1, Function.update sess cid (some (seq, (spec.step st cmd).2))),
        some (spec.step st cmd).2) := by simp [dedupStep, h, Nat.not_le_of_gt hlt]
private lemma dedupStep_other (spec : SMRSpec State Cmd Output)
    (st : State × (ClientId → Option (ℕ × Output))) {cid cid' : ClientId} (hne : cid' ≠ cid)
    (seq : ℕ) (cmd : Cmd) : (dedupStep spec st (.clientOp cid' seq cmd)).1.2 cid = st.2 cid := by
  rcases st with ⟨sv, sess⟩
  cases h : sess cid' with
  | none => simp [dedupStep, h, Function.update, hne.symm]
  | some p =>
    simp only [dedupStep, h]
    split_ifs <;> simp [Function.update, hne.symm]

/-- Initial state of `dedupSMRSpec spec` pairs `spec.init` with the empty session table. -/
@[simp, scoped grind =] theorem dedupSMRSpec_init (spec : SMRSpec State Cmd Output) :
    (dedupSMRSpec (ClientId := ClientId) spec).init = (spec.init, fun _ => none) := rfl
/-- Step function of `dedupSMRSpec spec` is `dedupStep spec`. -/
@[simp, scoped grind =] theorem dedupSMRSpec_step (spec : SMRSpec State Cmd Output) :
    (dedupSMRSpec (ClientId := ClientId) spec).step = dedupStep spec := rfl
/-- Empty command list leaves `seen` unchanged. -/
@[simp, scoped grind =] theorem seenAfterAux_nil (seen : ClientId → Option ℕ) :
    seenAfterAux seen ([] : List (RaftClientCmd ClientId Cmd)) = seen := rfl
/-- `.noop` leaves `seenAfterAux` unchanged. -/
@[simp, scoped grind =] theorem seenAfterAux_cons_noop (seen : ClientId → Option ℕ)
    (rest : List (RaftClientCmd ClientId Cmd)) :
    seenAfterAux seen (.noop :: rest) = seenAfterAux seen rest := rfl

/-- `seenAfterAux` distributes over list concatenation. -/
@[simp, scoped grind =] theorem seenAfterAux_append (seen : ClientId → Option ℕ)
    (l₁ l₂ : List (RaftClientCmd ClientId Cmd)) :
    seenAfterAux seen (l₁ ++ l₂) = seenAfterAux (seenAfterAux seen l₁) l₂ := by
  match l₁ with
  | [] => rfl
  | .noop :: rest => exact seenAfterAux_append seen rest l₂
  | .clientOp cid seq _ :: rest =>
    dsimp only [List.cons_append, seenAfterAux]
    cases seen cid with
    | none => exact seenAfterAux_append _ rest l₂
    | some lastSeq =>
      by_cases hle : seq ≤ lastSeq <;> simp only [hle, ↓reduceIte] <;>
        exact seenAfterAux_append _ rest l₂

/-- Empty command list yields no effective commands. -/
@[simp, scoped grind =] theorem effectiveCmdsAux_nil (seen : ClientId → Option ℕ) :
    effectiveCmdsAux seen ([] : List (RaftClientCmd ClientId Cmd)) = [] := rfl
/-- `.noop` emits no effective command. -/
@[simp, scoped grind =] theorem effectiveCmdsAux_cons_noop (seen : ClientId → Option ℕ)
    (rest : List (RaftClientCmd ClientId Cmd)) :
    effectiveCmdsAux seen (.noop :: rest) = effectiveCmdsAux seen rest := rfl
/-- Empty entry log yields no effective commands. -/
@[simp, scoped grind =] theorem effectiveCmds_nil :
    effectiveCmds ([] : List (LogEntry (RaftClientCmd ClientId Cmd))) = [] := rfl

/-- `effectiveCmdsAux` distributes over list concatenation. -/
@[simp, scoped grind =] theorem effectiveCmdsAux_append (seen : ClientId → Option ℕ)
    (l₁ l₂ : List (RaftClientCmd ClientId Cmd)) :
    effectiveCmdsAux seen (l₁ ++ l₂) =
      effectiveCmdsAux seen l₁ ++ effectiveCmdsAux (seenAfterAux seen l₁) l₂ := by
  match l₁ with
  | [] => rfl
  | .noop :: rest => exact effectiveCmdsAux_append seen rest l₂
  | .clientOp cid seq cmd :: rest =>
    dsimp only [List.cons_append, effectiveCmdsAux, seenAfterAux]
    cases seen cid with
    | none => simp only [List.cons_append, effectiveCmdsAux_append]
    | some lastSeq =>
      by_cases hle : seq ≤ lastSeq <;>
        simp only [hle, ↓reduceIte, List.cons_append, effectiveCmdsAux_append]

/-- Prefix monotonicity of `effectiveCmdsAux`. -/
theorem effectiveCmdsAux_prefix {seen : ClientId → Option ℕ}
    {l₁ l₂ : List (RaftClientCmd ClientId Cmd)} (h : l₁ <+: l₂) :
    effectiveCmdsAux seen l₁ <+: effectiveCmdsAux seen l₂ :=
  h.elim fun _ h' => h' ▸ effectiveCmdsAux_append seen l₁ _ ▸ List.prefix_append _ _
/-- Prefix monotonicity of `effectiveCmds`. -/
theorem effectiveCmds_prefix {l₁ l₂ : List (LogEntry (RaftClientCmd ClientId Cmd))}
    (h : l₁ <+: l₂) : effectiveCmds l₁ <+: effectiveCmds l₂ :=
  effectiveCmdsAux_prefix (h.map LogEntry.cmd)
/-- Prefix compatibility is preserved by `effectiveCmds`. -/
theorem logPrefixCompat_effectiveCmds {l₁ l₂ : List (LogEntry (RaftClientCmd ClientId Cmd))}
    (h : LogPrefixCompat l₁ l₂) : LogPrefixCompat (effectiveCmds l₁) (effectiveCmds l₂) :=
  h.imp effectiveCmds_prefix effectiveCmds_prefix
private lemma update_map_fst {sess : ClientId → Option (ℕ × Output)} (cid : ClientId)
    (seq : ℕ) (out : Output) :
    (fun c => (Function.update sess cid (some (seq, out)) c).map Prod.fst) =
      Function.update (fun c => (sess c).map Prod.fst) cid (some seq) := by
  funext c
  by_cases hc : c = cid <;> simp [hc]

/-- Executing `dedupSMRSpec spec` matches `spec.execLogFrom` on `effectiveCmdsAux` and updates
recorded serial numbers according to `seenAfterAux`. -/
theorem dedupSMRSpec_execLogFrom_eq (spec : SMRSpec State Cmd Output)
    (st : State) (sess : ClientId → Option (ℕ × Output)) :
    ∀ cmds : List (RaftClientCmd ClientId Cmd),
      ((dedupSMRSpec spec).execLogFrom (st, sess) cmds).1 =
          spec.execLogFrom st (effectiveCmdsAux (fun c => (sess c).map Prod.fst) cmds) ∧
        (fun c => (((dedupSMRSpec spec).execLogFrom (st, sess) cmds).2 c).map Prod.fst) =
          seenAfterAux (fun c => (sess c).map Prod.fst) cmds
  | [] => ⟨rfl, rfl⟩
  | .noop :: rest => dedupSMRSpec_execLogFrom_eq spec st sess rest
  | .clientOp cid seq cmd :: rest => by
    cases h : sess cid with
    | none =>
      rw [SMRSpec.execLogFrom_cons, dedupSMRSpec_step, dedupStep_clientOp_none spec h]
      simpa only [effectiveCmdsAux, seenAfterAux, h, Option.map_none, SMRSpec.execLogFrom_cons,
        update_map_fst] using dedupSMRSpec_execLogFrom_eq spec (spec.step st cmd).1
          (Function.update sess cid (some (seq, (spec.step st cmd).2))) rest
    | some p =>
      by_cases hle : seq ≤ p.1
      · rw [SMRSpec.execLogFrom_cons, dedupSMRSpec_step, dedupStep_clientOp_dup spec h hle]
        simpa only [effectiveCmdsAux, seenAfterAux, h, Option.map_some, hle, ↓reduceIte]
          using dedupSMRSpec_execLogFrom_eq spec st sess rest
      · rw [SMRSpec.execLogFrom_cons, dedupSMRSpec_step,
          dedupStep_clientOp_fresh spec h (Nat.lt_of_not_le hle)]
        simpa only [effectiveCmdsAux, seenAfterAux, h, Option.map_some, hle, ↓reduceIte,
          SMRSpec.execLogFrom_cons, update_map_fst] using dedupSMRSpec_execLogFrom_eq spec
            (spec.step st cmd).1
            (Function.update sess cid (some (seq, (spec.step st cmd).2))) rest
/-- Executing `dedupSMRSpec spec` on a Raft log agrees with `spec.execLog` on `effectiveCmds`. -/
theorem dedupSMRSpec_execLog_fst (spec : SMRSpec State Cmd Output)
    (entries : List (LogEntry (RaftClientCmd ClientId Cmd))) :
    ((dedupSMRSpec spec).execLog (entries.map LogEntry.cmd)).1 =
      spec.execLog (effectiveCmds entries) :=
  (dedupSMRSpec_execLogFrom_eq spec spec.init (fun _ => none) (entries.map LogEntry.cmd)).1

private lemma dedupStep_snd_eq_or (spec : SMRSpec State Cmd Output)
    (st : State × (ClientId → Option (ℕ × Output))) :
    ∀ (c : RaftClientCmd ClientId Cmd) (cid : ClientId),
      (dedupStep spec st c).1.2 cid = st.2 cid ∨
        ∃ seq cmd, c = .clientOp cid seq cmd ∧ (∀ p, st.2 cid = some p → p.1 < seq) ∧
          (dedupStep spec st c).1.2 cid = some (seq, (spec.step st.1 cmd).2)
  | .noop, _ => Or.inl rfl
  | .clientOp cid' seq cmd, cid => by
    rcases st with ⟨sv, sess⟩
    rcases eq_or_ne cid' cid with rfl | hne
    · cases h : sess cid' with
      | none =>
        exact Or.inr ⟨seq, cmd, rfl, fun _ hp => (by cases h.symm.trans hp),
          by simp [dedupStep_clientOp_none spec h]⟩
      | some p =>
        exact (le_or_gt seq p.1).elim
          (fun hle => Or.inl (by simp [dedupStep_clientOp_dup spec h hle])) fun hlt =>
          Or.inr ⟨seq, cmd, rfl, fun _ hq => Option.some.inj (h.symm.trans hq) ▸ hlt,
            by simp [dedupStep_clientOp_fresh spec h hlt]⟩
    · exact Or.inl (dedupStep_other spec (sv, sess) hne seq cmd)

/-- Session entries under `dedupSMRSpec` are monotonic in serial and preserve cached outputs. -/
theorem dedupSMRSpec_execLogFrom_mono (spec : SMRSpec State Cmd Output) :
    ∀ (l : List (RaftClientCmd ClientId Cmd)) (st : State × (ClientId → Option (ℕ × Output)))
      (cid : ClientId) (n : ℕ) (out : Output), st.2 cid = some (n, out) →
      ∃ n' out', ((dedupSMRSpec spec).execLogFrom st l).2 cid = some (n', out') ∧
        (n < n' ∨ (n' = n ∧ out' = out))
  | [], _, _, n, out, h => ⟨n, out, h, Or.inr ⟨rfl, rfl⟩⟩
  | c :: rest, st, cid, n, out, h => by
    simp only [SMRSpec.execLogFrom, dedupSMRSpec_step]
    rcases dedupStep_snd_eq_or spec st c cid with hsame | ⟨seq, cmd, _, hgt, hupd⟩
    · exact dedupSMRSpec_execLogFrom_mono spec rest _ cid n out (hsame.trans h)
    · have hlt := hgt (n, out) h
      obtain ⟨n', out', h', hord⟩ :=
        dedupSMRSpec_execLogFrom_mono spec rest _ cid seq (spec.step st.1 cmd).2 hupd
      exact ⟨n', out', h', Or.inl (by omega)⟩

/-- Session record for `cid` is unchanged across `l` if all `cid` commands have serial `≤ n`. -/
theorem dedupSMRSpec_execLogFrom_const_of_le (spec : SMRSpec State Cmd Output) :
    ∀ (l : List (RaftClientCmd ClientId Cmd)) (st : State × (ClientId → Option (ℕ × Output)))
      (cid : ClientId) (n : ℕ) (out : Output), st.2 cid = some (n, out) →
      (∀ c ∈ l, ∀ seq cmd, c = .clientOp cid seq cmd → seq ≤ n) →
      ((dedupSMRSpec spec).execLogFrom st l).2 cid = some (n, out)
  | [], _, _, _, _, h, _ => h
  | c :: rest, st, cid, n, out, h, hle => by
    simp only [SMRSpec.execLogFrom, dedupSMRSpec_step]
    rcases dedupStep_snd_eq_or spec st c cid with hsame | ⟨seq, cmd, hc, hgt, _⟩
    · exact dedupSMRSpec_execLogFrom_const_of_le spec rest _ cid n out (hsame.trans h)
        fun c' hm => hle c' (List.mem_cons_of_mem _ hm)
    · exact absurd (hle c List.mem_cons_self seq cmd hc) (Nat.not_le_of_gt (hgt (n, out) h))

/-- If prior session serials and commands for `cid` in `l` are `< n`, final serials stay `< n`. -/
theorem dedupSMRSpec_execLogFrom_lt (spec : SMRSpec State Cmd Output) :
    ∀ (l : List (RaftClientCmd ClientId Cmd)) (st : State × (ClientId → Option (ℕ × Output)))
      (cid : ClientId) (n : ℕ), (∀ prev, st.2 cid = some prev → prev.1 < n) →
      (∀ c ∈ l, ∀ seq cmd, c = .clientOp cid seq cmd → seq < n) →
      ∀ prev, ((dedupSMRSpec spec).execLogFrom st l).2 cid = some prev → prev.1 < n
  | [], _, _, _, h0, _ => h0
  | c :: rest, st, cid, n, h0, hlt => by
    simp only [SMRSpec.execLogFrom, dedupSMRSpec_step]
    have hr := fun c' hm => hlt c' (List.mem_cons_of_mem _ hm)
    rcases dedupStep_snd_eq_or spec st c cid with hsame | ⟨seq, cmd, hc, _, hupd⟩
    · exact dedupSMRSpec_execLogFrom_lt spec rest _ cid n
        (fun prev hp => h0 prev (hsame.symm.trans hp)) hr
    · exact dedupSMRSpec_execLogFrom_lt spec rest _ cid n
        (fun prev hp => Option.some.inj (hupd.symm.trans hp) ▸ hlt c List.mem_cons_self seq cmd hc)
        hr

end DedupAPI

/-! ### ReadIndex tickets and extended client-SMR Raft LTS -/

/-- Extended §8 Precaution 1: server `st` is a leader with a current-term committed entry. -/
@[expose] def HasCurrentTermCommit {P V : Type*} (st : ServerState P V) : Prop :=
  st.role = .leader ∧ 1 ≤ st.commitIndex ∧ logTerm st.log st.commitIndex = st.currentTerm

instance instDecidableHasCurrentTermCommit {P V : Type*} (st : ServerState P V) :
    Decidable (HasCurrentTermCommit st) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Active ReadIndex ticket held by a leader for a pending client read-only query. -/
@[ext]
structure ReadTicket (P : Type*) where
  /-- Leader term when this read ticket was opened. -/
  term : ℕ
  /-- Snapshot of the leader's `commitIndex` when this read ticket was opened. -/
  readIndex : ℕ
  /-- Client request serial identifier bound to this read ticket. -/
  reqId : ℕ
  /-- Servers confirmed to have `currentTerm ≤ term` since this ticket was opened. -/
  acks : Finset P
  deriving @[expose] DecidableEq

/-- Extended operational Raft state pairing M1 `RaftState` with volatile execution (`lastApplied`,
`smState`), deduplication (`sessions`), and ReadIndex tickets (`readTickets`). -/
@[ext]
structure RaftSMState (P ClientId State Cmd Output : Type*) where
  /-- Underlying fixed-cluster crash-recovery Raft state over `RaftClientCmd`. -/
  raft : RaftState P (RaftClientCmd ClientId Cmd)
  /-- Highest 1-based log index applied by each server (volatile; reset to `0` on `.restart`). -/
  lastApplied : P → ℕ
  /-- Local state-machine state of each server (volatile; reset to `spec.init` on `.restart`). -/
  smState : P → State
  /-- Per-server client deduplication table (volatile; reset to `fun _ => none` on `.restart`). -/
  sessions : P → ClientId → Option (ℕ × Output)
  /-- Per-server active ReadIndex tickets (volatile; reset to `fun _ => none` on `.restart`). -/
  readTickets : P → ClientId → Option (ReadTicket P)

/-- Transition labels of the Raft client-SMR LTS (`raftSMLtsCore`). -/
inductive RaftSMAction (P ClientId Cmd : Type*) where
  /-- Underlying M1 crash-recovery Raft transition (resetting volatile SM fields on `.restart`). -/
  | raft (act : RaftAction P (RaftClientCmd ClientId Cmd))
  /-- Server `p` applies entry `lastApplied p + 1` (when `< commitIndex p`). -/
  | applyNext (p : P)
  /-- Leader `p` opens a ReadIndex ticket for client `cid` and request id `reqId`. -/
  | startRead (p : P) (cid : ClientId) (reqId : ℕ)
  /-- Leader `p` atomically checks `currentTerm q ≤ rt.term` and adds `q` to `cid`'s acks. -/
  | confirmReadHeartbeat (p q : P) (cid : ClientId)
  /-- Leader `p` completes `cid`'s ReadIndex ticket once applied and heartbeat-confirmed. -/
  | completeRead (p : P) (cid : ClientId) (reqId : ℕ)
  deriving @[expose] DecidableEq

section RaftSMDefs

variable {P ClientId State Cmd Output : Type*}

/-- Initial global configuration of the Raft client-SMR transition system. -/
@[expose] def raftSMInitState (spec : SMRSpec State Cmd Output) :
    RaftSMState P ClientId State Cmd Output :=
  ⟨raftInitState, fun _ => 0, fun _ => spec.init, fun _ _ => none, fun _ _ => none⟩

/-- Parameterized enabling predicate (`true`: atomic majority heartbeat check for ReadIndex;
`false`: no heartbeat check). -/
@[expose] def raftSMEnabledCore [Fintype P] (requireHeartbeat : Bool)
    (s : RaftSMState P ClientId State Cmd Output) (act : RaftSMAction P ClientId Cmd) : Prop :=
  match act with
  | .raft a => raftEnabled s.raft a
  | .applyNext p => s.lastApplied p < (s.raft.servers p).commitIndex
  | .startRead p _ _ => HasCurrentTermCommit (s.raft.servers p)
  | .confirmReadHeartbeat p q cid =>
    match s.readTickets p cid with
    | none => False
    | some rt => (s.raft.servers p).role = .leader ∧
        (s.raft.servers p).currentTerm = rt.term ∧ (s.raft.servers q).currentTerm ≤ rt.term
  | .completeRead p cid reqId =>
    match s.readTickets p cid with
    | none => False
    | some rt => rt.reqId = reqId ∧ (s.raft.servers p).role = .leader ∧
        (s.raft.servers p).currentTerm = rt.term ∧ rt.readIndex ≤ s.lastApplied p ∧
        (requireHeartbeat = true → Fintype.card P < 2 * rt.acks.card)

instance instDecidableRaftSMEnabledCore [Fintype P] [DecidableEq P] [DecidableEq ClientId]
    [DecidableEq Cmd] (req : Bool) (s : RaftSMState P ClientId State Cmd Output) :
    (act : RaftSMAction P ClientId Cmd) → Decidable (raftSMEnabledCore req s act)
  | .raft a => instDecidableRaftEnabled s.raft a
  | .applyNext _ => inferInstanceAs (Decidable (_ < _))
  | .startRead p _ _ => instDecidableHasCurrentTermCommit (s.raft.servers p)
  | .confirmReadHeartbeat p _ cid | .completeRead p cid _ => by
    dsimp only [raftSMEnabledCore]
    cases s.readTickets p cid <;> exact inferInstance

/-- Client-SMR enabling predicate requiring atomic majority heartbeat confirmation for reads. -/
@[expose] def raftSMEnabled [Fintype P] (s : RaftSMState P ClientId State Cmd Output)
    (act : RaftSMAction P ClientId Cmd) : Prop := raftSMEnabledCore true s act

instance instDecidableRaftSMEnabled [Fintype P] [DecidableEq P] [DecidableEq ClientId]
    [DecidableEq Cmd] (s : RaftSMState P ClientId State Cmd Output)
    (act : RaftSMAction P ClientId Cmd) : Decidable (raftSMEnabled s act) :=
  instDecidableRaftSMEnabledCore true s act

/-- Operational transition function of the Raft client-SMR state machine. -/
@[expose] def raftSMStep [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) (s : RaftSMState P ClientId State Cmd Output)
    (act : RaftSMAction P ClientId Cmd) : RaftSMState P ClientId State Cmd Output :=
  match act with
  | .raft a =>
    let r' := raftStep s.raft a
    match a with
    | .restart p => ⟨r', Function.update s.lastApplied p 0, Function.update s.smState p spec.init,
        Function.update s.sessions p (fun _ => none),
        Function.update s.readTickets p (fun _ => none)⟩
    | _ => { s with raft := r' }
  | .applyNext p =>
    match logEntry? (s.raft.servers p).log (s.lastApplied p + 1) with
    | none => s
    | some e =>
      let ((sm', sess'), _) := dedupStep spec (s.smState p, s.sessions p) e.cmd
      ⟨s.raft, Function.update s.lastApplied p (s.lastApplied p + 1),
        Function.update s.smState p sm', Function.update s.sessions p sess', s.readTickets⟩
  | .startRead p cid reqId =>
    { s with
      readTickets := Function.update s.readTickets p (Function.update (s.readTickets p) cid
        (some ⟨(s.raft.servers p).currentTerm, (s.raft.servers p).commitIndex, reqId, {p}⟩)) }
  | .confirmReadHeartbeat p q cid =>
    match s.readTickets p cid with
    | none => s
    | some rt =>
      { s with
        readTickets := Function.update s.readTickets p
          (Function.update (s.readTickets p) cid (some { rt with acks := insert q rt.acks })) }
  | .completeRead p cid _ =>
    { s with
      readTickets := Function.update s.readTickets p (Function.update (s.readTickets p) cid none) }

/-- Parameterized Raft client-SMR LTS (`requireHeartbeat = true` gives `raftSMLts`). -/
@[expose] def raftSMLtsCore [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (requireHeartbeat : Bool) (spec : SMRSpec State Cmd Output) :
    LTS (RaftSMState P ClientId State Cmd Output) (RaftSMAction P ClientId Cmd) where
  Tr s act s' := raftSMEnabledCore requireHeartbeat s act ∧ s' = raftSMStep spec s act

/-- Raft client-SMR LTS with atomic majority heartbeat confirmation for ReadIndex reads. -/
@[expose] def raftSMLts [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) :
    LTS (RaftSMState P ClientId State Cmd Output) (RaftSMAction P ClientId Cmd) :=
  raftSMLtsCore true spec
/-- Reachability from `raftSMInitState spec` in `raftSMLts spec`. -/
@[expose] def RaftSMReachable [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
    (spec : SMRSpec State Cmd Output) (s : RaftSMState P ClientId State Cmd Output) : Prop :=
  (raftSMLts spec).CanReach (raftSMInitState spec) s
/-- Underlying `RaftAction` trace extracted from a `RaftSMAction` trace. -/
@[expose] def projectRaftActions :
    List (RaftSMAction P ClientId Cmd) → List (RaftAction P (RaftClientCmd ClientId Cmd))
  | [] => []
  | .raft a :: rest => a :: projectRaftActions rest
  | _ :: rest => projectRaftActions rest
/-- Prefix of `RaftClientCmd` entries applied by server `p` in state `s`. -/
@[expose] def appliedCmdLog (s : RaftSMState P ClientId State Cmd Output) (p : P) :
    List (RaftClientCmd ClientId Cmd) :=
  ((s.raft.servers p).log.take (s.lastApplied p)).map LogEntry.cmd
/-- Prefix of deduplicated client `Cmd`s executed by server `p` in state `s`. -/
@[expose] def appliedEffectiveLog [DecidableEq ClientId]
    (s : RaftSMState P ClientId State Cmd Output) (p : P) : List Cmd :=
  effectiveCmds ((s.raft.servers p).log.take (s.lastApplied p))

end RaftSMDefs

/-! ### 4-tier `simp` / `scoped grind` API for `RaftSMState` and `raftSMStep` -/

section RaftSMAPI

variable {P ClientId State Cmd Output : Type*}
  [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
  (spec : SMRSpec State Cmd Output) (s : RaftSMState P ClientId State Cmd Output)

/-- Underlying Raft component after `.raft a` is `raftStep s.raft a`. -/
@[simp, scoped grind =] theorem raftSMStep_raft_field
    (a : RaftAction P (RaftClientCmd ClientId Cmd)) :
    (raftSMStep spec s (.raft a)).raft = raftStep s.raft a := by cases a <;> rfl
/-- `.applyNext` leaves `s.raft` unchanged. -/
@[simp, scoped grind =] theorem raftSMStep_applyNext_raft (p : P) :
    (raftSMStep spec s (.applyNext p)).raft = s.raft := by
  dsimp only [raftSMStep]
  cases logEntry? (s.raft.servers p).log (s.lastApplied p + 1) <;> rfl
/-- `.startRead` leaves `s.raft` unchanged. -/
@[simp, scoped grind =] theorem raftSMStep_startRead_raft (p : P) (cid : ClientId) (reqId : ℕ) :
    (raftSMStep spec s (.startRead p cid reqId)).raft = s.raft := rfl
/-- `.confirmReadHeartbeat` leaves `s.raft` unchanged. -/
@[simp, scoped grind =] theorem raftSMStep_confirmReadHeartbeat_raft (p q : P) (cid : ClientId) :
    (raftSMStep spec s (.confirmReadHeartbeat p q cid)).raft = s.raft := by
  dsimp only [raftSMStep]
  cases s.readTickets p cid <;> rfl
/-- `.completeRead` leaves `s.raft` unchanged. -/
@[simp, scoped grind =] theorem raftSMStep_completeRead_raft (p : P) (cid : ClientId) (reqId : ℕ) :
    (raftSMStep spec s (.completeRead p cid reqId)).raft = s.raft := rfl
/-- Crash-restart resets server `p`'s `lastApplied` to `0`. -/
@[simp, scoped grind =] theorem raftSMStep_restart_lastApplied (p : P) :
    (raftSMStep spec s (.raft (.restart p))).lastApplied p = 0 := by simp [raftSMStep]
/-- Crash-restart resets server `p`'s `smState` to `spec.init`. -/
@[simp, scoped grind =] theorem raftSMStep_restart_smState (p : P) :
    (raftSMStep spec s (.raft (.restart p))).smState p = spec.init := by simp [raftSMStep]
/-- Crash-restart clears server `p`'s `sessions` table. -/
@[simp, scoped grind =] theorem raftSMStep_restart_sessions (p : P) (cid : ClientId) :
    (raftSMStep spec s (.raft (.restart p))).sessions p cid = none := by simp [raftSMStep]
/-- Crash-restart clears server `p`'s `readTickets`. -/
@[simp, scoped grind =] theorem raftSMStep_restart_readTickets (p : P) (cid : ClientId) :
    (raftSMStep spec s (.raft (.restart p))).readTickets p cid = none := by simp [raftSMStep]

private lemma update2_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β → γ) {a a' : α} {b b' : β} (v : γ) (h : ¬ (a' = a ∧ b' = b)) :
    Function.update f a (Function.update (f a) b v) a' b' = f a' b' :=
  (eq_or_ne a' a).elim (fun h1 => h1 ▸ by simp [show b' ≠ b from fun h' => h ⟨h1, h'⟩])
    fun ha => by simp [ha]

/-- Classification of an active ReadIndex ticket after a single `raftSMStep`. -/
theorem raftSMStep_readTickets_some {act : RaftSMAction P ClientId Cmd}
    {L : P} {cid : ClientId} {rt : ReadTicket P}
    (hrt : (raftSMStep spec s act).readTickets L cid = some rt) :
    s.readTickets L cid = some rt ∨
    (∃ r, act = .startRead L cid r ∧ rt = ⟨(s.raft.servers L).currentTerm,
      (s.raft.servers L).commitIndex, r, {L}⟩) ∨
    ∃ q rt0, act = .confirmReadHeartbeat L q cid ∧ s.readTickets L cid = some rt0 ∧
      rt = { rt0 with acks := insert q rt0.acks } := by
  cases act with
  | raft a =>
    cases a with
    | restart p =>
      rcases eq_or_ne L p with rfl | hne
      · simp [raftSMStep] at hrt
      · exact Or.inl (by simpa [raftSMStep, hne] using hrt)
    | _ => exact Or.inl hrt
  | applyNext _ =>
    dsimp only [raftSMStep] at hrt
    split at hrt <;> exact Or.inl hrt
  | startRead p c r =>
    by_cases h : L = p ∧ cid = c
    · obtain ⟨rfl, rfl⟩ := h
      simp only [raftSMStep, Function.update_self, Option.some.injEq] at hrt
      exact Or.inr (Or.inl ⟨r, rfl, hrt.symm⟩)
    · exact Or.inl (by simpa [raftSMStep, update2_ne _ _ h] using hrt)
  | confirmReadHeartbeat p q c =>
    dsimp only [raftSMStep] at hrt
    cases ht0 : s.readTickets p c with
    | none => exact Or.inl (by rwa [ht0] at hrt)
    | some rt0 =>
      rw [ht0] at hrt
      by_cases h : L = p ∧ cid = c
      · obtain ⟨rfl, rfl⟩ := h
        simp only [Function.update_self, Option.some.injEq] at hrt
        exact Or.inr (Or.inr ⟨q, rt0, rfl, ht0, hrt.symm⟩)
      · exact Or.inl (by simpa [update2_ne _ _ h] using hrt)
  | completeRead p c _ =>
    by_cases h : L = p ∧ cid = c
    · obtain ⟨rfl, rfl⟩ := h
      simp [raftSMStep] at hrt
    · exact Or.inl (by simpa [raftSMStep, update2_ne _ _ h] using hrt)

end RaftSMAPI

/-- `projectRaftActions` distributes over `++`. -/
@[simp, scoped grind =] theorem projectRaftActions_append {P ClientId Cmd : Type*}
    (xl yl : List (RaftSMAction P ClientId Cmd)) :
    projectRaftActions (xl ++ yl) = projectRaftActions xl ++ projectRaftActions yl := by
  induction xl with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [projectRaftActions, ih]

/-! ### Projection onto M1 `raftLts`, `lastApplied` bounds, and SMR replay safety -/

section SafetyTheorems

variable {P ClientId State Cmd Output : Type*}
  [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]
  {req : Bool} {spec : SMRSpec State Cmd Output}

/-- Any multi-step execution in `raftSMLtsCore` projects onto a valid execution in M1 `raftLts`. -/
theorem raftSM_mTr_project {s₁ s₂ : RaftSMState P ClientId State Cmd Output}
    {xl : List (RaftSMAction P ClientId Cmd)} :
    (raftSMLtsCore req spec).MTr s₁ xl s₂ → raftLts.MTr s₁.raft (projectRaftActions xl) s₂.raft
  | .refl => LTS.MTr.refl
  | .stepL (μ := .raft _) htr hm =>
    LTS.MTr.stepL ⟨htr.1, rfl⟩ (by simpa [htr.2, raftSMStep_raft_field] using raftSM_mTr_project hm)
  | .stepL (μ := .applyNext _) htr hm | .stepL (μ := .startRead _ _ _) htr hm
  | .stepL (μ := .confirmReadHeartbeat _ _ _) htr hm
  | .stepL (μ := .completeRead _ _ _) htr hm => by
    simpa [projectRaftActions, htr.2, raftSMStep_applyNext_raft, raftSMStep_startRead_raft,
      raftSMStep_confirmReadHeartbeat_raft, raftSMStep_completeRead_raft]
      using raftSM_mTr_project hm

/-- Every reachable `raftSMLtsCore` configuration has a `RaftReachable` underlying `raft` state. -/
theorem raftSM_raft_reachable {s : RaftSMState P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s) : RaftReachable s.raft :=
  hr.elim fun xl hmtr => ⟨projectRaftActions xl, raftSM_mTr_project hmtr⟩
private abbrev RSt (P ClientId State Cmd Output : Type*) := RaftSMState P ClientId State Cmd Output
private abbrev RSMAct (P ClientId Cmd : Type*) := RaftSMAction P ClientId Cmd
private structure RaftSMExecInv (spec : SMRSpec State Cmd Output)
    (s : RSt P ClientId State Cmd Output) : Prop where
  reachable : RaftReachable s.raft
  lastApplied_le : ∀ p, s.lastApplied p ≤ (s.raft.servers p).commitIndex
  exec_eq : ∀ p, (s.smState p, s.sessions p) = (dedupSMRSpec spec).execLog (appliedCmdLog s p)
private lemma raftSMExecInv_step_raft {s : RSt P ClientId State Cmd Output}
    (hinv : RaftSMExecInv spec s) {act : RaftAction P (RaftClientCmd ClientId Cmd)}
    (hen : raftEnabled s.raft act) : RaftSMExecInv spec (raftSMStep spec s (.raft act)) := by
  have hm : raftLts.MTr s.raft [act] (raftStep s.raft act) :=
    LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl
  have hkeep : ∀ p, act ≠ .restart p →
      s.lastApplied p ≤ ((raftStep s.raft act).servers p).commitIndex ∧
      ((raftStep s.raft act).servers p).log.take (s.lastApplied p) =
        (s.raft.servers p).log.take (s.lastApplied p) := fun p hne => by
    rcases Nat.eq_zero_or_pos (s.lastApplied p) with h0 | hpos
    · exact ⟨h0 ▸ Nat.zero_le _, by simp [h0]⟩
    · have hlen := raft_commitIndex_le_log_length hinv.reachable p
      obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hpos (le_trans (hinv.lastApplied_le p) hlen)
      refine ⟨(raft_appliedAt_mono_of_noRestart hinv.reachable hm (by simpa using hne.symm)
        ⟨hpos, hinv.lastApplied_le p, he⟩).2.1, take_eq_iff_logEntry?.mpr fun i hi => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · rfl
      · obtain ⟨ei, hei⟩ := logEntry?_isSome_of_bounds hipos
          (le_trans hi (le_trans (hinv.lastApplied_le p) hlen))
        exact (raft_committed_log_durable hinv.reachable ⟨[act], hm⟩
          ⟨hipos, le_trans hi (hinv.lastApplied_le p), hei⟩).trans hei.symm
  cases act with
  | restart q =>
    refine ⟨by simpa using hinv.reachable.trans ⟨_, hm⟩,
      fun p => (eq_or_ne p q).elim (fun h => h ▸ by simp [raftSMStep]) fun hpq => by
        simpa [raftSMStep, hpq] using (hkeep p (fun h => hpq (RaftAction.restart.inj h).symm)).1,
      fun p => (eq_or_ne p q).elim (fun h => h ▸ by simp [raftSMStep, appliedCmdLog]) fun hpq => by
        simpa [raftSMStep, appliedCmdLog, hpq,
          (hkeep p (fun h => hpq (RaftAction.restart.inj h).symm)).2] using hinv.exec_eq p⟩
  | _ =>
    refine ⟨by simpa using hinv.reachable.trans ⟨_, hm⟩, fun p => (hkeep p nofun).1,
      fun p => by simpa [raftSMStep, appliedCmdLog, (hkeep p nofun).2] using hinv.exec_eq p⟩

private lemma raftSMExecInv_step {s : RSt P ClientId State Cmd Output}
    (hinv : RaftSMExecInv spec s) {act : RSMAct P ClientId Cmd}
    (hen : raftSMEnabledCore req s act) : RaftSMExecInv spec (raftSMStep spec s act) := by
  cases act with
  | raft a => exact raftSMExecInv_step_raft hinv hen
  | applyNext q =>
    have hlt : s.lastApplied q < (s.raft.servers q).log.length :=
      lt_of_lt_of_le hen (raft_commitIndex_le_log_length hinv.reachable q)
    dsimp only [raftSMStep]
    rw [show logEntry? (s.raft.servers q).log (s.lastApplied q + 1) =
        some (s.raft.servers q).log[s.lastApplied q] from List.getElem?_eq_getElem hlt]
    refine ⟨hinv.reachable, fun p => ?_, fun p => ?_⟩
    · rcases eq_or_ne p q with rfl | hpq
      · simpa using Nat.succ_le_of_lt hen
      · simpa [hpq] using hinv.lastApplied_le p
    · rcases eq_or_ne p q with rfl | hpq
      · have hEq := hinv.exec_eq p
        dsimp only [appliedCmdLog] at hEq
        simp only [appliedCmdLog, Function.update_self, List.take_succ_eq_append_getElem hlt,
          List.map_append, List.map_singleton, SMRSpec.execLog_append, SMRSpec.execLogFrom_cons,
          SMRSpec.execLogFrom_nil, dedupSMRSpec_step, ← hEq]
      · simpa [appliedCmdLog, hpq] using hinv.exec_eq p
  | startRead _ _ _ | completeRead _ _ _ =>
    exact ⟨hinv.reachable, hinv.lastApplied_le, hinv.exec_eq⟩
  | confirmReadHeartbeat p _ cid =>
    dsimp only [raftSMStep]
    cases s.readTickets p cid <;> exact ⟨hinv.reachable, hinv.lastApplied_le, hinv.exec_eq⟩

private lemma raftSMExecInv_of_mTr {s₀ s : RSt P ClientId State Cmd Output}
    {xl : List (RSMAct P ClientId Cmd)} :
    (raftSMLtsCore req spec).MTr s₀ xl s → RaftSMExecInv spec s₀ → RaftSMExecInv spec s
  | .refl, h₀ => h₀
  | .stepL htr hm, h₀ => raftSMExecInv_of_mTr hm (htr.2 ▸ raftSMExecInv_step h₀ htr.1)
private lemma raftSMExecInv_of_reachable {s : RSt P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s) : RaftSMExecInv spec s :=
  hr.elim fun _ hm => raftSMExecInv_of_mTr hm ⟨⟨[], LTS.MTr.refl⟩, fun _ => le_refl 0, fun _ => rfl⟩

/-- Every reachable server's explicit `lastApplied` is bounded by its `commitIndex`. -/
theorem raftSM_lastApplied_le_commitIndex {s : RaftSMState P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s) (p : P) :
    s.lastApplied p ≤ (s.raft.servers p).commitIndex :=
  (raftSMExecInv_of_reachable hr).lastApplied_le p
/-- Full `(smState, sessions)` replay equivalence against `dedupSMRSpec spec`. -/
theorem raftSM_state_sessions_eq_execLog {s : RaftSMState P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s) (p : P) :
    (s.smState p, s.sessions p) = (dedupSMRSpec spec).execLog (appliedCmdLog s p) :=
  (raftSMExecInv_of_reachable hr).exec_eq p
/-- **Deterministic State-Machine & Restart-Replay Equivalence**: in every reachable
`raftSMLtsCore` state, `s.smState p = spec.execLog (appliedEffectiveLog s p)`. -/
theorem raftSM_smState_eq_execLog {s : RaftSMState P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s) (p : P) :
    s.smState p = spec.execLog (appliedEffectiveLog s p) :=
  (congrArg Prod.fst (raftSM_state_sessions_eq_execLog hr p)).trans
    (dedupSMRSpec_execLog_fst spec _)

/-- State at step `t` along a finite `raftSMLtsCore` trace `xl` from `raftSMInitState spec`. -/
@[expose] def raftSMTraceState (spec : SMRSpec State Cmd Output)
    (xl : List (RaftSMAction P ClientId Cmd)) (t : Fin (xl.length + 1)) :
    RaftSMState P ClientId State Cmd Output :=
  (xl.take t.val).foldl (raftSMStep spec) (raftSMInitState spec)
private lemma mTr_foldl_eq {s₀ s : RSt P ClientId State Cmd Output}
    {xl : List (RSMAct P ClientId Cmd)} :
    (raftSMLtsCore req spec).MTr s₀ xl s → s = xl.foldl (raftSMStep spec) s₀
  | .refl => rfl
  | .stepL htr hm => (mTr_foldl_eq hm).trans (by rw [List.foldl_cons, htr.2])

private lemma trace_prefix_canReach {s : RSt P ClientId State Cmd Output}
    {xl : List (RSMAct P ClientId Cmd)}
    (hmtr : (raftSMLtsCore req spec).MTr (raftSMInitState spec) xl s)
    (t₁ t₂ : Fin (xl.length + 1)) (hle : t₁.val ≤ t₂.val) :
    (raftSMLtsCore req spec).CanReach (raftSMInitState spec) (raftSMTraceState spec xl t₁) ∧
      (raftSMLtsCore req spec).CanReach (raftSMTraceState spec xl t₁)
        (raftSMTraceState spec xl t₂) := by
  obtain ⟨s₂, hm₂, _⟩ := (List.take_append_drop t₂.val xl ▸ hmtr).split
  obtain ⟨s₁, hm₁, hm₁₂⟩ := (List.take_append_drop t₁.val (xl.take t₂.val) ▸ hm₂).split
  have hs₁ : s₁ = raftSMTraceState spec xl t₁ := by
    simpa [raftSMTraceState, List.take_take, Nat.min_eq_left hle] using mTr_foldl_eq hm₁
  exact ⟨⟨_, hs₁ ▸ hm₁⟩, ⟨_, hs₁ ▸ (mTr_foldl_eq hm₂ : s₂ = raftSMTraceState spec xl t₂) ▸ hm₁₂⟩⟩

/-- Any two reachable servers agree on every common committed log prefix up to `k`. -/
theorem raftSM_commitPrefix_eq {s₁ s₂ : RaftSMState P ClientId State Cmd Output}
    (hr₁ : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s₁)
    (h₁₂ : (raftSMLtsCore req spec).CanReach s₁ s₂) (p q : P) {k : ℕ}
    (hk₁ : k ≤ (s₁.raft.servers p).commitIndex) (hk₂ : k ≤ (s₂.raft.servers q).commitIndex) :
    (s₁.raft.servers p).log.take k = (s₂.raft.servers q).log.take k := by
  have hr₂ : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s₂ :=
    hr₁.elim fun x hx => h₁₂.elim fun y hy => ⟨x ++ y, LTS.MTr.comp _ hx hy⟩
  have hl₁ := le_trans hk₁ (raft_commitIndex_le_log_length (raftSM_raft_reachable hr₁) p)
  have hl₂ := le_trans hk₂ (raft_commitIndex_le_log_length (raftSM_raft_reachable hr₂) q)
  refine List.ext_getElem (by rw [List.length_take, List.length_take,
    Nat.min_eq_left hl₁, Nat.min_eq_left hl₂]) fun i hi₁ _ => ?_
  simp only [List.length_take, Nat.min_eq_left hl₁] at hi₁
  simp only [List.getElem_take]
  exact raft_stateMachineSafety (raftSM_raft_reachable hr₁)
    (h₁₂.elim fun y hy => ⟨projectRaftActions y, raftSM_mTr_project hy⟩)
    ⟨Nat.succ_pos i, by omega, List.getElem?_eq_getElem _⟩
    ⟨Nat.succ_pos i, by omega, List.getElem?_eq_getElem _⟩

private lemma appliedLog_prefixCompat_trace {s : RSt P ClientId State Cmd Output}
    {xl : List (RSMAct P ClientId Cmd)}
    (hmtr : (raftSMLtsCore req spec).MTr (raftSMInitState spec) xl s)
    (t₁ t₂ : Fin (xl.length + 1)) (p₁ p₂ : P) :
    LogPrefixCompat
      (((raftSMTraceState spec xl t₁).raft.servers p₁).log.take
        ((raftSMTraceState spec xl t₁).lastApplied p₁))
      (((raftSMTraceState spec xl t₂).raft.servers p₂).log.take
        ((raftSMTraceState spec xl t₂).lastApplied p₂)) := by
  have htp : ∀ {a b : ℕ} (l : List (LogEntry (RaftClientCmd ClientId Cmd))),
      a ≤ b → l.take a <+: l.take b := fun {a b} l h =>
    ⟨(l.take b).drop a, by simpa [List.take_take, Nat.min_eq_left h]
      using List.take_append_drop a (l.take b)⟩
  have hcompat : ∀ {s₁ s₂ : RSt P ClientId State Cmd Output} (p q : P),
      (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s₁ →
      (raftSMLtsCore req spec).CanReach s₁ s₂ →
      LogPrefixCompat ((s₁.raft.servers p).log.take (s₁.lastApplied p))
        ((s₂.raft.servers q).log.take (s₂.lastApplied q)) := fun {s₁ s₂} p q hr₁ hreach => by
    have hr₂ : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s₂ :=
      hr₁.elim fun x hx => hreach.elim fun y hy => ⟨x ++ y, LTS.MTr.comp _ hx hy⟩
    have h1 := raftSM_lastApplied_le_commitIndex hr₁ p
    have h2 := raftSM_lastApplied_le_commitIndex hr₂ q
    exact (le_total (s₁.lastApplied p) (s₂.lastApplied q)).elim
      (fun h => Or.inl (raftSM_commitPrefix_eq hr₁ hreach p q h1 (le_trans h h2) ▸ htp _ h))
      fun h => Or.inr ((raftSM_commitPrefix_eq hr₁ hreach p q (le_trans h h1) h2).symm ▸ htp _ h)
  exact (le_total t₁.val t₂.val).elim
    (fun hle => (trace_prefix_canReach hmtr t₁ t₂ hle).elim (hcompat p₁ p₂))
    fun hle => ((trace_prefix_canReach hmtr t₂ t₁ hle).elim (hcompat p₂ p₁)).symm

/-- **SMR Log Agreement (`Consensus.SMRLogAgreement`)** on raw applied `RaftClientCmd` logs. -/
theorem raftSM_smrLogAgreement {s : RaftSMState P ClientId State Cmd Output}
    {xl : List (RaftSMAction P ClientId Cmd)}
    (hmtr : (raftSMLtsCore req spec).MTr (raftSMInitState spec) xl s) :
    SMRLogAgreement (∅ : Finset P)
      (fun (t : Fin (xl.length + 1)) p => appliedCmdLog (raftSMTraceState spec xl t) p) :=
  fun t₁ t₂ p₁ _ p₂ _ => (appliedLog_prefixCompat_trace hmtr t₁ t₂ p₁ p₂).imp
    (fun h => h.map LogEntry.cmd) (fun h => h.map LogEntry.cmd)
/-- **SMR Log Agreement (`Consensus.SMRLogAgreement`)** on deduplicated effective `Cmd` logs. -/
theorem raftSM_effectiveLogAgreement {s : RaftSMState P ClientId State Cmd Output}
    {xl : List (RaftSMAction P ClientId Cmd)}
    (hmtr : (raftSMLtsCore req spec).MTr (raftSMInitState spec) xl s) :
    SMRLogAgreement (∅ : Finset P)
      (fun (t : Fin (xl.length + 1)) p => appliedEffectiveLog (raftSMTraceState spec xl t) p) :=
  fun t₁ t₂ p₁ _ p₂ _ =>
    logPrefixCompat_effectiveCmds (appliedLog_prefixCompat_trace hmtr t₁ t₂ p₁ p₂)
/-- **Figure-3 State Machine Safety on Explicit `lastApplied`** ([OngaroOusterhout2014], Fig. 3,
p. 309; via `Consensus.smr_stateMachineSafety`). -/
theorem raftSM_stateMachineSafety {s : RaftSMState P ClientId State Cmd Output}
    {xl : List (RaftSMAction P ClientId Cmd)}
    (hmtr : (raftSMLtsCore req spec).MTr (raftSMInitState spec) xl s)
    {t₁ t₂ : Fin (xl.length + 1)} {p₁ p₂ : P}
    (hlen : (appliedEffectiveLog (raftSMTraceState spec xl t₁) p₁).length ≤
      (appliedEffectiveLog (raftSMTraceState spec xl t₂) p₂).length) :
    (raftSMTraceState spec xl t₁).smState p₁ =
        spec.execLog ((appliedEffectiveLog (raftSMTraceState spec xl t₂) p₂).take
          (appliedEffectiveLog (raftSMTraceState spec xl t₁) p₁).length) ∧
      spec.execOutputs (appliedEffectiveLog (raftSMTraceState spec xl t₁) p₁) =
        spec.execOutputs ((appliedEffectiveLog (raftSMTraceState spec xl t₂) p₂).take
          (appliedEffectiveLog (raftSMTraceState spec xl t₁) p₁).length) := by
  have hsmr := smr_stateMachineSafety spec (raftSM_effectiveLogAgreement hmtr)
    (t₁ := t₁) (t₂ := t₂) (p₁ := p₁) (p₂ := p₂) (Finset.notMem_empty p₁) (Finset.notMem_empty p₂)
    hlen
  exact ⟨(raftSM_smState_eq_execLog (trace_prefix_canReach hmtr t₁ t₁ le_rfl).1 p₁).trans hsmr.1,
    hsmr.2⟩

/-- **Client Retry Idempotence** (extended [OngaroOusterhout2014], §8, p. 13): applying a duplicate
`.clientOp cid seq cmd` (`seq ≤ lastSeq`) advances `lastApplied p` without mutating state. -/
theorem raftSM_dedup_idempotent {s : RaftSMState P ClientId State Cmd Output}
    (hr : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s)
    {p : P} {term : ℕ} {cid : ClientId} {seq lastSeq : ℕ} {cmd : Cmd} {out : Output}
    (hnext : logEntry? (s.raft.servers p).log (s.lastApplied p + 1) =
      some ⟨term, .clientOp cid seq cmd⟩)
    (hsess : s.sessions p cid = some (lastSeq, out)) (hle : seq ≤ lastSeq) :
    let s' := raftSMStep spec s (.applyNext p)
    s'.lastApplied p = s.lastApplied p + 1 ∧ s'.smState p = s.smState p ∧
      s'.sessions p = s.sessions p ∧ appliedEffectiveLog s' p = appliedEffectiveLog s p := by
  intro s'
  have hstep : s'.lastApplied p = s.lastApplied p + 1 ∧
      s'.smState p = s.smState p ∧ s'.sessions p = s.sessions p := by
    dsimp only [s', raftSMStep]
    rw [hnext]
    simp [dedupStep_clientOp_dup spec hsess hle]
  have hseen : seenAfterAux (fun _ => none) (appliedCmdLog s p) cid = some lastSeq :=
    (congrFun (dedupSMRSpec_execLogFrom_eq spec spec.init (fun _ => none)
      (appliedCmdLog s p)).2 cid).symm.trans (congrArg (Option.map Prod.fst)
        ((congrFun (congrArg Prod.snd (raftSM_state_sessions_eq_execLog hr p)) cid).symm.trans
          hsess))
  dsimp only [appliedCmdLog] at hseen
  have hlen : s.lastApplied p < (s.raft.servers p).log.length :=
    Nat.lt_of_succ_le (logEntry?_some_le hnext)
  have hget : (s.raft.servers p).log[s.lastApplied p] = ⟨term, .clientOp cid seq cmd⟩ :=
    Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans (logEntry?_succ .. ▸ hnext))
  refine ⟨hstep.1, hstep.2.1, hstep.2.2, ?_⟩
  simp only [appliedEffectiveLog, effectiveCmds, s', raftSMStep_applyNext_raft, hstep.1,
    List.take_succ_eq_append_getElem hlen, List.map_append, List.map_singleton, hget,
    effectiveCmdsAux_append, effectiveCmdsAux, hseen, hle, ↓reduceIte, List.append_nil]

end SafetyTheorems

/-! ### ReadIndex Freshness Theorem (Atomic Heartbeat Abstraction Soundness) -/

section ReadIndexSoundness

variable {P ClientId State Cmd Output : Type*}
  [Fintype P] [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd]

private abbrev RSh (P ClientId Cmd : Type*) := RaftShadow P (RaftClientCmd ClientId Cmd)
private abbrev RAct (P ClientId Cmd : Type*) := RaftAction P (RaftClientCmd ClientId Cmd)
private abbrev CLBDisj (sh : RSh P ClientId Cmd) (t : ℕ) (L : P) (i : ℕ) : Prop :=
  i ≤ (sh.state.servers L).commitIndex ∨ (∃ t_c k, t_c < t ∧ TermCommitted sh t_c k ∧ i ≤ k) ∨
    (∃ t', t < t' ∧ (sh.elected t').isSome = true)
private structure CommitLeaderBound (sh : RSh P ClientId Cmd) : Prop where
  ae_lc_le : ∀ t L dst pi pt es lc, (sh.state.servers L).role = .leader →
    (sh.state.servers L).currentTerm = t →
    RaftMsg.appendEntries t L dst pi pt es lc ∈ sh.state.msgs →
    lc ≤ (sh.state.servers L).commitIndex
  commit_bound : ∀ t L p i, (sh.state.servers L).role = .leader →
    (sh.state.servers L).currentTerm = t → 1 ≤ i → i ≤ (sh.state.servers p).commitIndex →
    CLBDisj sh t L i
omit [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd] in
private lemma commitLeaderBound_init :
    CommitLeaderBound (P := P) (ClientId := ClientId) (Cmd := Cmd) shadowInit where
  ae_lc_le _ _ _ _ _ _ _ h _ _ := by cases h
  commit_bound _ _ _ _ h _ _ _ := by cases h

private lemma leader_persists_of_elected_step {sh : RSh P ClientId Cmd} (ht : RaftTermInv sh)
    {act : RAct P ClientId Cmd} (hen : raftEnabled sh.state act) {t : ℕ} {L : P}
    (hel : sh.elected t = some L) (hrole' : ((shadowStep sh act).state.servers L).role = .leader)
    (hterm' : ((shadowStep sh act).state.servers L).currentTerm = t) :
    (sh.state.servers L).role = .leader ∧ (sh.state.servers L).currentTerm = t ∧
      (sh.state.servers L).commitIndex ≤ ((shadowStep sh act).state.servers L).commitIndex := by
  have hci_le : (sh.state.servers L).commitIndex ≤
      ((shadowStep sh act).state.servers L).commitIndex := by
    rcases shadowStep_commitIndex_eq_or sh act L with
      hci | ⟨_, rfl, hci⟩ | ⟨_, _, _, _, _, _, rfl, _, _, _, hci, _⟩ | ⟨rfl, _⟩
    · exact le_of_eq hci.symm
    · exact hci.symm ▸ le_of_lt hen.2.1
    · exact hci.symm ▸ le_max_left _ _
    · simp [shadowStep_state, raftStepCore] at hrole'
  rcases shadowStep_role_leader_cases hrole' with
    rfl | ⟨_, rfl, hrl0⟩ | ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hrl0, hct, _, _, _⟩
  · have hnone := becomeLeader_elected_none ht hen
    rw [show (sh.state.servers L).currentTerm = t by
      simpa [shadowStep_state, raftStepCore, ServerState.becomeLeaderStep] using hterm'] at hnone
    cases hnone.symm.trans hel
  · exact ⟨hrl0, by simpa [shadowStep_state, raftStepCore, ServerState.clientRequestStep]
      using hterm', hci_le⟩
  · have hst : (shadowStep sh (.recvAppendEntriesReply L term f succ m)).state.servers L =
        (sh.state.servers L).recvAppendEntriesReplyStep term f succ m := by
      simp [shadowStep_state, raftStepCore]
    dsimp only [ServerState.recvAppendEntriesReplyStep] at hst
    split_ifs at hst
    · cases hst ▸ hrole'
    all_goals exact ⟨hrl0, by simpa [hst] using hterm', hci_le⟩
  · exact ⟨hrl0, hct ▸ hterm', hci_le⟩
private lemma leader_persists_of_elected_mTr {sh₁ sh₂ : RSh P ClientId Cmd}
    {xl : List (RAct P ClientId Cmd)} : shadowLts.MTr sh₁ xl sh₂ → RaftInvariant sh₁ →
    ∀ {t : ℕ} {L : P}, sh₁.elected t = some L → (sh₂.state.servers L).role = .leader →
    (sh₂.state.servers L).currentTerm = t →
    (sh₁.state.servers L).role = .leader ∧ (sh₁.state.servers L).currentTerm = t ∧
      (sh₁.state.servers L).commitIndex ≤ (sh₂.state.servers L).commitIndex
  | .refl, _, _, _, _, hrole₂, hterm₂ => ⟨hrole₂, hterm₂, le_refl _⟩
  | .stepL htr hm, hinv₁, _, _, hel, hrole₂, hterm₂ => by
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨h1, h2, h3⟩ := leader_persists_of_elected_mTr hm
      (raftInvariant_of_mTr (LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl) hinv₁)
      (shadowStep_elected_mono hinv₁.term hen hel) hrole₂ hterm₂
    obtain ⟨h4, h5, h6⟩ := leader_persists_of_elected_step hinv₁.term hen hel h1 h2
    exact ⟨h4, h5, le_trans h6 h3⟩
private lemma commitLeaderBound_ae_step {sh : RSh P ClientId Cmd} (hinv : RaftInvariant sh)
    (hclb : CommitLeaderBound sh) {act : RAct P ClientId Cmd} (hen : raftEnabled sh.state act)
    {t : ℕ} {L dst : P} {pi pt : ℕ} {es : List (LogEntry (RaftClientCmd ClientId Cmd))} {lc : ℕ}
    (hrole' : ((shadowStep sh act).state.servers L).role = .leader)
    (hterm' : ((shadowStep sh act).state.servers L).currentTerm = t)
    (hm : RaftMsg.appendEntries t L dst pi pt es lc ∈ (shadowStep sh act).state.msgs) :
    lc ≤ ((shadowStep sh act).state.servers L).commitIndex := by
  rcases shadowStep_mem_appendEntries hm with hold | ⟨_, rfl, rfl, _, _, _, rfl⟩
  · obtain ⟨hr0, ht0, hci0⟩ := leader_persists_of_elected_step hinv.term hen
      (hinv.log.ae_msg_inv t L dst pi pt es lc hold).1 hrole' hterm'
    exact le_trans (hclb.ae_lc_le t L dst pi pt es lc hr0 ht0 hold) hci0
  · exact (leader_persists_of_elected_step hinv.term hen
      (hinv.term.leader_elected hen.1) hrole' hterm').2.2
private lemma commitLeaderBound_unseen {sh : RSh P ClientId Cmd} (hinv : RaftInvariant sh)
    {act : RAct P ClientId Cmd} (hen : raftEnabled sh.state act) {t i : ℕ} {L p : P}
    (hel0 : sh.elected t = none) (hi1 : 1 ≤ i)
    (hici' : i ≤ ((shadowStep sh act).state.servers p).commitIndex) :
    CLBDisj (shadowStep sh act) t L i := by
  have hinv' := raftInvariant_of_mTr (LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl) hinv
  obtain ⟨t_c, k, _, _, htc', hik, _, _⟩ := hinv'.commit.commit_source p i hi1 hici'
  rcases lt_trichotomy t_c t with hlt | rfl | hgt
  · exact Or.inr (Or.inl ⟨t_c, k, hlt, htc', hik⟩)
  · obtain ⟨_, _, hel_c, _⟩ := htc'
    rcases shadowStep_election_eq sh act t_c with ⟨heq, _⟩ | ⟨q, rfl, _, _, _⟩
    · cases hel0.symm.trans (heq ▸ hel_c)
    · have hci_eq : ((shadowStep sh (.becomeLeader q)).state.servers p).commitIndex =
          (sh.state.servers p).commitIndex := by
        by_cases hpq : p = q <;>
          simp [shadowStep_state, raftStepCore, ServerState.becomeLeaderStep, hpq]
      obtain ⟨t₁, k₁, _, _, htc₁, hik₁, _, _⟩ := hinv.commit.commit_source p i hi1 (hci_eq ▸ hici')
      rcases lt_trichotomy t₁ t_c with h1 | rfl | h1
      · exact Or.inr (Or.inl ⟨t₁, k₁, h1, termCommitted_mono hinv.term hen htc₁, hik₁⟩)
      · exact htc₁.elim fun _ h => h.elim fun _ h => (by cases hel0.symm.trans h.1)
      · exact htc₁.elim fun _ h => h.elim fun _ h =>
          Or.inr (Or.inr ⟨t₁, h1, (shadowStep_elected_mono hinv.term hen h.1).symm ▸ rfl⟩)
  · exact htc'.elim fun _ h => h.elim fun _ h => Or.inr (Or.inr ⟨t_c, hgt, h.1.symm ▸ rfl⟩)
private lemma commitLeaderBound_advance_other {sh : RSh P ClientId Cmd} (hinv : RaftInvariant sh)
    {p L : P} {t k i : ℕ} (hen : raftEnabled sh.state (.advanceCommitIndex p k))
    (hL₀ : sh.elected t = some L) (hpL : p ≠ L) (hici' : i ≤ k) :
    (∃ t_c k_c, t_c < t ∧
        TermCommitted (shadowStep sh (.advanceCommitIndex p k)) t_c k_c ∧ i ≤ k_c) ∨
      (∃ t', t < t' ∧ ((shadowStep sh (.advanceCommitIndex p k)).elected t').isSome = true) := by
  have hne : (sh.state.servers p).currentTerm ≠ t := fun hteq =>
    hpL (Option.some.inj ((hteq ▸ hinv.term.leader_elected hen.1).symm.trans hL₀))
  obtain ⟨_, hel_p, hLp, _⟩ := hinv.term.leader_inv p hen.1
  have htc_p : TermCommitted (shadowStep sh (.advanceCommitIndex p k))
      (sh.state.servers p).currentTerm k :=
    ⟨p, (sh.state.servers p).log, shadowStep_elected_mono hinv.term hen hel_p,
      by simpa [shadowStep] using hLp, Nat.lt_of_le_of_lt (Nat.zero_le _) hen.2.1,
      hen.2.2.1, hen.2.2.2.1 rfl,
      Finset.univ.filter fun u => k ≤ (sh.state.servers p).matchIndex u, hen.2.2.2.2,
      fun u hu => (hinv.commit.matchIndex_inv p u hen.1
          (lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) hen.2.1)
            (Finset.mem_filter.mp hu).2)).imp (·.1)
        fun ⟨m, hm, hmem⟩ =>
          ⟨m, le_trans (Finset.mem_filter.mp hu).2 hm, shadowStep_msgs_sub sh _ hmem⟩⟩
  exact (lt_or_gt_of_ne hne).elim (fun hlt => Or.inl ⟨_, k, hlt, htc_p, hici'⟩) fun hgt =>
    Or.inr ⟨_, hgt, (shadowStep_elected_mono hinv.term hen hel_p).symm ▸ rfl⟩
private lemma commitLeaderBound_step {sh : RSh P ClientId Cmd} (hinv : RaftInvariant sh)
    (hclb : CommitLeaderBound sh) {act : RAct P ClientId Cmd} (hen : raftEnabled sh.state act) :
    CommitLeaderBound (shadowStep sh act) := by
  have hinv' := raftInvariant_of_mTr (LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl) hinv
  have hlift : ∀ {t L i}, CLBDisj sh t L i →
      (sh.state.servers L).commitIndex ≤ ((shadowStep sh act).state.servers L).commitIndex →
      CLBDisj (shadowStep sh act) t L i := fun h hci =>
    h.imp (le_trans · hci) fun h2 => h2.imp
      (fun ⟨t_c, k, hlt, htc, hik⟩ => ⟨t_c, k, hlt, termCommitted_mono hinv.term hen htc, hik⟩)
      fun ⟨t', hlt, hsome⟩ => (Option.isSome_iff_exists.mp hsome).elim fun _ hq =>
        ⟨t', hlt, (shadowStep_elected_mono hinv.term hen hq).symm ▸ rfl⟩
  refine ⟨fun _ _ _ _ _ _ _ => commitLeaderBound_ae_step hinv hclb hen,
    fun t L p i hrole' hterm' hi1 hici' => ?_⟩
  by_cases hel0 : sh.elected t = none
  · exact commitLeaderBound_unseen hinv hen hel0 hi1 hici'
  · obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.mp hel0
    obtain rfl : L₀ = L := Option.some.inj ((shadowStep_elected_mono hinv.term hen hL₀).symm.trans
      (hterm' ▸ hinv'.term.leader_elected hrole'))
    obtain ⟨hr0, ht0, hci0⟩ := leader_persists_of_elected_step hinv.term hen hL₀ hrole' hterm'
    rcases shadowStep_commitIndex_eq_or sh act p with
      hpci | ⟨k, rfl, hpci⟩ | ⟨term, leader, pi, pt, es, lc, rfl, _, _, _, hpci, _⟩ | ⟨rfl, hpci⟩
    · exact hlift (hclb.commit_bound t L₀ p i hr0 ht0 hi1 (hpci ▸ hici')) hci0
    · exact (eq_or_ne p L₀).elim (fun h => h ▸ Or.inl hici') fun hpL =>
        Or.inr (commitLeaderBound_advance_other hinv hen hL₀ hpL (hpci ▸ hici'))
    · rw [hpci] at hici'
      rcases le_or_gt i (sh.state.servers p).commitIndex with hi_old | hi_new
      · exact hlift (hclb.commit_bound t L₀ p i hr0 ht0 hi1 hi_old) hci0
      · have hilc : i ≤ lc := le_trans ((le_max_iff.mp hici').resolve_left (not_le.mpr hi_new))
          (Nat.min_le_left _ _)
        obtain ⟨hel_ae, L_ae, hL_ae, _, _, _⟩ := hinv.log.ae_msg_inv term leader p pi pt es lc hen.2
        rcases lt_trichotomy term t with hlt | rfl | hgt
        · obtain ⟨t_c, k_c, _, htc_le, htc, hik, _, _⟩ :=
            hinv.commit.ae_commit_source term leader p pi pt es lc L_ae hen.2 hL_ae i hi1 hilc
          exact Or.inr (Or.inl ⟨t_c, k_c, lt_of_le_of_lt htc_le hlt,
            termCommitted_mono hinv.term hen htc, hik⟩)
        · obtain rfl : leader = L₀ := Option.some.inj (hel_ae.symm.trans hL₀)
          exact Or.inl (le_trans (le_trans hilc
            (hclb.ae_lc_le term leader p pi pt es lc hr0 ht0 hen.2)) hci0)
        · exact Or.inr (Or.inr
            ⟨term, hgt, (shadowStep_elected_mono hinv.term hen hel_ae).symm ▸ rfl⟩)
    · exact absurd (hpci ▸ hici') (by omega)

private lemma commitLeaderBound_of_mTr {sh₀ sh : RSh P ClientId Cmd}
    {xl : List (RAct P ClientId Cmd)} : shadowLts.MTr sh₀ xl sh → RaftInvariant sh₀ →
    CommitLeaderBound sh₀ → CommitLeaderBound sh
  | .refl, _, hclb => hclb
  | .stepL htr hm, hinv, hclb =>
    commitLeaderBound_of_mTr hm (raftInvariant_of_mTr (LTS.MTr.stepL htr LTS.MTr.refl) hinv)
      (htr.2.symm ▸ commitLeaderBound_step hinv hclb htr.1)
private lemma currentTerm_mono_mTr {sh₁ sh₂ : RSh P ClientId Cmd}
    {xl : List (RAct P ClientId Cmd)} : shadowLts.MTr sh₁ xl sh₂ → ∀ v : P,
    (sh₁.state.servers v).currentTerm ≤ (sh₂.state.servers v).currentTerm
  | .refl, _ => le_refl _
  | .stepL htr hm, v => le_trans (shadowStep_currentTerm_le _ _ v)
      (htr.2 ▸ currentTerm_mono_mTr hm v)
omit [DecidableEq P] [DecidableEq ClientId] [DecidableEq Cmd] in
private lemma readIndex_gt_older_commit {sh : RSh P ClientId Cmd} (hinv : RaftInvariant sh)
    {L : P} {t_c k : ℕ} (hctc : HasCurrentTermCommit (sh.state.servers L))
    (hlt : t_c < (sh.state.servers L).currentTerm) (htc : TermCommitted sh t_c k) :
    k < (sh.state.servers L).commitIndex := by
  obtain ⟨_, L_c, hel_c, hL_c, hk1, hkL, hkt, Q, hQ, hrep⟩ := htc
  have hp := leaderCompleteness_of_inv hinv.term hinv.log hinv.repl hel_c hL_c hk1 hkL hkt hQ hrep
    _ _ hlt (hinv.term.leader_log hctc.1)
  by_contra hle
  have hle' := Nat.le_of_not_gt hle
  obtain ⟨e, he⟩ := logEntry?_isSome_of_bounds hctc.2.1 (le_trans hle' hkL)
  have hte : logTerm (sh.state.servers L).log (sh.state.servers L).commitIndex =
      logTerm L_c (sh.state.servers L).commitIndex := by
    rw [← logTerm_take_of_le hle', hp.2, logTerm_take_of_le hle']
  have := (hinv.log.leader_goodLog t_c L_c hL_c).2 _ e he
  rw [hctc.2.2, logTerm_eq_of_logEntry?_some he] at hte
  omega
private structure FreshTicketSince (req : Bool) (spec : SMRSpec State Cmd Output)
    (s₁ s : RSt P ClientId State Cmd Output) : Prop where
  term_mono : ∀ v, (s₁.raft.servers v).currentTerm ≤ (s.raft.servers v).currentTerm
  fresh : ∀ L cid rt, s.readTickets L cid = some rt →
    (∀ rt₁, s₁.readTickets L cid = some rt₁ → rt₁.reqId ≠ rt.reqId) →
    (∀ q ∈ rt.acks, (s₁.raft.servers q).currentTerm ≤ rt.term) ∧
      ∃ s_open, (raftSMLtsCore req spec).CanReach s₁ s_open ∧
        HasCurrentTermCommit (s_open.raft.servers L) ∧
        (s_open.raft.servers L).currentTerm = rt.term ∧
        (s_open.raft.servers L).commitIndex = rt.readIndex
private lemma freshTicketSince_step {req : Bool} {spec : SMRSpec State Cmd Output}
    {s₁ s : RSt P ClientId State Cmd Output} (hr : (raftSMLtsCore req spec).CanReach s₁ s)
    (hft : FreshTicketSince req spec s₁ s) {act : RSMAct P ClientId Cmd}
    (hen : raftSMEnabledCore req s act) : FreshTicketSince req spec s₁ (raftSMStep spec s act) := by
  refine ⟨fun v => by
    have hsim := mTr_sim_shadow (raftSM_mTr_project (req := req) (spec := spec)
      (LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl)) { shadowInit with state := s.raft }
      Finset.Subset.rfl rfl
    exact le_trans (hft.term_mono v) (hsim.servers_eq.symm ▸ currentTerm_mono_mTr hsim.mtr v),
    fun L cid rt hrt hnew => ?_⟩
  rcases raftSMStep_readTickets_some spec s hrt with h0 | ⟨_, rfl, rfl⟩ | ⟨q, rt0, rfl, h0, rfl⟩
  · exact hft.fresh L cid rt h0 hnew
  · exact ⟨fun q hq => (Finset.mem_singleton.mp hq).symm ▸ hft.term_mono L, s, hr, hen, rfl, rfl⟩
  · obtain ⟨hacks, hopen⟩ := hft.fresh L cid rt0 h0 hnew
    simp only [raftSMEnabledCore, h0] at hen
    exact ⟨fun u hu => (Finset.mem_insert.mp hu).elim
      (fun heq => heq.symm ▸ le_trans (hft.term_mono q) hen.2.2) (hacks u), hopen⟩
private lemma freshTicketSince_of_mTr_aux {req : Bool} {spec : SMRSpec State Cmd Output}
    {s₁ s s₂ : RSt P ClientId State Cmd Output} {xl : List (RSMAct P ClientId Cmd)} :
    (raftSMLtsCore req spec).MTr s xl s₂ → (raftSMLtsCore req spec).CanReach s₁ s →
    FreshTicketSince req spec s₁ s → FreshTicketSince req spec s₁ s₂
  | .refl, _, hft => hft
  | .stepL htr hm, ⟨yl, hyl⟩, hft =>
    freshTicketSince_of_mTr_aux hm
      ⟨yl ++ [_], LTS.MTr.comp _ hyl (LTS.MTr.stepL htr LTS.MTr.refl)⟩
      (htr.2 ▸ freshTicketSince_step ⟨yl, hyl⟩ hft htr.1)

/-- **ReadIndex Freshness Theorem** (under the atomic cross-server heartbeat abstraction of
extended [OngaroOusterhout2014], §8, p. 13): if `s₁` is reachable and along `s₁ ⟶* s₂` leader `L`
holds a fresh majority-confirmed ReadIndex ticket `rt`, then
`(s₁.raft.servers p).commitIndex ≤ rt.readIndex` for every server `p`. -/
theorem raftSM_readIndex_ge_prior_commit {req : Bool} {spec : SMRSpec State Cmd Output}
    {s₁ s₂ : RaftSMState P ClientId State Cmd Output}
    (hr₁ : (raftSMLtsCore req spec).CanReach (raftSMInitState spec) s₁)
    (h₁₂ : (raftSMLtsCore req spec).CanReach s₁ s₂)
    (p : P) {L : P} {cid : ClientId} {rt : ReadTicket P}
    (hfresh : ∀ rt₁, s₁.readTickets L cid = some rt₁ → rt₁.reqId ≠ rt.reqId)
    (hrt : s₂.readTickets L cid = some rt) (hmaj : Fintype.card P < 2 * rt.acks.card) :
    (s₁.raft.servers p).commitIndex ≤ rt.readIndex := by
  rcases Nat.eq_zero_or_pos (s₁.raft.servers p).commitIndex with h0 | hi1
  · exact h0 ▸ Nat.zero_le _
  obtain ⟨xl₁, hm₁⟩ := hr₁
  obtain ⟨xl₂, hm₂⟩ := h₁₂
  obtain ⟨hacks, s_open, ⟨xl_o, hm_o⟩, hctc_o, hterm_o, hri_o⟩ :=
    (freshTicketSince_of_mTr_aux hm₂ ⟨[], LTS.MTr.refl⟩
      ⟨fun _ => le_refl _, fun _ _ r hr hn => absurd rfl (hn r hr)⟩).fresh L cid rt hrt hfresh
  let sh₁ := (projectRaftActions xl₁).foldl shadowStep shadowInit
  have hsim1 := mTr_sim_shadow (raftSM_mTr_project hm₁) shadowInit Finset.Subset.rfl rfl
  have hinv1 := raftInvariant_of_mTr hsim1.mtr raftInvariant_init
  have hclb1 := commitLeaderBound_of_mTr hsim1.mtr raftInvariant_init commitLeaderBound_init
  have hsim2 := mTr_sim_shadow (raftSM_mTr_project hm_o) sh₁ hsim1.msgs_sub hsim1.servers_eq
  have hinv2 := raftInvariant_of_mTr hsim2.mtr hinv1
  obtain ⟨_, hel_mono, _, htc_mono⟩ := shadow_mTr_mono hsim2.mtr hinv1
  have hno_higher : ∀ t', rt.term < t' → sh₁.elected t' = none := fun t' hlt => by
    by_contra hne
    obtain ⟨p', hp'⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨_, _, _, hQ', hv'⟩ := hinv1.term.elected_inv t' p' hp'
    obtain ⟨v, hv⟩ := majority_inter_nonempty hQ' hmaj
    have hv1 : t' ≤ (s₁.raft.servers v).currentTerm :=
      hsim1.servers_eq.symm ▸ hinv1.term.votedIn_term_le (hv' v (Finset.mem_inter.mp hv).1)
    have := hacks v (Finset.mem_inter.mp hv).2
    omega
  rw [← hri_o]
  let sh₂ := (projectRaftActions xl_o).foldl shadowStep sh₁
  have hctc : HasCurrentTermCommit (sh₂.state.servers L) := hsim2.servers_eq ▸ hctc_o
  have hlt_older : ∀ {t_c k}, t_c < rt.term → TermCommitted sh₁ t_c k →
      (s₁.raft.servers p).commitIndex ≤ k →
      (s₁.raft.servers p).commitIndex ≤ (s_open.raft.servers L).commitIndex :=
    fun {t_c k} hlt htc hik => by
      have hklt := readIndex_gt_older_commit hinv2 hctc
        (by simpa [← hsim2.servers_eq, hterm_o] using hlt) (htc_mono t_c k htc)
      rw [← hsim2.servers_eq] at hklt
      omega
  have hci1 : (s₁.raft.servers p).commitIndex ≤ (sh₁.state.servers p).commitIndex := by
    rw [hsim1.servers_eq]
  by_cases hel0 : sh₁.elected rt.term = none
  · obtain ⟨t_c, k, _, _, htc, hik, _, _⟩ := hinv1.commit.commit_source p _ hi1 hci1
    rcases lt_trichotomy t_c rt.term with hlt | heq | hgt
    · exact hlt_older hlt htc hik
    · exact htc.elim fun _ h => h.elim fun _ h => (by cases hel0.symm.trans (heq ▸ h.1))
    · exact htc.elim fun _ h => h.elim fun _ h => (by cases (hno_higher t_c hgt).symm.trans h.1)
  · obtain ⟨L₀, hL₀⟩ := Option.ne_none_iff_exists'.mp hel0
    have hL_eq : L₀ = L := Option.some.inj ((hel_mono _ _ hL₀).symm.trans
      (by simpa [← hsim2.servers_eq, hterm_o] using hinv2.term.leader_elected hctc.1))
    obtain ⟨hr1, ht1, hci12⟩ := leader_persists_of_elected_mTr hsim2.mtr hinv1 hL₀
      (hL_eq.symm ▸ hctc.1) (by rw [hL_eq, ← hsim2.servers_eq, hterm_o])
    rcases hclb1.commit_bound rt.term L₀ p _ hr1 ht1 hi1 hci1 with
      h1 | ⟨t_c, k, hlt, htc, hik⟩ | ⟨t', hlt, hsome⟩
    · exact le_trans h1 (hL_eq ▸ hsim2.servers_eq ▸ hci12)
    · exact hlt_older hlt htc hik
    · exact (Option.isSome_iff_exists.mp hsome).elim fun _ hp' =>
        (by cases (hno_higher t' hlt).symm.trans hp')

end ReadIndexSoundness

end Cslib.Distributed.Raft
