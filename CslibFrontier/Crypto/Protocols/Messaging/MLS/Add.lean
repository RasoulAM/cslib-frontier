/-
Copyright (c) 2027 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.MLS
public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM.AddPath
import CslibFrontier.Tactic.SuppCases

/-!
# MLS epochs with path-bearing Add commits

## Main definitions

* `AddConfig.commitAdds` applies a nonempty ordered list of validated Add keys, draws two
  independent inputs and makes a single Commit and a decrypted Welcome per new member.
* `AddConfig.processAddCommit` replays the Adds at an existing member before path decryption.
* `AddConfig.processWelcome` uses the recipient's own KeyPackage secret and the decrypted
  data. It requires no old group state or ordinary UpdatePath ciphertext.

## Main results

* `AddConfig.commitAdds_agreement` gives the same tree, context and derived keys to the
  sender, the other existing members and every newcomer, with consistent private keys.

## References

* [RFC9420] §§7.4–7.7, 8, 12.1.1, 12.3, 12.4.1–12.4.3.1. This functional model starts
  with validated proposals and decrypted group information. It abstracts the hashes,
  key schedule, encryption and confirmation function. It omits wire formats, KeyPackage
  and signature validation, parent hashes, PSKs, Welcome encryption, delivery and the
  optional pathless branch. No authenticity or secrecy property is asserted.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.MLS

open Cslib.Crypto.Protocols.Messaging.TreeKEM Cslib.Probability

/-- Components of an MLS Add epoch. The transcript digest includes the ordered proposal
keys as well as the UpdatePath. Tree and transcript hashing work at any height. -/
structure AddConfig (PK SK CT Secret GroupId TreeHash TranscriptHash Tag : Type) where
  /-- Tree encryption and key derivation. -/
  scheme : TreeKEMScheme PK SK CT Secret
  /-- The five modeled epoch secrets, without PSKs. -/
  schedule : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)
  /-- Public tree digest. -/
  hashTree : {h : ℕ} → PublicRatchetTree h PK → TreeHash
  /-- Advance the confirmed transcript with these proposals and this path. -/
  hashTranscript : {h : ℕ} → List PK → TranscriptHash → UpdatePath h PK CT → TranscriptHash
  /-- Tag on the confirmed transcript with the derived confirmation key. -/
  confirm : Secret → TranscriptHash → Tag

/-- Decrypted fields for one recipient, including the public tree from GroupInfo or a
separate delivery. The leaf index denotes the matched KeyPackage. -/
structure Welcome (h : ℕ) (PK Secret GroupId TreeHash TranscriptHash Tag : Type) where
  /-- The committer's leaf. -/
  signer : LeafIndex h
  /-- Recipient's assigned leaf. -/
  recipient : LeafIndex h
  /-- Tree after the Add batch and the single path update. -/
  tree : PublicRatchetTree h PK
  /-- New group context. -/
  context : GroupContext GroupId TreeHash TranscriptHash
  /-- Confirmation tag carried in GroupInfo. -/
  confirmation : Tag
  /-- Secret from which a newcomer runs the second part of the key schedule. -/
  joinerSecret : Secret
  /-- Secret of the first shared parent, always present here because the path is present. -/
  pathSecret : Secret

/-- Broadcast data for existing members, in addition to the public proposal list. -/
structure AddCommit (h : ℕ) (PK CT GroupId TreeHash TranscriptHash Tag : Type) where
  /-- Public path and ordinary ciphertexts. -/
  path : UpdatePath h PK CT
  /-- Context to check against local computation. -/
  context : GroupContext GroupId TreeHash TranscriptHash
  /-- Confirmation tag on the new transcript. -/
  confirmation : Tag

/-- Separate local, broadcast and per-recipient outputs. Only `commit` is public. -/
structure AddOutput (h : ℕ) (PK SK CT Secret GroupId TreeHash TranscriptHash Tag : Type) where
  /-- Updated committer, with the path secrets erased. -/
  sender : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash
  /-- Message for old members. -/
  commit : AddCommit h PK CT GroupId TreeHash TranscriptHash Tag
  /-- Per-recipient data to protect and deliver separately. -/
  welcomes : List (Welcome h PK Secret GroupId TreeHash TranscriptHash Tag)

variable {h : ℕ} {PK SK CT Secret GroupId TreeHash TranscriptHash Tag : Type}

/-- What a member shares with the committer after processing, and which local keys
it must hold. The member need not share the sender's private ratchet state. -/
structure EpochAgreement (S : TreeKEMScheme PK SK CT Secret) (x : LeafIndex h)
    (sender member : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash) : Prop where
  /-- Member retains its own leaf. -/
  owner : member.memberState.priv.leaf = x
  /-- Equal resulting public trees. -/
  tree : member.memberState.tree = sender.memberState.tree
  /-- Equal contexts, including the new epoch and both digests. -/
  context : member.context = sender.context
  /-- Equal next init secrets. -/
  init : member.initSecret = sender.initSecret
  /-- Equal current application secrets. -/
  application : member.currentAppSecret = sender.currentAppSecret
  /-- Equal confirmation keys. -/
  confirmation : member.currentConfirmationKey = sender.currentConfirmationKey
  /-- All required local private keys agree with the resulting tree. -/
  invariant : MemberInvariant S member.memberState.tree member.memberState.priv

namespace AddConfig

variable (P : AddConfig PK SK CT Secret GroupId TreeHash TranscriptHash Tag)

private def finish (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (keys : List PK) (b : AddBatch h PK) (f : UpdateSeeds Secret)
    (cts : (k : ℕ) → k < b.height → List (EncryptedNodeSecret b.height CT)) :
    AddOutput b.height PK SK CT Secret GroupId TreeHash TranscriptHash Tag :=
  let x := st.memberState.priv.leaf.extend b.le
  let upd := f.update P.scheme b.tree x cts
  let tree := applyUpdatePathPublic b.tree upd
  let ctx : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨st.context.groupId, st.context.epoch + 1, P.hashTree tree,
      P.hashTranscript keys st.context.confirmedTranscriptHash upd⟩
  let root := f.atLevel P.scheme b.tree x b.height
  let sec := P.schedule.deriveEpoch st.initSecret (P.scheme.derivePathSecret root) ctx
  let tag := P.confirm sec.confirmationKey ctx.confirmedTranscriptHash
  ⟨⟨⟨tree, f.senderPrivate P.scheme b.tree x⟩, ctx, sec.nextInitSecret, sec.applicationSecret,
    sec.confirmationKey⟩, ⟨upd, ctx, tag⟩, b.added.map fun a =>
      ⟨x, a.leaf, tree, ctx, tag, sec.joinerSecret,
        f.atLevel P.scheme b.tree x (lcaLevel x a.leaf + 1)⟩⟩

/-- Create one path-bearing Commit for the whole batch. Reject an empty batch, a blank
sender, or a sender without its leaf key. The two draws are separate computations. -/
def commitAdds (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (keys : List PK) (sampleLeaf samplePath : ProbComp Secret) :
    ProbComp (Option (AddOutput (applyAdds st.memberState.tree keys).height
      PK SK CT Secret GroupId TreeHash TranscriptHash Tag)) :=
  if keys.isEmpty || (st.memberState.tree.node (leafPos st.memberState.priv.leaf)).isBlank ||
      (st.memberState.priv.directSecret 0 (Nat.zero_le h)).isNone then pure none
  else do
    let b := applyAdds st.memberState.tree keys
    let f : UpdateSeeds Secret := ⟨← sampleLeaf, ← samplePath⟩
    let cts ← b.encrypt st.memberState.priv.leaf P.scheme f
    return some (P.finish st keys b f cts)

private def prepare (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (b : AddBatch h PK) :
    MLSMemberState b.height PK SK Secret GroupId TreeHash TranscriptHash :=
  ⟨⟨b.tree, st.memberState.priv.extend b.le⟩, st.context,
    st.initSecret, st.currentAppSecret, st.currentConfirmationKey⟩

variable [DecidableEq PK] [DecidableEq TreeHash] [DecidableEq Tag]

/-- Replay the ordered proposals, then use the existing member's ordinary path decryption
and context check. Reject a mismatched confirmation tag. -/
def processAddCommit [DecidableEq GroupId] [DecidableEq TranscriptHash]
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (keys : List PK) (msg : AddCommit (applyAdds st.memberState.tree keys).height
      PK CT GroupId TreeHash TranscriptHash Tag) :
    Option (MLSMemberState (applyAdds st.memberState.tree keys).height
      PK SK Secret GroupId TreeHash TranscriptHash) := do
  if keys.isEmpty || (st.memberState.tree.node (leafPos st.memberState.priv.leaf)).isBlank then
    none
  else
    let next ← mlsProcessCommit P.scheme.forAdd P.schedule P.hashTree (P.hashTranscript keys)
      (prepare st (applyAdds st.memberState.tree keys)) msg.path msg.context
    if P.confirm next.currentConfirmationKey next.context.confirmedTranscriptHash =
      msg.confirmation then some next else none

private def receivedMask (tree : PublicRatchetTree h PK) (x : LeafIndex h) (j : ℕ) : Bool :=
  if hj : j ≤ h then (tree.node (directNode x j hj)).publicKey.isSome else true

/-- A newcomer checks its own leaf, the tree hash, the first shared parent, every
derivable public key, and the confirmation tag. No previous init secret is an input. -/
def processWelcome (s : Secret) (w : Welcome h PK Secret GroupId TreeHash TranscriptHash Tag) :
    Option (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash) :=
  let k := lcaLevel w.signer w.recipient
  let keep := receivedMask w.tree w.signer
  let own := applyAddNewPrivate P.scheme w.recipient s
  let sec := P.schedule.fromJoiner w.joinerSecret w.context
  if w.signer ≠ w.recipient ∧
      (w.tree.node (leafPos w.recipient)).publicKey = some (P.scheme.deriveKeyPair s).1 ∧
      P.hashTree w.tree = w.context.treeHash ∧ keep 0 = true ∧ keep (k + 1) = true ∧
      checkSharedPathPublicKeys P.scheme
        (fun j hj => (w.tree.node (directNode w.signer j hj)).publicKey)
        keep k w.pathSecret = true ∧
      P.confirm sec.confirmationKey w.context.confirmedTranscriptHash = w.confirmation then
    some ⟨⟨w.tree, applyUpdateReceiverPrivate P.scheme own keep k w.pathSecret⟩,
      w.context, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
  else none

omit [DecidableEq PK] in
private theorem receivedMask_eq (S : TreeKEMScheme PK SK CT Secret) (t : PublicRatchetTree h PK)
    (x : LeafIndex h) (f : UpdateSeeds Secret)
    (cts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)) :
    receivedMask (applyUpdatePathPublic t (f.update S t x cts)) x = pathMask t x := by
  funext j
  unfold receivedMask
  split
  next hj =>
    change ((applyUpdatePathPublic t (f.update S t x cts)).node
      (directNode (f.update S t x cts).sender j hj)).publicKey.isSome = _
    rw [applyUpdatePathPublic_directNode]
    cases he : pathMask t x j <;> simp [UpdateSeeds.update, he]
  next hj =>
    cases j with
    | zero => omega
    | succ k => simp [pathMask, show ¬ k < h by omega]


private theorem welcome_recovers (t : PublicRatchetTree h PK) (x y : LeafIndex h)
    (f : UpdateSeeds Secret) (cts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT))
    (s joiner : Secret) (ctx : GroupContext GroupId TreeHash TranscriptHash)
    (hne : x ≠ y) (hy : (t.node (leafPos y)).publicKey = some (P.scheme.deriveKeyPair s).1)
    (hh : P.hashTree (applyUpdatePathPublic t (f.update P.scheme t x cts)) = ctx.treeHash)
    (hi : MemberInvariant P.scheme t (applyAddNewPrivate P.scheme y s)) :
    let upd := f.update P.scheme t x cts
    let tree := applyUpdatePathPublic t upd
    let sec := P.schedule.fromJoiner joiner ctx
    let tag := P.confirm sec.confirmationKey ctx.confirmedTranscriptHash
    let shared := f.atLevel P.scheme t x (lcaLevel x y + 1)
    let w : Welcome h PK Secret GroupId TreeHash TranscriptHash Tag :=
      ⟨x, y, tree, ctx, tag, joiner, shared⟩
    ∃ v, P.processWelcome s w = some
      ⟨⟨tree, v⟩, ctx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩ ∧
      v.leaf = y ∧ MemberInvariant P.scheme tree v := by
  let upd := f.update P.scheme t x cts
  have ha : (t.node (leafPos y)).isBlank = false := by simp [PublicTreeNode.isBlank, hy]
  have hcheck := f.check P.scheme hne ha cts
  have hnew := memberInvariant_checkedPath (st := ⟨t, applyAddNewPrivate P.scheme y s⟩)
    (upd := upd) hi hne hcheck
  have hleaf : ((applyUpdatePathPublic t upd).node (leafPos y)).publicKey =
      some (P.scheme.deriveKeyPair s).1 := by
    have hn : leafPos y ≠ directNode upd.sender (leafPos y).level (leafPos y).level_le :=
      fun he => hne (LeafIndex.ext (by
        simpa [upd, UpdateSeeds.update] using (congrArg NodePos.offset he).symm))
    simpa only [applyUpdatePathPublic, ite_eq_right hn] using hy
  have hkeys : (fun j hj => ((applyUpdatePathPublic t upd).node
      (directNode x j hj)).publicKey) = upd.pathPublicKeys := by
    funext j hj
    exact congrArg PublicTreeNode.publicKey (applyUpdatePathPublic_directNode t upd j hj)
  refine ⟨_, ?_, rfl, hnew⟩
  dsimp only [processWelcome]
  rw [receivedMask_eq, hkeys]
  exact ite_eq_left ⟨hne, hleaf, hh, rfl, UpdateSeeds.retained hne ha, hcheck, rfl⟩

variable {st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
  {keys : List PK} {b : AddBatch h PK}
  {f : UpdateSeeds Secret}
  {cts : (k : ℕ) → k < b.height → List (EncryptedNodeSecret b.height CT)}

private theorem newcomer (hb : b.Valid st.memberState.tree keys)
    (hx : (st.memberState.tree.node (leafPos st.memberState.priv.leaf)).isBlank = false)
    (a : Assignment b.height PK) (ha : a ∈ b.added) (s : Secret)
    (hs : (P.scheme.deriveKeyPair s).1 = a.key) :
    let out := P.finish st keys b f cts
    ∃ w ∈ out.welcomes, w.recipient = a.leaf ∧
      ∃ next, P.processWelcome s w = some next ∧
        EpochAgreement P.scheme a.leaf out.sender next := by
  let x := st.memberState.priv.leaf.extend b.le
  let out := P.finish st keys b f cts
  let sec := P.schedule.deriveEpoch st.initSecret
    (P.scheme.derivePathSecret (f.atLevel P.scheme b.tree x b.height)) out.sender.context
  have hne : x ≠ a.leaf := fun he => hb.fresh _ hx a ha (congrArg LeafIndex.val he)
  obtain ⟨v, hproc, hown, hinv⟩ := P.welcome_recovers b.tree x a.leaf f cts s
    sec.joinerSecret out.sender.context hne (by rw [hs]; exact hb.installed a ha)
    rfl (hb.joining a ha s hs)
  exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl, _, hproc,
    ⟨hown, rfl, rfl, rfl, rfl, rfl, hinv⟩⟩

variable [DecidableEq GroupId] [DecidableEq TranscriptHash]

private theorem existing (hS : P.scheme.Correct)
    (hneKeys : keys.isEmpty = false)
    (hx : (st.memberState.tree.node (leafPos st.memberState.priv.leaf)).isBlank = false)
    (v : MemberPrivateState h SK) (hne : st.memberState.priv.leaf ≠ v.leaf)
    (ha : (st.memberState.tree.node (leafPos v.leaf)).isBlank = false)
    (hi : MemberInvariant P.scheme st.memberState.tree v)
    {cts : (k : ℕ) → k < (applyAdds st.memberState.tree keys).height →
      List (EncryptedNodeSecret (applyAdds st.memberState.tree keys).height CT)}
    (hc : cts ∈ (ProbComp.eval
      ((applyAdds st.memberState.tree keys).encrypt st.memberState.priv.leaf P.scheme f)).support) :
    let batch := applyAdds st.memberState.tree keys
    let out := P.finish st keys batch f cts
    let member := { st with memberState := ⟨st.memberState.tree, v⟩ }
    ∃ next, P.processAddCommit member keys out.commit = some next ∧
      EpochAgreement P.scheme (v.leaf.extend batch.le) out.sender next := by
  obtain ⟨w, hp, hw, hwi⟩ := (applyAdds_valid st.memberState.tree keys).process hS
    hne hx ha hi hc
  let batch := applyAdds st.memberState.tree keys
  let out := P.finish st keys batch f cts
  refine ⟨{ out.sender with memberState := ⟨out.sender.memberState.tree, w⟩ }, ?_,
    ⟨hw, rfl, rfl, rfl, rfl, rfl, hwi⟩⟩
  simp only [processAddCommit, hneKeys, ha, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    prepare, mlsProcessCommit, finish, hp, Option.bind_eq_bind, Option.bind_some, out, batch]


/-- Every execution by an active keyed sender on a nonempty Add batch succeeds.
The old members start with the same public tree, context and epoch secrets, and each
uses only its own private tree keys. Each new member starts with its matching leaf
secret and its own decrypted Welcome. All reach the sender's new epoch. -/
theorem commitAdds_agreement (hS : P.scheme.Correct)
    (ht : ValidUnmerged st.memberState.tree)
    (hx : (st.memberState.tree.node (leafPos st.memberState.priv.leaf)).isBlank = false)
    (hk : (st.memberState.priv.directSecret 0 (Nat.zero_le h)).isSome = true)
    (hne : keys ≠ []) (sampleLeaf samplePath : ProbComp Secret)
    {result : Option (AddOutput (applyAdds st.memberState.tree keys).height
      PK SK CT Secret GroupId TreeHash TranscriptHash Tag)}
    (hr : result ∈ (ProbComp.eval (P.commitAdds st keys sampleLeaf samplePath)).support) :
    let batch := applyAdds st.memberState.tree keys
    ∃ out, result = some out ∧
      out.sender.context.epoch = st.context.epoch + 1 ∧
      ValidUnmerged out.sender.memberState.tree ∧
      MemberInvariant P.scheme out.sender.memberState.tree out.sender.memberState.priv ∧
      out.welcomes.map Welcome.recipient = batch.added.map Assignment.leaf ∧
      (∀ k hk, (out.commit.path.copathCiphertexts k hk).map EncryptedNodeSecret.targetPos =
        batch.recipients st.memberState.priv.leaf k hk) ∧
      (∀ v : MemberPrivateState h SK, st.memberState.priv.leaf ≠ v.leaf →
        (st.memberState.tree.node (leafPos v.leaf)).isBlank = false →
        MemberInvariant P.scheme st.memberState.tree v →
        let member := { st with memberState := ⟨st.memberState.tree, v⟩ }
        ∃ next, P.processAddCommit member keys out.commit = some next ∧
          EpochAgreement P.scheme (v.leaf.extend batch.le) out.sender next) ∧
      (∀ a ∈ batch.added, ∀ s, (P.scheme.deriveKeyPair s).1 = a.key →
        ∃ w ∈ out.welcomes, w.recipient = a.leaf ∧
          ∃ next, P.processWelcome s w = some next ∧
            EpochAgreement P.scheme a.leaf out.sender next) := by
  have hn : keys.isEmpty = false := by simp [hne]
  have hns : (st.memberState.priv.directSecret 0 (Nat.zero_le h)).isNone = false := by
    simpa using hk
  simp only [commitAdds, hn, hx, hns, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hr
  supp_cases hr with ⟨l, _, p, _, cts, hc, rfl⟩
  let f : UpdateSeeds Secret := ⟨l, p⟩
  have hb := applyAdds_valid st.memberState.tree keys
  exact ⟨_, rfl, rfl, (hb.unmerged ht).update _, f.senderInvariant P.scheme _ _ cts,
    by simp [finish, Function.comp_def], fun k hk => (AddBatch.encrypt_spec hc k hk).2,
    fun v hv ha hi => P.existing hS hn hx v hv ha hi hc,
    fun a ha s hs => P.newcomer (f := f) (cts := cts) hb hx a ha s hs⟩

/-! ### Boundary cases -/

-- Arithmetic components make changes to either independent input and to the
-- confirmation key visible. These functions are only for evaluating the transitions.
private def exampleConfig : AddConfig ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ where
  scheme := ⟨Nat.succ, fun s => (s, s), (· + 10), fun k s => pure (k + s),
    fun k c => some (c - k)⟩
  schedule := ⟨fun i c ctx => i + c + ctx.epoch, fun j ctx => j + ctx.treeHash,
    (· + 1), (· + 2), (· + 3)⟩
  hashTree := fun t => (t.node (rootPos _)).publicKey.getD 0
  hashTranscript := fun keys prev upd => prev + keys.sum + upd.sender.val
  confirm := (· + ·)

private example : exampleConfig.scheme.Correct := by
  intro k s c hc
  simp only [exampleConfig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hc
  simp [exampleConfig, hc]

private def singletonState : MLSMemberState 0 ℕ ℕ ℕ ℕ ℕ ℕ :=
  ⟨⟨⟨fun _ => ⟨some 7, []⟩⟩, applyAddNewPrivate exampleConfig.scheme ⟨0, by decide⟩ 7⟩,
    ⟨2, 0, 7, 5⟩, 3, 5, 6⟩

private def twoMembers : AddOutput 1 ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ :=
  exampleConfig.finish singletonState [11] (applyAdds singletonState.memberState.tree [11])
    ⟨29, 53⟩ (fun _ _ => [])

-- Execution of the actual sender, including empty encryption to the new sibling.
private example :
    exampleConfig.commitAdds singletonState [11] (pure 29) (pure 53) = pure (some twoMembers) := by
  rfl

private def invitation : Welcome 1 ℕ ℕ ℕ ℕ ℕ ℕ :=
  twoMembers.welcomes[0]'(by decide)

-- The new sibling keeps the path nonempty but receives no ordinary ciphertext.
-- The two seeds appear at different levels. The Welcome starts at the shared parent.
private example :
    let b := applyAdds singletonState.memberState.tree [11]
    b.recipients singletonState.memberState.priv.leaf 0 (by decide) = [] ∧
      twoMembers.commit.path.pathPublicKeys 0 (by decide) = some 29 ∧
      twoMembers.commit.path.pathPublicKeys 1 (by decide) = some 53 ∧
      invitation.pathSecret = 53 ∧ invitation.joinerSecret = 58 ∧
      (exampleConfig.processWelcome 11 invitation).map (·.initSecret) = some 114 ∧
      (exampleConfig.processWelcome 11 invitation).map (·.currentAppSecret) = some 112 := by
  decide

-- A bad path secret, joiner secret, leaf key or tree hash causes rejection.
private example :
    (exampleConfig.processWelcome 11 { invitation with pathSecret := 54 }).isNone ∧
      (exampleConfig.processWelcome 11 { invitation with joinerSecret := 59 }).isNone ∧
      (exampleConfig.processWelcome 12 invitation).isNone ∧
      (exampleConfig.processWelcome 11
        { invitation with context := { invitation.context with treeHash := 0 } }).isNone := by
  decide

-- A second commit adds two members to the pair. Member 1 alone decrypts the
-- first parent's secret. The new leaves receive the next step through Welcome.
private def fourMembers : AddOutput 2 ℕ ℕ ℕ ℕ ℕ ℕ ℕ ℕ :=
  exampleConfig.finish twoMembers.sender [13, 17]
    (applyAdds twoMembers.sender.memberState.tree [13, 17]) ⟨31, 47⟩
    (fun k _ => if k < 1 then [⟨leafPos ⟨1, by decide⟩, 58⟩] else [])

private example : exampleConfig.commitAdds twoMembers.sender [13, 17] (pure 31) (pure 47) =
    pure (some fourMembers) := by
  rfl

private def joined : MLSMemberState 1 ℕ ℕ ℕ ℕ ℕ ℕ :=
  (exampleConfig.processWelcome 11 invitation).get (by decide)

private example :
    let receiver := exampleConfig.processAddCommit joined [13, 17] fourMembers.commit
    let newMember := fourMembers.welcomes.head?.bind (exampleConfig.processWelcome 13)
    fourMembers.welcomes.map (·.pathSecret) = [48, 48] ∧
      receiver.map (·.currentAppSecret) = some fourMembers.sender.currentAppSecret ∧
      newMember.map (·.currentAppSecret) = some fourMembers.sender.currentAppSecret := by
  decide

end AddConfig

end Cslib.Crypto.Protocols.Messaging.MLS
