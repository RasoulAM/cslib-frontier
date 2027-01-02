/-
Copyright (c) 2027 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM.Add

/-!
# TreeKEM paths in a Commit containing Adds

## Main definitions

* `UpdateSeeds` separates the sender's leaf input from the first retained parent's input.
* `AddBatch.recipients` removes new leaf positions from the ciphertext destinations,
  after computing the filtered path on the entire enlarged tree.

## Main results

* `UpdateSeeds.shared` derives the same key at every shared level from the lowest
  common ancestor, including paths that skip blank levels.
* `AddBatch.Valid.process` recovers the commit secret for every other old active member.

## References

* [RFC9420] §§4.1.2, 7.4–7.6 and 12.4.1. This is a functional model. The abstract
  key-pair derivation includes the node-secret step. The commit uses one further path step.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.TreeKEM

open Cslib.Probability

variable {h : ℕ} {PK SK CT Secret : Type}

/-- Independent inputs for a path-bearing Commit. Neither input is stored in the next state. -/
structure UpdateSeeds (Secret : Type) where
  /-- Input to the fresh leaf key generator. -/
  leaf : Secret
  /-- Secret at the first retained parent, numbered zero by RFC 9420 §7.4. -/
  first : Secret

namespace UpdateSeeds

variable (f : UpdateSeeds Secret) (S : TreeKEMScheme PK SK CT Secret)
  (t : PublicRatchetTree h PK) (x : LeafIndex h)

/-- Input to key derivation at a retained level. A skipped level uses no path step. -/
@[expose] def atLevel (j : ℕ) : Secret :=
  if j = 0 then f.leaf else pathSecretAt S f.first (pathRank (pathMask t x) j - 1)

/-- Install only keys for the sender's leaf and the retained parents. -/
@[expose] def update (cts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)) :
    UpdatePath h PK CT :=
  ⟨x, fun j _ => if pathMask t x j then some (S.deriveKeyPair (f.atLevel S t x j)).1
    else none, cts⟩

/-- Sender erases path secrets and keeps just the corresponding decryption keys. -/
@[expose] def senderPrivate : MemberPrivateState h SK :=
  ⟨x, fun j _ => if pathMask t x j then some ⟨(S.deriveKeyPair (f.atLevel S t x j)).2⟩
    else none⟩

/-- Every stored key agrees with the updated public tree. -/
theorem senderInvariant (cts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)) :
    MemberInvariant S (applyUpdatePathPublic t (f.update S t x cts)) (f.senderPrivate S t x) := by
  refine ⟨fun j hj pk hpk _ => ?_⟩
  change ((applyUpdatePathPublic t (f.update S t x cts)).node
    (directNode (f.update S t x cts).sender j hj)).publicKey = some pk at hpk
  rw [applyUpdatePathPublic_directNode] at hpk
  simp only [update, senderPrivate] at hpk ⊢
  split_ifs at hpk ⊢
  exact ⟨_, f.atLevel S t x j, rfl, Prod.ext (Option.some.inj hpk).symm rfl⟩

variable {t x} {y : LeafIndex h}

/-- The first shared node survives filtering before removing the new members' targets. -/
theorem retained (hne : x ≠ y) (ha : (t.node (leafPos y)).isBlank = false) :
    pathMask t x (lcaLevel x y + 1) = true := by
  obtain ⟨q, hq, _⟩ := sharedParent_mem hne ha
  have hn := List.ne_nil_of_mem hq
  simp [pathMask, lcaLevel_lt hne, hn]

/-- From the first shared parent, rank differences yield the sender's exact secrets. -/
theorem shared (hne : x ≠ y) (ha : (t.node (leafPos y)).isBlank = false)
    {j : ℕ} (hj : lcaLevel x y < j) :
    sharedSecretAt S (pathMask t x) (lcaLevel x y) j
      (f.atLevel S t x (lcaLevel x y + 1)) = f.atLevel S t x j := by
  have hpos : 0 < pathRank (pathMask t x) (lcaLevel x y + 1) := by
    rw [pathRank, ite_eq_left (retained hne ha)]
    omega
  have hle : pathRank (pathMask t x) (lcaLevel x y + 1) ≤ pathRank (pathMask t x) j :=
    pathRank_mono (pathMask t x) hj
  rw [atLevel, ite_eq_right (by omega), atLevel, ite_eq_right (by omega),
    sharedSecretAt, iterate_derivePathSecret_pathSecretAt]
  congr 1
  omega

/-- Sender keys pass the receiver's full path-shape and shared-key check. -/
theorem check [DecidableEq PK] (hne : x ≠ y) (ha : (t.node (leafPos y)).isBlank = false)
    (cts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)) :
    checkSharedPathPublicKeys S (f.update S t x cts).pathPublicKeys (pathMask t x)
      (lcaLevel x y)
      (f.atLevel S t x (lcaLevel x y + 1)) = true := by
  rw [checkSharedPathPublicKeys, List.all_eq_true]
  intro j _
  dsimp only [update]
  by_cases hj : lcaLevel x y < j.val
  · simp [hj, f.shared S hne ha hj]
  · cases e : pathMask t x j.val <;> simp [hj]

end UpdateSeeds

/-- In a path-bearing MLS Add commit the commit secret is the next path secret
([RFC9420] §12.4.1), even for a scheme with a separate finalizer for single-seed updates. -/
@[expose] def TreeKEMScheme.forAdd (S : TreeKEMScheme PK SK CT Secret) :
    TreeKEMScheme PK SK CT Secret :=
  { S with deriveCommitSecret := S.derivePathSecret }

namespace AddBatch

variable (b : AddBatch h PK) (x : LeafIndex h)

/-- Ordinary ciphertexts omit this Commit's new members but keep earlier unmerged members.
The relative order of the remaining entries is unchanged. -/
@[expose] def recipients (k : ℕ) (hk : k < b.height) : List (NodePos b.height) :=
  (resolution b.tree (copathNode (x.extend b.le) k hk)).filter fun p =>
    decide (p ∉ b.added.map fun a => leafPos a.leaf)

/-- Encrypt at every retained parent using the complete post-Add path for the secret schedule. -/
@[expose] def encrypt (S : TreeKEMScheme PK SK CT Secret) (f : UpdateSeeds Secret) :
    ProbComp ((k : ℕ) → k < b.height → List (EncryptedNodeSecret b.height CT)) :=
  encryptLevels S b.tree (f.atLevel S b.tree (x.extend b.le)) (b.recipients x) b.height le_rfl

variable {b x} {S : TreeKEMScheme PK SK CT Secret} {t : PublicRatchetTree h PK}
  {keys : List PK} {f : UpdateSeeds Secret}
  {cts : (k : ℕ) → k < b.height → List (EncryptedNodeSecret b.height CT)}

/-- The supported ciphertext vectors have exactly the filtered target positions. -/
theorem encrypt_spec (hc : cts ∈ (ProbComp.eval (b.encrypt x S f)).support)
    (k : ℕ) (hk : k < b.height) :
    (∀ e ∈ cts k hk, ∃ pk, (b.tree.node e.targetPos).publicKey = some pk ∧
      e.ciphertext ∈ (ProbComp.eval
        (S.encryptPathSecret pk (f.atLevel S b.tree (x.extend b.le) (k + 1)))).support) ∧
    (cts k hk).map EncryptedNodeSecret.targetPos = b.recipients x k hk :=
  encryptLevels_spec (S := S) (f.atLevel S b.tree (x.extend b.le)) (b.recipients x)
    (fun _ _ _ hq => (mem_resolution_spec b.tree (List.mem_filter.mp hq).1).1)
    b.height le_rfl cts hc k hk

/-- The extension and all insertions keep existing members active. -/
theorem Valid.active (hb : b.Valid t keys) (hx : (t.node (leafPos x)).isBlank = false) :
    (b.tree.node (leafPos (x.extend b.le))).isBlank = false := by
  cases he : (t.node (leafPos x)).publicKey with
  | none => simp [PublicTreeNode.isBlank, he] at hx
  | some pk => exact congrArg Option.isNone (hb.retained _ pk he)

private theorem Valid.cover (hb : b.Valid t keys) {y : LeafIndex h}
    (hy : (t.node (leafPos y)).isBlank = false) {k : ℕ} {hk : k < b.height}
    {q : NodePos b.height} (hq : q ∈ resolution b.tree (copathNode (x.extend b.le) k hk))
    (hcov : coversLeaf b.tree q (y.extend b.le)) :
    q ∈ b.recipients x k hk := by
  refine List.mem_filter.mpr ⟨hq, decide_eq_true ?_⟩
  intro hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact hb.fresh y hy a ha (by simpa [leafPos, LeafIndex.extend] using hcov.1.2)

/-- Any active existing non-sender can process the path with its old local keys.
The scheme's commit derivation is specialized to the next path step (RFC 9420 §12.4.1). -/
theorem Valid.process [DecidableEq PK] (hb : b.Valid t keys) (hS : S.Correct)
    {v : MemberPrivateState h SK} (hne : x ≠ v.leaf)
    (hx : (t.node (leafPos x)).isBlank = false)
    (ha : (t.node (leafPos v.leaf)).isBlank = false)
    (hi : MemberInvariant S t v)
    (hc : cts ∈ (ProbComp.eval (b.encrypt x S f)).support) :
    let sender := x.extend b.le
    let upd := f.update S b.tree sender cts
    ∃ w, treeKEMProcessCommit S.forAdd ⟨b.tree, v.extend b.le⟩ upd =
      some (⟨applyUpdatePathPublic b.tree upd, w⟩,
        S.derivePathSecret (f.atLevel S b.tree sender b.height)) ∧
      w.leaf = v.leaf.extend b.le ∧ MemberInvariant S (applyUpdatePathPublic b.tree upd) w := by
  let sender := x.extend b.le
  let other := v.leaf.extend b.le
  have hdiff : sender ≠ other := fun he =>
    hne (LeafIndex.ext (congrArg (@LeafIndex.val b.height) he))
  have hk := lcaLevel_lt hdiff
  obtain ⟨hall, htarget⟩ := encrypt_spec hc _ hk
  have hinv : MemberInvariant S.forAdd b.tree (v.extend b.le) :=
    ⟨(hb.existing ha hi).directKeyConsistent⟩
  have hp := treeKEMProcessCommit_of_coverage (S := S.forAdd) hS
    (st := ⟨b.tree, v.extend b.le⟩)
    (upd := f.update S b.tree sender cts) hdiff (hb.active hx) (hb.active ha) hinv hall
    (fun q hq hcov => htarget.symm ▸ hb.cover ha hq hcov)
    (f.check S hdiff (hb.active ha) cts)
  have he := treeKEM_processCommit_preserves_invariant hinv hp
  dsimp only [UpdateSeeds.update, MemberPrivateState.extend] at hp
  have hroot : sharedSecretAt S.forAdd (pathMask b.tree sender) (lcaLevel sender other)
      b.height (f.atLevel S b.tree sender (lcaLevel sender other + 1)) =
      f.atLevel S b.tree sender b.height := f.shared S hdiff (hb.active ha) hk
  rw [hroot] at hp
  exact ⟨_, hp, rfl, ⟨he.directKeyConsistent⟩⟩

end AddBatch

end Cslib.Crypto.Protocols.Messaging.TreeKEM
