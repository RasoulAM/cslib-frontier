/-
Copyright (c) 2027 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM.Unmerged

/-!
# Ordered Adds and growing ratchet trees

Apply the public keys of validated Add proposals in proposal order ([RFC9420] §§7.7,
12.1.1 and 12.3). Positions count levels from the leaves. An extension keeps each old
coordinate and all old keys, adding a blank root and a blank right subtree when full.
The returned assignments index the Welcome messages and determine which leaves must
be excluded from the ordinary ciphertexts of this commit.

## Main definitions

* `reserve` selects the leftmost vacancy, growing the tree if full.
* `applyAdds` installs the keys and returns the assignments at the final height.

## Main results

* `reserve_height` characterizes when a tree grows.
* `applyAdds_valid` proves ordering, key preservation and member consistency.

## References

* [RFC9420] §§7.7, 12.1.1 and 12.3.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.TreeKEM

variable {h H K : ℕ} {PK SK CT Secret : Type}

/-- Retain a leaf at the same horizontal position when growing the tree to the right. -/
@[expose] def LeafIndex.extend (x : LeafIndex h) (le : h ≤ H) : LeafIndex H :=
  ⟨x.val, x.isLt.trans_le (Nat.pow_le_pow_right (by decide) le)⟩

/-- Map a node into the old left subtree, preserving level and offset. -/
@[expose] def NodePos.extend (p : NodePos h) (le : h ≤ H) : NodePos H :=
  ⟨p.level, p.offset, p.level_le.trans le,
    p.offset_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right le _))⟩

/-- Preserve all old nodes and leave all other positions blank, including the new roots. -/
@[expose] def PublicRatchetTree.extend (t : PublicRatchetTree h PK) (le : h ≤ H) :
    PublicRatchetTree H PK :=
  ⟨fun p => if hp : p.level ≤ h ∧ p.offset < 2 ^ (h - p.level) then
    let n := t.node ⟨p.level, p.offset, hp.1, hp.2⟩
    ⟨n.publicKey, n.unmergedLeaves.map (·.extend le)⟩
  else PublicTreeNode.blank⟩

/-- Extension preserves the entire node, including the order of its unmerged leaves. -/
@[simp] theorem PublicRatchetTree.extend_node (t : PublicRatchetTree h PK) (le : h ≤ H)
    (p : NodePos h) :
    (t.extend le).node (p.extend le) =
      ⟨(t.node p).publicKey, (t.node p).unmergedLeaves.map (·.extend le)⟩ := by
  simp [PublicRatchetTree.extend, NodePos.extend, p.level_le, p.offset_lt]

private theorem extend_cases (t : PublicRatchetTree h PK) (le : h ≤ H) (p : NodePos H) :
    (t.extend le).node p = PublicTreeNode.blank ∨ ∃ q, p = NodePos.extend q le := by
  by_cases hp : p.level ≤ h ∧ p.offset < 2 ^ (h - p.level)
  · exact .inr ⟨⟨p.level, p.offset, hp.1, hp.2⟩, rfl⟩
  · exact .inl (dite_eq_right hp)

private theorem extend_leaf (t : PublicRatchetTree h PK) (le : h ≤ H) (x : LeafIndex h) :
    ((t.extend le).node (leafPos (x.extend le))).publicKey = (t.node (leafPos x)).publicKey :=
  congrArg PublicTreeNode.publicKey (t.extend_node le (leafPos x))

/-- The extension neither adds unmerged entries nor changes the ancestry of old entries. -/
theorem ValidUnmerged.extend {t : PublicRatchetTree h PK} (ht : ValidUnmerged t) (le : h ≤ H) :
    ValidUnmerged (t.extend le) := by
  constructor
  · intro p
    rcases extend_cases t le p with hb | ⟨q, rfl⟩
    · simp [hb, PublicTreeNode.blank]
    · rw [PublicRatchetTree.extend_node, List.pairwise_map]
      exact ht.sorted q
  · intro p x hm
    rcases extend_cases t le p with hb | ⟨q, rfl⟩
    · simp [hb, PublicTreeNode.blank] at hm
    rw [PublicRatchetTree.extend_node] at hm ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl, hn, ha, hx⟩ := ht.active q y hy
    exact ⟨hl, hn, ha, by rwa [PublicTreeNode.isBlank, extend_leaf]⟩
  · intro p x hm q hq hpq hqx hn
    rcases extend_cases t le p with hb | ⟨r, rfl⟩
    · simp [hb, PublicTreeNode.blank] at hm
    rcases extend_cases t le q with hb | ⟨s, rfl⟩
    · simp [hb] at hn
    rw [PublicRatchetTree.extend_node] at hm hn ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨y, ht.between r y hy s hq hpq hqx hn, rfl⟩

/-- Retain the old decryption keys. No key is available above the old root. -/
@[expose] def MemberPrivateState.extend (v : MemberPrivateState h SK) (le : h ≤ H) :
    MemberPrivateState H SK :=
  ⟨v.leaf.extend le, fun k _ => if hk : k ≤ h then v.directSecret k hk else none⟩

private theorem extend_trans (v : MemberPrivateState h SK) (le : h ≤ H) (le' : H ≤ K) :
    (v.extend le).extend le' = v.extend (le.trans le') := by
  unfold MemberPrivateState.extend
  congr 1
  funext k hk
  by_cases hk0 : k ≤ h
  · simp [hk0, hk0.trans le]
  · simp [hk0]

private theorem extend_new (S : TreeKEMScheme PK SK CT Secret) (x : LeafIndex h)
    (le : h ≤ H) (s : Secret) :
    (applyAddNewPrivate S x s).extend le = applyAddNewPrivate S (x.extend le) s := by
  unfold MemberPrivateState.extend applyAddNewPrivate
  congr 1
  funext k hk
  cases k <;> simp

variable {S : TreeKEMScheme PK SK CT Secret} {t : PublicRatchetTree h PK}

private theorem extend_inv {v : MemberPrivateState h SK} (hv : MemberInvariant S t v)
    (le : h ≤ H) : MemberInvariant S (t.extend le) (v.extend le) := by
  refine ⟨fun k hk pk hpk hm => ?_⟩
  by_cases kh : k ≤ h
  · let p := directNode v.leaf k kh
    change ((t.extend le).node (p.extend le)).publicKey = some pk at hpk
    change k = 0 ∨ v.leaf.extend le ∉ ((t.extend le).node (p.extend le)).unmergedLeaves at hm
    rw [PublicRatchetTree.extend_node] at hpk hm
    obtain ⟨ns, s, hns, hs⟩ := hv.directKeyConsistent k kh pk hpk
      (hm.imp_right fun h hx => h (List.mem_map_of_mem hx))
    exact ⟨ns, s, by simp [MemberPrivateState.extend, kh, hns], hs⟩
  · simp [PublicRatchetTree.extend, kh, PublicTreeNode.blank] at hpk

/-- A vacancy selected before insertion, at the same height or in the new right subtree. -/
structure Vacancy (t : PublicRatchetTree h PK) where
  /-- Height after reserving the slot. -/
  height : ℕ
  /-- Extension embeds every old member. -/
  le : h ≤ height
  /-- Selected position. -/
  leaf : LeafIndex height
  /-- It can be filled without overwriting an old leaf. -/
  blank : ((t.extend le).node (leafPos leaf)).isBlank = true
  /-- No lower-indexed leaf is blank. -/
  first : ∀ x : LeafIndex height, x.val < leaf.val →
    ((t.extend le).node (leafPos x)).isBlank = false

/-- Search from the left. A full tree grows by one level and assigns the first new leaf. -/
@[expose] def reserve (t : PublicRatchetTree h PK) : Vacancy t :=
  match hf : Fin.find? (fun i : Fin (2 ^ h) => (t.node (leafPos ⟨i.val, i.isLt⟩)).isBlank) with
  | some i =>
    ⟨h, le_rfl, ⟨i.val, i.isLt⟩, by
      exact (congrArg Option.isNone (extend_leaf t le_rfl ⟨i.val, i.isLt⟩)).trans
        (Fin.eq_true_of_find?_eq_some hf), by
      intro x hx
      exact (congrArg Option.isNone (extend_leaf t le_rfl x)).trans
        ((Fin.find?_eq_some_iff.mp hf).2 ⟨x.val, x.isLt⟩ hx)⟩
  | none =>
    ⟨h + 1, Nat.le_succ h, ⟨2 ^ h, by
      rw [pow_succ]
      have := Nat.two_pow_pos h
      omega⟩, by simp [PublicRatchetTree.extend], by
      intro x hx
      let y : LeafIndex h := ⟨x.val, hx⟩
      exact (congrArg Option.isNone (extend_leaf t (Nat.le_succ h) y)).trans
        (Fin.find?_eq_none_iff.mp hf ⟨x.val, hx⟩)⟩

/-- The tree grows precisely on exhaustion of the old leaves. -/
theorem reserve_height (t : PublicRatchetTree h PK) :
    (reserve t).height = h + 1 ↔ ∀ x, (t.node (leafPos x)).isBlank = false := by
  unfold reserve
  split
  next i hf =>
    have ht := Fin.eq_true_of_find?_eq_some hf
    exact iff_of_false (by simp) fun ha => Bool.false_ne_true
      ((ha ⟨i.val, i.isLt⟩).symm.trans ht)
  next hf =>
    exact iff_of_true rfl fun x => Fin.find?_eq_none_iff.mp hf ⟨x.val, x.isLt⟩

/-- Public assignment of an Add proposal to a leaf at the final height. -/
structure Assignment (h : ℕ) (PK : Type) where
  /-- Index to use for this KeyPackage. -/
  leaf : LeafIndex h
  /-- Leaf public key supplied by the proposal. -/
  key : PK

/-- Result of applying all Adds, before constructing the UpdatePath. -/
structure AddBatch (h : ℕ) (PK : Type) where
  /-- Final height. -/
  height : ℕ
  /-- Existing leaves have the same indices at this height. -/
  le : h ≤ height
  /-- Public tree with all new leaves installed. -/
  tree : PublicRatchetTree height PK
  /-- Added leaves in proposal order. -/
  added : List (Assignment height PK)

/-- Fill a reserved leaf. The vacancy witness rules out a failed insertion. -/
@[expose] def Vacancy.fill (v : Vacancy t) (pk : PK) : PublicRatchetTree v.height PK :=
  (applyAddPublic (t.extend v.le) v.leaf pk).getD (t.extend v.le)

private theorem Vacancy.fill_eq (v : Vacancy t) (pk : PK) :
    applyAddPublic (t.extend v.le) v.leaf pk = some (v.fill pk) := by
  simp [fill, applyAddPublic, v.blank]

/-- Install the proposals from left to right, enlarging the tree between Adds as needed. -/
@[expose] def applyAdds {h : ℕ} (t : PublicRatchetTree h PK) : List PK → AddBatch h PK
  | [] => ⟨h, le_rfl, t, []⟩
  | pk :: pks =>
    let v := reserve t
    let b := applyAdds (v.fill pk) pks
    ⟨b.height, v.le.trans b.le, b.tree, ⟨v.leaf.extend b.le, pk⟩ :: b.added⟩

/-- Public assignments and member-key consistency after a batch, before the path update. -/
structure AddBatch.Valid (t : PublicRatchetTree h PK) (keys : List PK) (b : AddBatch h PK) :
    Prop where
  /-- One assignment per proposal in the original order. -/
  proposals : b.added.map Assignment.key = keys
  /-- Successive assigned indices strictly increase. -/
  sorted : b.added.Pairwise (fun a c => a.leaf.val < c.leaf.val)
  /-- Every previously populated node retains its public key. -/
  retained : ∀ p pk, (t.node p).publicKey = some pk →
    (b.tree.node (p.extend b.le)).publicKey = some pk
  /-- Added members occupy distinct positions from all old active members. -/
  fresh : ∀ x, (t.node (leafPos x)).isBlank = false → ∀ a ∈ b.added, x.val ≠ a.leaf.val
  /-- Each assigned leaf carries its proposed public key. -/
  installed : ∀ a ∈ b.added, (b.tree.node (leafPos a.leaf)).publicKey = some a.key
  /-- The stored unmerged lists remain well formed. -/
  unmerged : ValidUnmerged t → ValidUnmerged b.tree
  /-- Existing members need no new private keys. -/
  existing : ∀ {SK CT Secret : Type} {S : TreeKEMScheme PK SK CT Secret}
    {v : MemberPrivateState h SK}, (t.node (leafPos v.leaf)).isBlank = false →
    MemberInvariant S t v → MemberInvariant S b.tree (v.extend b.le)
  /-- New members only need their leaf keys before this commit's path update. -/
  joining : ∀ {SK CT Secret : Type} {S : TreeKEMScheme PK SK CT Secret}
    (a : Assignment b.height PK), a ∈ b.added → ∀ s, (S.deriveKeyPair s).1 = a.key →
    MemberInvariant S b.tree (applyAddNewPrivate S a.leaf s)

private theorem Vacancy.different (v : Vacancy t) {x : LeafIndex h}
    (hx : (t.node (leafPos x)).isBlank = false) : x.extend v.le ≠ v.leaf := by
  intro he
  have hb := v.blank
  rw [← he, PublicTreeNode.isBlank, extend_leaf] at hb
  exact Bool.false_ne_true (hx.symm.trans hb)

private theorem Vacancy.retain (v : Vacancy t) (pk : PK) {p : NodePos h} {k : PK}
    (hk : (t.node p).publicKey = some k) :
    ((v.fill pk).node (p.extend v.le)).publicKey = some k := by
  have hn : p.extend v.le ≠ leafPos v.leaf := by
    intro he
    have hb := v.blank
    simp [← he, PublicTreeNode.isBlank, hk] at hb
  simp [applyAddPublic_key (v.fill_eq pk), hn, hk]

private theorem Vacancy.active (v : Vacancy t) (pk : PK) {x : LeafIndex h}
    (hx : (t.node (leafPos x)).isBlank = false) :
    ((v.fill pk).node (leafPos (x.extend v.le))).isBlank = false := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (by simpa [PublicTreeNode.isBlank] using hx :
    (t.node (leafPos x)).publicKey.isSome = true)
  exact congrArg Option.isNone (v.retain pk hk)

private theorem Vacancy.before (v : Vacancy t) (pk : PK) {keys : List PK}
    {b : AddBatch v.height PK} (hb : b.Valid (v.fill pk) keys)
    (a : Assignment b.height PK) (ha : a ∈ b.added) : v.leaf.val < a.leaf.val := by
  by_contra! hle
  let x : LeafIndex v.height := ⟨a.leaf.val, hle.trans_lt v.leaf.isLt⟩
  refine hb.fresh x ?_ a ha rfl
  rw [PublicTreeNode.isBlank, applyAddPublic_key (v.fill_eq pk)]
  split
  · rfl
  next hne =>
    exact v.first x (lt_of_le_of_ne hle fun he => hne (congrArg leafPos (LeafIndex.ext he)))

private theorem Vacancy.valid_prepend (v : Vacancy t) (pk : PK) {keys : List PK}
    {b : AddBatch v.height PK} (hb : b.Valid (v.fill pk) keys) :
    AddBatch.Valid t (pk :: keys)
      ⟨b.height, v.le.trans b.le, b.tree, ⟨v.leaf.extend b.le, pk⟩ :: b.added⟩ := by
  have hx : ((v.fill pk).node (leafPos v.leaf)).publicKey = some pk := by
    simp [applyAddPublic_key (v.fill_eq pk)]
  have ha : ((v.fill pk).node (leafPos v.leaf)).isBlank = false := by
    simp [PublicTreeNode.isBlank, hx]
  constructor
  · simp [hb.proposals]
  · exact List.pairwise_cons.mpr ⟨v.before pk hb, hb.sorted⟩
  · exact fun p k hk => hb.retained _ _ (v.retain pk hk)
  · intro x hact a hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact fun e => v.different hact (LeafIndex.ext e)
    · exact hb.fresh _ (v.active pk hact) _ h
  · intro a hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact hb.retained _ _ hx
    · exact hb.installed _ h
  · exact fun ht => hb.unmerged ((ht.extend v.le).add (v.fill_eq pk))
  · intro _ _ _ _ w hact hi
    change MemberInvariant _ b.tree (w.extend (v.le.trans b.le))
    rw [← extend_trans w v.le b.le]
    exact hb.existing (v.active pk hact)
      (memberInvariant_applyAddExisting (extend_inv hi v.le) (v.different hact) pk (v.fill_eq pk))
  · intro _ _ _ S a hm s hs
    rcases List.mem_cons.mp hm with rfl | h
    · change MemberInvariant S b.tree (applyAddNewPrivate S (v.leaf.extend b.le) s)
      rw [← extend_new]
      exact hb.existing ha (memberInvariant_applyAddNew v.leaf s (by
        rw [hs]
        exact v.fill_eq pk))
    · exact hb.joining _ h s hs

/-- Ordered Adds are total and preserve both public and per-member consistency, including
when several extensions occur in the same commit. -/
theorem applyAdds_valid (t : PublicRatchetTree h PK) (keys : List PK) :
    (applyAdds t keys).Valid t keys := by
  induction keys generalizing h with
  | nil =>
    rw [applyAdds]
    refine ⟨rfl, .nil, fun _ _ h => h, by simp, by simp, id, ?_, by simp⟩
    intro _ _ _ S v _ hv
    have he : v.extend le_rfl = v := by
      unfold MemberPrivateState.extend
      congr 1
      funext k hk
      exact dite_eq_left hk
    simpa only [he] using hv
  | cons pk keys ih =>
    rw [applyAdds]
    exact (reserve t).valid_prepend pk (ih _)

-- Two holes, with an earlier unmerged leaf already recorded at the root.
-- The new entry belongs before it. The populated root keeps its old key.
private example :
    let t : PublicRatchetTree 2 ℕ := ⟨fun p =>
      if p.level = 0 then
        if p.offset = 0 ∨ p.offset = 2 then ⟨some p.offset, []⟩ else PublicTreeNode.blank
      else if p.level = 2 then ⟨some 17, [⟨2, by decide⟩]⟩ else PublicTreeNode.blank⟩
    let b := applyAdds t [8]
    let root := b.tree.node (rootPos b.height)
    b.height = 2 ∧ b.added.map (·.leaf.val) = [1] ∧ root.publicKey = some 17 ∧
      root.unmergedLeaves.map LeafIndex.val = [1, 2] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  change List.map LeafIndex.val (List.orderedInsert (fun a b : LeafIndex 2 => a.val ≤ b.val)
    ⟨1, by decide⟩ [⟨2, by decide⟩]) = [1, 2]
  rw [List.orderedInsert_cons]
  decide

-- A batch crossing two capacity boundaries, with a final insertion into a vacancy.
private example :
    let t : PublicRatchetTree 0 ℕ := ⟨fun _ => ⟨some 7, []⟩⟩
    let b := applyAdds t [2, 4, 8]
    b.height = 2 ∧ b.added.map (·.leaf.val) = [1, 2, 3] ∧
      b.added.map Assignment.key = [2, 4, 8] ∧
      (b.tree.node (leafPos ((⟨0, by decide⟩ : LeafIndex 0).extend b.le))).publicKey =
        some 7 := by decide

end Cslib.Crypto.Protocols.Messaging.TreeKEM
