/-
Copyright (c) 2027 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM

/-!
# Unmerged leaves in a fixed-height ratchet tree

[RFC9420] §§7.1, 12.1.1 and 12.4.3.1 require an increasing list of active descendants,
also recorded at every populated intermediate parent. These proofs concern the unmerged
lists. They do not address parent hashes, key uniqueness or dynamic tree resizing.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.TreeKEM

variable {h : ℕ} {PK CT : Type} {t u : PublicRatchetTree h PK}

/-- Unmerged-leaf conditions on the stored lists, before resolution filters malformed inputs. -/
structure ValidUnmerged (t : PublicRatchetTree h PK) : Prop where
  /-- Entries are strictly increasing, hence distinct. -/
  sorted : ∀ p, (t.node p).unmergedLeaves.Pairwise (fun a b => a.val < b.val)
  /-- Only populated parents list leaves, and each listed leaf is an active descendant. -/
  active : ∀ p ℓ, ℓ ∈ (t.node p).unmergedLeaves →
    0 < p.level ∧ (t.node p).isBlank = false ∧ isAncestor p (leafPos ℓ) ∧
      (t.node (leafPos ℓ)).isBlank = false
  /-- The leaf is also unmerged at each populated intermediate parent. -/
  between : ∀ p ℓ, ℓ ∈ (t.node p).unmergedLeaves → ∀ q, 0 < q.level →
    isAncestor p q → isAncestor q (leafPos ℓ) → (t.node q).isBlank = false →
    ℓ ∈ (t.node q).unmergedLeaves

/-- All trees without unmerged leaves satisfy the list conditions. -/
theorem validUnmerged_of_empty (ht : ∀ p, (t.node p).unmergedLeaves = []) : ValidUnmerged t :=
  ⟨fun p => by simp [ht], fun p ℓ hm => by simp [ht] at hm, fun p ℓ hm => by simp [ht] at hm⟩

/-- On a well-formed populated node, the resolution is exactly the stored list with the
parent first (RFC 9420 §4.1.1). The defensive filters remove nothing. -/
theorem ValidUnmerged.resolution_eq (ht : ValidUnmerged t) {p : NodePos h}
    (hp : (t.node p).isBlank = false) :
    resolution t p = p :: (t.node p).unmergedLeaves.map leafPos := by
  rw [resolution_of_isBlank_false _ hp, populatedResolution]
  congr 2
  apply List.filter_eq_self.mpr
  intro ℓ hm
  obtain ⟨hl, _, ha, hn⟩ := ht.active p ℓ hm
  exact decide_eq_true ⟨hl, ha, hn⟩

private theorem ValidUnmerged.replacePath (ht : ValidUnmerged t) (x : LeafIndex h)
    (reset : ∀ p, isAncestor p (leafPos x) → (u.node p).unmergedLeaves = [])
    (keep : ∀ p, ¬ isAncestor p (leafPos x) → u.node p = t.node p) :
    ValidUnmerged u := by
  have off (p : NodePos h) (ℓ : LeafIndex h) (hm : ℓ ∈ (u.node p).unmergedLeaves) :
      ∀ q, isAncestor p q → u.node q = t.node q := by
    intro q hq
    apply keep
    intro hx
    rw [reset p (isAncestor_trans hq hx)] at hm
    cases hm
  constructor
  · intro p
    by_cases hp : isAncestor p (leafPos x)
    · simp [reset p hp]
    · rw [keep p hp]
      exact ht.sorted p
  · intro p ℓ hm
    have same := off p ℓ hm
    rw [same p (isAncestor_refl _)] at hm ⊢
    obtain ⟨hl, hn, ha, hb⟩ := ht.active p ℓ hm
    exact ⟨hl, hn, ha, by simpa only [same _ ha] using hb⟩
  · intro p ℓ hm q hq ha hb hn
    have same := off p ℓ hm
    rw [same p (isAncestor_refl _)] at hm
    rw [same q ha] at hn ⊢
    exact ht.between p ℓ hm q hq ha hb hn

private theorem direct_iff (p : NodePos h) (x : LeafIndex h) :
    p = directNode x p.level p.level_le ↔ isAncestor p (leafPos x) := by
  refine ⟨fun hp => ?_, eq_directNode_of_isAncestor_leafPos⟩
  exact hp.symm ▸ isAncestor_directNode_leafPos x p.level p.level_le

/-- Receiving an update clears the unmerged lists at every replaced or blanked node. -/
theorem ValidUnmerged.update (ht : ValidUnmerged t) (upd : UpdatePath h PK CT) :
    ValidUnmerged (applyUpdatePathPublic t upd) := by
  apply ht.replacePath upd.sender
  · intro p hp
    simp [applyUpdatePathPublic, direct_iff, hp]
  · intro p hp
    simp [applyUpdatePathPublic, direct_iff, hp]

/-- Removal blanks the leaf and its path. No unmodified subtree can still list it. -/
theorem ValidUnmerged.remove (ht : ValidUnmerged t) (x : LeafIndex h) :
    ValidUnmerged (applyRemovePublic t x) := by
  apply ht.replacePath x
  · intro p hp
    simp [applyRemovePublic, direct_iff, hp, PublicTreeNode.blank]
  · intro p hp
    simp [applyRemovePublic, direct_iff, hp]

private theorem sorted_insert (x : LeafIndex h) (xs : List (LeafIndex h))
    (hs : xs.Pairwise (fun a b => a.val < b.val)) (hx : x ∉ xs) :
    (xs.orderedInsert (fun a b => a.val ≤ b.val) x).Pairwise (fun a b => a.val < b.val) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨hxy, htail⟩ := hx
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hs
    rw [List.orderedInsert_cons]
    split_ifs with hle
    · have hlt : x.val < y.val :=
        lt_of_le_of_ne hle fun e => hxy (LeafIndex.ext e)
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hs⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt
      · exact hlt.trans (hy z hz)
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hys htail⟩
      rcases (List.mem_orderedInsert _).mp hz with rfl | hz
      · exact lt_of_not_ge hle
      · exact hy z hz

variable {x : LeafIndex h} {pk : PK}

private theorem add_nodes (ha : applyAddPublic t x pk = some u) :
    (t.node (leafPos x)).isBlank = true ∧
    ∀ p, u.node p = if p = leafPos x then ⟨some pk, []⟩
      else if isAncestor p (leafPos x) then (t.node p).recordAdd x else t.node p := by
  unfold applyAddPublic at ha
  split_ifs at ha with hb
  obtain rfl := Option.some.inj ha.symm
  exact ⟨hb, fun p => by simp only [direct_iff]⟩

/-- Adding a leaf preserves all existing keys, including the keys of populated ancestors. -/
theorem applyAddPublic_key (ha : applyAddPublic t x pk = some u) (p : NodePos h) :
    (u.node p).publicKey = if p = leafPos x then some pk else (t.node p).publicKey := by
  rw [(add_nodes ha).2]
  split_ifs <;> rfl

private theorem parent_blank (ha : applyAddPublic t x pk = some u) {p : NodePos h}
    (hp : 0 < p.level) : (u.node p).isBlank = (t.node p).isBlank := by
  have hn : p ≠ leafPos x := fun he => by simp [he] at hp
  simp [PublicTreeNode.isBlank, applyAddPublic_key ha, hn]

private theorem ValidUnmerged.add_sorted (ht : ValidUnmerged t)
    (ha : applyAddPublic t x pk = some u) (p : NodePos h) :
    (u.node p).unmergedLeaves.Pairwise (fun a b => a.val < b.val) := by
  have hx : x ∉ (t.node p).unmergedLeaves := fun hm =>
    Bool.false_ne_true ((ht.active p x hm).2.2.2.symm.trans (add_nodes ha).1)
  rw [(add_nodes ha).2]
  split_ifs
  · exact .nil
  · unfold PublicTreeNode.recordAdd
    dsimp only
    split_ifs
    · exact .nil
    · exact sorted_insert _ _ (ht.sorted p) hx
  · exact ht.sorted p

/-- The only new unmerged entry is the added leaf at each populated strict ancestor. -/
theorem ValidUnmerged.mem_add (ht : ValidUnmerged t) (ha : applyAddPublic t x pk = some u)
    (p : NodePos h) (ℓ : LeafIndex h) :
    ℓ ∈ (u.node p).unmergedLeaves ↔ ℓ ∈ (t.node p).unmergedLeaves ∨
      ℓ = x ∧ 0 < p.level ∧ (t.node p).isBlank = false ∧ isAncestor p (leafPos x) := by
  rw [(add_nodes ha).2]
  split_ifs with he hp
  · subst p
    have hn : ℓ ∉ (t.node (leafPos x)).unmergedLeaves :=
      fun hm => Nat.lt_irrefl 0 (ht.active _ _ hm).1
    simp [hn]
  · have hl : 0 < p.level := by
      by_contra! h
      exact he (by simpa [Nat.eq_zero_of_le_zero h] using eq_directNode_of_isAncestor_leafPos hp)
    cases hb : (t.node p).isBlank with
    | false => simp [PublicTreeNode.mem_recordAdd _ _ _ hb, hp, hl, or_comm]
    | true =>
      have hn : ℓ ∉ (t.node p).unmergedLeaves :=
        fun hm => Bool.false_ne_true ((ht.active _ _ hm).2.1.symm.trans hb)
      simp [hn, hb, PublicTreeNode.recordAdd]
  · simp [hp]

/-- Add preserves the ordering, liveness and intermediate-parent conditions together. -/
theorem ValidUnmerged.add (ht : ValidUnmerged t) (ha : applyAddPublic t x pk = some u) :
    ValidUnmerged u := by
  refine ⟨ht.add_sorted ha, ?_, ?_⟩
  · intro p ℓ hm
    rcases (ht.mem_add ha p ℓ).mp hm with hm | ⟨rfl, hp, hn, hd⟩
    · obtain ⟨hp, hn, hd, hl⟩ := ht.active p ℓ hm
      refine ⟨hp, (parent_blank ha hp).trans hn, hd, ?_⟩
      unfold PublicTreeNode.isBlank at hl ⊢
      rw [applyAddPublic_key ha]
      split_ifs
      · rfl
      · exact hl
    · exact ⟨hp, (parent_blank ha hp).trans hn, hd,
        by simp [PublicTreeNode.isBlank, applyAddPublic_key ha]⟩
  · intro p ℓ hm q hq hpq hd hn
    rw [parent_blank ha hq] at hn
    apply (ht.mem_add ha q ℓ).mpr
    rcases (ht.mem_add ha p ℓ).mp hm with hm | ⟨rfl, _⟩
    · exact .inl (ht.between p ℓ hm q hq hpq hd hn)
    · exact .inr ⟨rfl, hq, hn, hd⟩

end Cslib.Crypto.Protocols.Messaging.TreeKEM
