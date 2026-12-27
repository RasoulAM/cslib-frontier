/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Core

/-!
# Local AVL Rebalancing and Metadata Recomputation

Internal `Memory.Prog` implementations and `ProgSpec` verifications for local AVL node metadata
recomputation (`recomputeNodeP`), single left/right rotations (`rotLeftP`, `rotRightP`), and
local height-2 AVL rebalancing (`rebalanceP`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.recomputeNodeP`: recomputes cached `height`,
  `sz`, and `mask` for a single node (`memoryCost ≤ 12`).
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.rebalanceP`: performs local AVL rebalancing
  (no rotation, single rotation, or double rotation) at a node (`memoryCost ≤ 96`).
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.RebalancePost`: structured postcondition for
  `rebalanceP`, bundling framing, restored balance, inorder preservation, height bounds, `Matches`,
  `ParentLink`, and `ParPreserved`.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.recomputeNodeP_spec`: `recomputeNodeP`
  establishes `(NodeTree.node id l r).Matches` while modifying only `[id]`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.rebalanceP_spec`: `rebalanceP` restores AVL
  balance for a node with child height difference at most `2` in at most `96` memory operations.

## Implementation notes

Left and right rotations share a single pointer-rewiring helper `rotPreP` parameterized by child
field indices `(aF, bF)`. All verification theorems (`rotP_spec`, `rebalanceDouble_spec`,
`rebalanceSingle_spec`, `rebalanceHeavy_spec`) are unified across both orientations via `Side` and
`mkPair`, avoiding duplicated left/right proof branches. This module is imported privately by
`Join` and is not re-exported by the public `EulerTourAVL` facade.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementations -/

/-- `recomputeNodeP ![lb, nodeN, n, id]`: updates `height`, `sz`, and `mask` of `id`. -/
def recomputeNodeP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  let sL ← Memory.read (d 0 + 4 * d 1 + l)
  let sR ← Memory.read (d 0 + 4 * d 1 + r)
  let mL ← Memory.read (d 0 + 5 * d 1 + l)
  let mR ← Memory.read (d 0 + 5 * d 1 + r)
  let ow ← Memory.read (d 0 + 6 * d 1 + d 3)
  Memory.write (d 0 + 3 * d 1 + d 3) ((if hL < hR then hR else hL) + 1)
  Memory.write (d 0 + 4 * d 1 + d 3) (if d 2 < d 3 then sL + sR else sL + sR + 1)
  Memory.write (d 0 + 5 * d 1 + d 3) ((mL ||| mR) ||| ow)

/-- Pointer-rewiring prefix shared by `rotLeftP` (`aF = 0, bF = 1`) and `rotRightP`
(`aF = 1, bF = 0`). -/
private def rotPreP (aF bF : ℕ) (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← Memory.read (d 0 + bF * d 1 + d 3)
  let b ← Memory.read (d 0 + aF * d 1 + y)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  Memory.write (d 0 + bF * d 1 + d 3) b
  if 0 < b then Memory.write (d 0 + 2 * d 1 + b) (d 3) else pure ()
  Memory.write (d 0 + aF * d 1 + y) (d 3)
  Memory.write (d 0 + 2 * d 1 + d 3) y
  Memory.write (d 0 + 2 * d 1 + y) p
  if 0 < p then do
    let pL ← Memory.read (d 0 + p)
    if pL = d 3 then Memory.write (d 0 + p) y else Memory.write (d 0 + d 1 + p) y
  else pure ()
  pure y

/-- `rotLeftP ![lb, nodeN, n, id]`: single left rotation at `id`, returning new root `y`. -/
private def rotLeftP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 0 1 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rotRightP ![lb, nodeN, n, id]`: single right rotation at `id`, returning new root `y`. -/
private def rotRightP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let y ← rotPreP 1 0 d
  recomputeNodeP ![d 0, d 1, d 2, d 3]
  recomputeNodeP ![d 0, d 1, d 2, y]
  pure y

/-- `rebalanceP ![lb, nodeN, n, id]`: local AVL rebalance at `id`, returning new subtree root. -/
def rebalanceP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  recomputeNodeP d
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let hL ← Memory.read (d 0 + 3 * d 1 + l)
  let hR ← Memory.read (d 0 + 3 * d 1 + r)
  if hL + 1 < hR then do
    let rL ← Memory.read (d 0 + r)
    let rR ← Memory.read (d 0 + d 1 + r)
    let hrL ← Memory.read (d 0 + 3 * d 1 + rL)
    let hrR ← Memory.read (d 0 + 3 * d 1 + rR)
    if hrR < hrL then do
      let _ ← rotRightP ![d 0, d 1, d 2, r]
      rotLeftP d
    else rotLeftP d
  else if hR + 1 < hL then do
    let lL ← Memory.read (d 0 + l)
    let lR ← Memory.read (d 0 + d 1 + l)
    let hlL ← Memory.read (d 0 + 3 * d 1 + lL)
    let hlR ← Memory.read (d 0 + 3 * d 1 + lR)
    if hlL < hlR then do
      let _ ← rotLeftP ![d 0, d 1, d 2, l]
      rotRightP d
    else rotRightP d
  else pure (d 3)

private def Side.rotProg : Side → (Fin 4 → ℕ) → Memory.Prog ℕ
  | .left => rotLeftP
  | .right => rotRightP

private def Side.rebalanceTail (dir : Side) (lb N n id cid hcL hcR : ℕ) : Memory.Prog ℕ :=
  match dir with
  | .left =>
    if hcR < hcL then do
      let _ ← rotRightP ![lb, N, n, cid]
      rotLeftP ![lb, N, n, id]
    else rotLeftP ![lb, N, n, id]
  | .right =>
    if hcL < hcR then do
      let _ ← rotLeftP ![lb, N, n, cid]
      rotRightP ![lb, N, n, id]
    else rotRightP ![lb, N, n, id]

/-! ## Local Rotation and Parent-Link Helpers -/

section LocalHelpers

private theorem mkPair_vertCount (dir : Side) (n x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).vertCount n =
      a.vertCount n + b.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) := by
  cases dir <;> simp only [mkPair, NodeTree.vertCount] <;> omega

private theorem mkPair_balanced_iff (dir : Side) (x : ℕ) (a b : NodeTree) :
    (mkPair dir x a b).Balanced ↔ a.Balanced ∧ b.Balanced ∧ a.ht ≤ b.ht + 1 ∧ b.ht ≤ a.ht + 1 := by
  cases dir <;> simp [mkPair, NodeTree.Balanced, and_left_comm, and_comm]

private theorem mkPair_rot_inorder (dir : Side) (id yid : ℕ) (a b c : NodeTree) :
    (mkPair dir yid (mkPair dir id a b) c).inorder =
      (mkPair dir id a (mkPair dir yid b c)).inorder := by
  cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]

private theorem mkPair_rot_nodup {dir : Side} {id yid : ℕ} {a b c : NodeTree}
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup) :
    id ≠ yid ∧ id ∉ a.inorder ∧ id ∉ b.inorder ∧ id ∉ c.inorder ∧
    yid ∉ a.inorder ∧ yid ∉ b.inorder ∧ yid ∉ c.inorder ∧
    b.inorder.Nodup ∧ (∀ x ∈ a.inorder, x ∉ b.inorder) ∧ (∀ x ∈ b.inorder, x ∉ c.inorder) := by
  obtain ⟨hni_a, hni_r, _, hnd_r, ha_r⟩ := (mkPair_nodup_iff dir id a _).mp hnd
  obtain ⟨hny_b, hny_c, hnd_b, _, hb_c⟩ := (mkPair_nodup_iff dir yid b c).mp hnd_r
  simp only [mkPair_mem_inorder_iff, not_or] at hni_r
  exact ⟨hni_r.2.1, hni_a, hni_r.1, hni_r.2.2,
    fun h => ha_r yid h ((mkPair_mem_inorder_iff ..).mpr (Or.inr (Or.inl rfl))),
    hny_b, hny_c, hnd_b,
    fun x hx hb => ha_r x hx ((mkPair_mem_inorder_iff ..).mpr (Or.inl hb)), hb_c⟩

private def LevelMem.rotPreMemCore {n : ℕ} (M₀ : LevelMem n)
    (aF bF id yid bid par : ℕ) : LevelMem n :=
  let M1 := if bid = 0 then M₀.setF bF id bid else (M₀.setF bF id bid).setF 2 bid id
  ((M1.setF aF yid id).setF 2 id yid).setF 2 yid par

private def LevelMem.rotPreMem {n : ℕ} (M₀ : LevelMem n)
    (aF bF id yid bid par : ℕ) (isLeft : Bool) : LevelMem n :=
  let M2 := M₀.rotPreMemCore aF bF id yid bid par
  if par = 0 then M2 else if isLeft then M2.setF 0 par yid else M2.setF 1 par yid

private theorem LevelMem.setF_child_ne_node {n k i v j : ℕ} {dir : Side} {M : LevelMem n}
    (hj : j ≠ i) : (M.setF k i v).child dir j = M.child dir j := by
  cases dir <;> exact ite_eq_right fun h => hj h.2

private theorem LevelMem.setF_aux_of_lt_three {n k i v j : ℕ} {M : LevelMem n} (hk : k < 3) :
    (M.setF k i v).height j = M.height j ∧
    (M.setF k i v).sz j = M.sz j ∧
    (M.setF k i v).mask j = M.mask j :=
  ⟨ite_eq_right fun h => by omega, ite_eq_right fun h => by omega, ite_eq_right fun h => by omega⟩

private theorem LevelMem.apply_ite_par {n par yid : ℕ} {isLeft : Bool} {M : LevelMem n}
    (f : LevelMem n → ℕ) (h0 : f (M.setF 0 par yid) = f M) (h1 : f (M.setF 1 par yid) = f M) :
    f (if par = 0 then M else if isLeft then M.setF 0 par yid else M.setF 1 par yid) = f M := by
  split_ifs
  exacts [rfl, h0, h1]

private theorem LevelMem.rotM1_id_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpi : par ≠ id) :
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir id =
      M₀.child dir id ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir.flip id = broot ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).parent id = yid := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir id) (setF_child_ne_node hpi.symm) (setF_child_ne_node hpi.symm),
      setF_child_ne_node hne, setF_child_ne_field hd2, setF_child_ne_node hne,
      apply_ite_setF (·.child dir id) (setF_child_ne_field hd2),
      setF_child_ne_field dir.flip_field_ne]
  · rw [apply_ite_par (·.child dir.flip id) (setF_child_ne_node hpi.symm)
        (setF_child_ne_node hpi.symm), setF_child_ne_node hne, setF_child_ne_field hdf2,
      setF_child_ne_node hne, apply_ite_setF (·.child dir.flip id) (setF_child_ne_field hdf2),
      setF_child_self]
  · rw [apply_ite_par (·.parent id) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_ne_node hne, setF_parent_self]

private theorem LevelMem.rotM1_yid_fields {n id yid broot par : ℕ} {dir : Side} {isLeft : Bool}
    {M₀ : LevelMem n} (hne : id ≠ yid) (hpy : par ≠ yid) :
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir yid = id ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).child dir.flip yid =
      M₀.child dir.flip yid ∧
    (M₀.rotPreMem dir.field dir.flip.field id yid broot par isLeft).parent yid = par := by
  have hd2 := Nat.ne_of_gt dir.field_lt_two
  have hdf2 := Nat.ne_of_gt dir.flip.field_lt_two
  dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore]
  refine ⟨?_, ?_, ?_⟩
  · rw [apply_ite_par (·.child dir yid) (setF_child_ne_node hpy.symm) (setF_child_ne_node hpy.symm),
      setF_child_ne_field hd2, setF_child_ne_field hd2, setF_child_self]
  · rw [apply_ite_par (·.child dir.flip yid) (setF_child_ne_node hpy.symm)
        (setF_child_ne_node hpy.symm), setF_child_ne_field hdf2, setF_child_ne_field hdf2,
      setF_child_ne_field dir.flip_field_ne.symm,
      apply_ite_setF (·.child dir.flip yid) (setF_child_ne_field hdf2),
      setF_child_ne_node hne.symm]
  · rw [apply_ite_par (·.parent yid) (setF_parent_ne_field (by decide))
        (setF_parent_ne_field (by decide)), setF_parent_self]

private theorem mem_child_of_ofMem {base n ℓ i v : ℕ} {m : ℕ → ℕ} (dir : Side)
    (hi : i < nodeCount n) (h : (LevelMem.ofMem n base ℓ m).child dir i = v) :
    m (levelBase base n ℓ + dir.field * nodeCount n + i) = v := by
  cases dir
  · simpa only [Side.field, Nat.zero_mul, Nat.add_zero] using mem_left_of_ofMem hi h
  · simpa only [Side.field, Nat.one_mul] using mem_right_of_ofMem hi h

private theorem mem_sz_of_matches {base n ℓ par : ℕ} {m : ℕ → ℕ} {t : NodeTree}
    (hnil : (LevelMem.ofMem n base ℓ m).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ m) par) :
    m (levelBase base n ℓ + 4 * nodeCount n + t.root) = t.vertCount n := by
  simpa only [LevelMem.ofMem, hm.root_lt_nodeCount, ↓reduceIte] using hm.root_sz hnil

private theorem ParentLink.not_mem_of_pos {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    {isLeft : Bool} (hpl : ParentLink n M par t isLeft) (hpos : ∀ i ∈ t.inorder, 1 ≤ i) :
    par ∉ t.inorder := by
  by_cases hp0 : par = 0
  · exact hp0 ▸ fun h => Nat.not_succ_le_zero 0 (hpos 0 h)
  · exact hpl.not_mem hp0

private theorem ParentLink.le_bound_all {n par : ℕ} {M : LevelMem n} {t : NodeTree}
    {isLeft : Bool} (hpl : ParentLink n M par t isLeft) : par ≤ 3 * n :=
  if hp0 : par = 0 then hp0 ▸ Nat.zero_le _ else hpl.le_bound hp0

private theorem ParPreserved.trans_eq {n par : ℕ} {M₀ M₁ M₂ : LevelMem n} {isLeft : Bool}
    (heq : M₁.StructEqAt M₀ par) (hfin : ParPreserved M₁ M₂ par isLeft) :
    ParPreserved M₀ M₂ par isLeft where
  parent_eq hp0 := (hfin.parent_eq hp0).trans heq.parent_eq
  height_eq hp0 := (hfin.height_eq hp0).trans heq.height_eq
  sz_eq hp0 := (hfin.sz_eq hp0).trans heq.sz_eq
  mask_eq hp0 := (hfin.mask_eq hp0).trans heq.mask_eq
  otherChild_eq hp0 := by
    have h := hfin.otherChild_eq hp0
    cases isLeft
    · exact h.trans heq.left_eq
    · exact h.trans heq.right_eq

private theorem parentLink_of_mem_eq_inorder {n par : ℕ} {M₁ M₂ : LevelMem n}
    {t₁ t₂ : NodeTree} {isLeft : Bool}
    (hpl : ParentLink n M₁ par t₁ isLeft) (hin : t₂.inorder = t₁.inorder)
    (hrt : t₂.root = t₁.root)
    (hL : M₂.left par = M₁.left par) (hR : M₂.right par = M₁.right par) :
    ParentLink n M₂ par t₂ isLeft where
  pos := hpl.pos
  le_bound := hpl.le_bound
  not_mem hp0 := hin ▸ hpl.not_mem hp0
  child_eq hp0 := by
    have hc := hpl.child_eq hp0
    cases isLeft
    · exact hR.trans (hc.trans hrt.symm)
    · exact hL.trans (hc.trans hrt.symm)
  left_not_mem hp0 hf := hL ▸ hin ▸ hpl.left_not_mem hp0 hf

end LocalHelpers

/-! ## Verification of `recomputeNodeP` -/

section RecomputeAndRotate

variable {w base n ℓ : ℕ}

private theorem rebalance_read_child_hts {β : Type} {cid C : ℕ} {l r : NodeTree}
    {s : Memory.State} {Post : β → Memory.State → Prop}
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog β}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) (hcN : cid < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left cid = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right cid = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) cid)
    (hcont : ProgSpec w (k l.root r.root l.ht r.ht) s C Post) :
    ProgSpec w (do
      let cL ← Memory.read (levelBase base n ℓ + cid)
      let cR ← Memory.read (levelBase base n ℓ + nodeCount n + cid)
      let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
      let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
      k cL cR hcL hcR) s (4 + C) Post := by
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + C)))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_children_bind hfr hcN hL hR ?_
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hml]
  refine ProgSpec.read_bind
    (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmr]
  exact hcont

/-- Pure `Memory.State` specification of `recomputeNodeP` (`memoryCost ≤ 12`). -/
theorem recomputeNodeP_spec {par id : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnotl : id ∉ l.inorder) (hnotr : id ∉ r.inorder)
    (hhl : l.ht ≤ 3 * n + 8) (hhr : r.ht ≤ 3 * n + 8)
    (hsz : l.vertCount n + r.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (NodeTree.node id l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hlt := field_addr_lt_frontier hfr
  let own := (LevelMem.ofMem n base ℓ s.mem).ownMask
  dsimp only [recomputeNodeP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 4 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))) (by decide)
    (fun _ _ h => h) (rebalance_read_child_hts hfr hnil hidN hL hR hml hmr ?_)
  refine ProgSpec.read_bind (hlt 4 (by decide) l.root hml.root_lt_nodeCount)
    (ProgSpec.read_bind (hlt 4 (by decide) r.root hmr.root_lt_nodeCount)
      (ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount)
        (ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount)
          (ProgSpec.read_bind (hlt 6 (by decide) id hidN) ?_))))
  rw [mem_sz_of_matches hnil hml, mem_sz_of_matches hnil hmr, mem_mask_of_matches hnil hml,
    mem_mask_of_matches hnil hmr, mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hidN]
  set newM := (l.aggMask own ||| r.aggMask own) ||| own id
  have hmask_eq : newM = (NodeTree.node id l r).aggMask own := by
    simp only [newM, NodeTree.aggMask]
    rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]
  have hmask_le : newM ≤ 3 := hmask_eq ▸ NodeTree.aggMask_le_three hown (.node id l r)
  refine ProgSpec.write_bind (hlt 3 (by decide) id hidN) (by split_ifs <;> fits) ?_
  refine ProgSpec.write_bind (hlt 4 (by decide) id hidN)
    (by by_cases h : n < id <;> simp only [h, ↓reduceIte] <;> fits [hsz]) ?_
  refine ProgSpec.write (hlt 5 (by decide) id hidN) (by fits [hmask_le]) ?_
  dsimp only
  have hmod {v3 v4 v5 : ℕ} : OnlyModNodes base n ℓ [id] s.mem
      (Function.update (Function.update (Function.update s.mem
        (levelBase base n ℓ + 3 * nodeCount n + id) v3)
        (levelBase base n ℓ + 4 * nodeCount n + id) v4)
        (levelBase base n ℓ + 5 * nodeCount n + id) v5) :=
    (((OnlyModNodes.of_update (k := 3) (by decide) (List.mem_singleton_self id)).trans
      (OnlyModNodes.of_update (k := 4) (by decide) (List.mem_singleton_self id))).trans
      (OnlyModNodes.of_update (k := 5) (by decide) (List.mem_singleton_self id))).mono (by simp)
  refine ⟨rfl, hmod, hid1, hid2, ?_, ?_, ?_, ?_, ?_, ?_,
    hmod.preserves_tree_single hidN hnotl hml, hmod.preserves_tree_single hidN hnotr hmr⟩
  all_goals
    rw [LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by decide) hidN]
  · simp [LevelMem.setF, hL]
  · simp [LevelMem.setF, hR]
  · simp [LevelMem.setF, hP]
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.ht]
    split_ifs <;> omega
  · simp only [LevelMem.setF, and_self, ↓reduceIte, NodeTree.vertCount]
    by_cases h : n < id <;> simp [h, hid1, show id ≤ n ↔ ¬n < id by omega, Nat.add_right_comm]
  · simp [LevelMem.setF, own, hmask_eq]

private theorem recomputeNodeP_spec_mkPair {par id : ℕ} {dir : Side} {a b : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hA : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hB : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = b.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hnota : id ∉ a.inorder) (hnotb : id ∉ b.inorder)
    (hha : a.ht ≤ 3 * n + 8) (hhb : b.ht ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [id] s.mem s'.mem ∧
      (mkPair dir id a b).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  cases dir
  · exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hA hB hP hma hmb hnota hnotb hha hhb
      hsz
  · exact recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hB hA hP hmb hma hnotb hnota hhb hha
      (by omega)

/-! ## Verification of Single Rotations (`rotLeftP`, `rotRightP`) -/

/-- Parent-pointer relinking tail of `rotPreP`. -/
private theorem rotPre_linkPar_spec {id yid par : ℕ} {isLeft : Bool} {S : List ℕ}
    {m₂ : ℕ → ℕ} {fr : ℕ} {M₂ : LevelMem n}
    (hfr : levelBase base n ℓ + levelStride n ≤ fr)
    (hfit_y : Fits w yid) (hparN : par < nodeCount n)
    (hpS : 0 < par → par ∈ S)
    (hM2 : LevelMem.ofMem n base ℓ m₂ = M₂)
    (hm2_left : m₂ (levelBase base n ℓ + par) = M₂.left par)
    (hpl : par = 0 ∨ (if isLeft then M₂.left par = id else M₂.left par ≠ id)) :
    ProgSpec w (do
        if 0 < par then do
          let pL ← Memory.read (levelBase base n ℓ + par)
          if pL = id then Memory.write (levelBase base n ℓ + par) yid
          else Memory.write (levelBase base n ℓ + nodeCount n + par) yid
        else pure ()
        pure yid) ⟨m₂, fr⟩ 2 fun res s' =>
      res = yid ∧
      s'.frontier = fr ∧
      OnlyModNodes base n ℓ S m₂ s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (if par = 0 then M₂ else if isLeft then M₂.setF 0 par yid else M₂.setF 1 par yid) := by
  have hlt := field_addr_lt_frontier (s := ⟨m₂, fr⟩) hfr
  by_cases hpp : 0 < par
  · have hp0 : par ≠ 0 := by omega
    simp only [hpp, ↓reduceIte]
    refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h)
      (ProgSpec.read_bind
        (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) par hparN) ?_)
    dsimp only
    rw [hm2_left]
    rcases hpl with rfl | hpl_eq
    · omega
    · have hwrite (k : ℕ) (hk : k < 2) :
          ProgSpec w (Memory.write (levelBase base n ℓ + k * nodeCount n + par) yid >>= fun _ =>
            pure yid) ⟨m₂, fr⟩ (1 + 0) fun res s' =>
            res = yid ∧ s'.frontier = fr ∧ OnlyModNodes base n ℓ S m₂ s'.mem ∧
            LevelMem.ofMem n base ℓ s'.mem = M₂.setF k par yid :=
        ProgSpec.write_bind (hlt k (by omega) par hparN) hfit_y
          (ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.of_update (by omega) (hpS hpp),
            hM2 ▸ LevelMem.ofMem_update_field (by omega) hparN⟩)
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpl_eq ⊢ <;>
        simp only [hpl_eq, hp0, ↓reduceIte]
      · simpa only [Nat.one_mul] using hwrite 1 (by decide)
      · simpa only [Nat.zero_mul, Nat.add_zero] using hwrite 0 (by decide)
  · simp only [show par = 0 by omega, Nat.lt_irrefl, ↓reduceIte]
    exact ProgSpec.weaken (by decide) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl m₂, hM2⟩)

/-- Shared write-and-relink suffix of `rotPreP` after updating `b`'s parent pointer. -/
private theorem rotPreP_writeTail_spec {aF bF id yid bid par : ℕ} {isLeft : Bool}
    {m₀ m₁ : ℕ → ℕ} {fr : ℕ}
    (hfr : levelBase base n ℓ + levelStride n ≤ fr) (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hpar : par ≤ 3 * n) (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ m₀).left par = id
                      else (LevelMem.ofMem n base ℓ m₀).left par ≠ id))
    (hmod1 : OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) m₀ m₁)
    (hM1 : LevelMem.ofMem n base ℓ m₁ =
      if bid = 0 then (LevelMem.ofMem n base ℓ m₀).setF bF id bid
      else ((LevelMem.ofMem n base ℓ m₀).setF bF id bid).setF 2 bid id) :
    ProgSpec w (do
        Memory.write (levelBase base n ℓ + aF * nodeCount n + yid) id
        Memory.write (levelBase base n ℓ + 2 * nodeCount n + id) yid
        Memory.write (levelBase base n ℓ + 2 * nodeCount n + yid) par
        if 0 < par then do
          let pL ← Memory.read (levelBase base n ℓ + par)
          if pL = id then Memory.write (levelBase base n ℓ + par) yid
          else Memory.write (levelBase base n ℓ + nodeCount n + par) yid
        else pure ()
        pure yid) ⟨m₁, fr⟩ (1 + (1 + (1 + 2))) fun res s' =>
      res = yid ∧
      s'.frontier = fr ∧
      OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) m₀ s'.mem ∧
      LevelMem.ofMem n base ℓ s'.mem =
        (LevelMem.ofMem n base ℓ m₀).rotPreMem aF bF id yid bid par isLeft := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar
  have hlt := field_addr_lt_frontier (s := ⟨m₁, fr⟩) hfr
  set S := [id, yid, bid, par].filter (· ≠ 0)
  have hidS : id ∈ S := by simp [S, Nat.ne_of_gt hid1]
  have hyS : yid ∈ S := by simp [S, Nat.ne_of_gt hy1]
  refine ProgSpec.write_bind (hlt aF (by omega) yid hyN) (by fits)
    (ProgSpec.write_bind (hlt 2 (by decide) id hidN) (by fits)
      (ProgSpec.write_bind (hlt 2 (by decide) yid hyN) (by fits) ?_))
  dsimp only
  let m₂ := Function.update (Function.update (Function.update m₁
    (levelBase base n ℓ + aF * nodeCount n + yid) id)
    (levelBase base n ℓ + 2 * nodeCount n + id) yid)
    (levelBase base n ℓ + 2 * nodeCount n + yid) par
  have hM2 : LevelMem.ofMem n base ℓ m₂ =
      (LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par := by
    dsimp only [m₂]
    rw [LevelMem.ofMem_update_field (by decide) hyN,
      LevelMem.ofMem_update_field (by decide) hidN,
      LevelMem.ofMem_update_field (by omega) hyN, hM1]
    rfl
  have hmod2 : OnlyModNodes base n ℓ S m₀ m₂ :=
    (((hmod1.trans (OnlyModNodes.of_update (by omega) hyS)).trans
      (OnlyModNodes.of_update (by decide) hidS)).trans
      (OnlyModNodes.of_update (by decide) hyS)).mono (by simp)
  have hM2_left : ((LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par).left par =
      (LevelMem.ofMem n base ℓ m₀).left par := by
    change ((LevelMem.ofMem n base ℓ m₀).rotPreMemCore aF bF id yid bid par).child .left par =
      (LevelMem.ofMem n base ℓ m₀).child .left par
    dsimp only [LevelMem.rotPreMemCore]
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (·.child .left par) (LevelMem.setF_child_ne_field (by decide)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  refine (rotPre_linkPar_spec (id := id) (yid := yid) (par := par) (S := S) hfr (by fits) hparN
    (fun h => by simp [S, Nat.ne_of_gt h]) hM2
    (by simpa only [LevelMem.ofMem, hparN, ↓reduceIte] using
      congrFun (congrArg LevelMem.left hM2) par)
    (hM2_left ▸ hpl)).weaken le_rfl fun _ _ ⟨hres, hfr2, hmodp, hM_fin⟩ =>
      ⟨hres, hfr2, (hmod2.trans hmodp).mono (by simp), hM_fin⟩

/-- Shared pointer-rewiring specification for `rotPreP aF bF` (`aF, bF < 2`),
used by `rotP_spec` for both left and right rotations. -/
private theorem rotPreP_spec {aF bF id yid bid par : ℕ} {isLeft : Bool}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (haF : aF < 2) (hbF : bF < 2)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hbid : bid ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid)
    (hy_eq : s.mem (levelBase base n ℓ + bF * nodeCount n + id) = yid)
    (hb_eq : s.mem (levelBase base n ℓ + aF * nodeCount n + yid) = bid)
    (hp_eq : s.mem (levelBase base n ℓ + 2 * nodeCount n + id) = par)
    (hpl : par = 0 ∨ (if isLeft then (LevelMem.ofMem n base ℓ s.mem).left par = id
                      else (LevelMem.ofMem n base ℓ s.mem).left par ≠ id)) :
    ProgSpec w (rotPreP aF bF ![levelBase base n ℓ, nodeCount n, n, id]) s 12 fun res s₁ =>
      res = yid ∧
      s₁.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, bid, par].filter (· ≠ 0)) s.mem s₁.mem ∧
      LevelMem.ofMem n base ℓ s₁.mem =
        (LevelMem.ofMem n base ℓ s.mem).rotPreMem aF bF id yid bid par isLeft := by
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN : bid < nodeCount n := Nat.lt_succ_of_le hbid
  have hlt := field_addr_lt_frontier hfr
  set S := [id, yid, bid, par].filter (· ≠ 0)
  dsimp only [rotPreP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2))))))))
    (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt bF (by omega) id hidN) ?_
  rw [hy_eq]
  refine ProgSpec.read_bind (hlt aF (by omega) yid hyN) ?_
  rw [hb_eq]
  refine ProgSpec.read_bind (hlt 2 (by decide) id hidN) ?_
  rw [hp_eq]
  refine ProgSpec.write_bind (hlt bF (by omega) id hidN) (by fits) ?_
  set m₀' := Function.update s.mem (levelBase base n ℓ + bF * nodeCount n + id) bid
  have hM0 : LevelMem.ofMem n base ℓ m₀' = (LevelMem.ofMem n base ℓ s.mem).setF bF id bid :=
    LevelMem.ofMem_update_field (by omega) hidN
  have hmod0 : OnlyModNodes base n ℓ S s.mem m₀' :=
    OnlyModNodes.of_update (by omega) (by simp [S, Nat.ne_of_gt hid1])
  by_cases hbp : 0 < bid
  · have hb0 : bid ≠ 0 := by omega
    simp only [hbp, ↓reduceIte]
    refine ProgSpec.write_bind (hlt 2 (by decide) bid hbN) (by fits) ?_
    refine rotPreP_writeTail_spec hfr hwords haF hid1 hid2 hy1 hy2 hpar hpar_ne_id hpar_ne_y hpl
      ((hmod0.trans (OnlyModNodes.of_update (S := S) (by decide) (by simp [S, hb0]))).mono
        (by simp [S])) ?_
    rw [LevelMem.ofMem_update_field (by decide) hbN, hM0]
    simp only [hb0, ↓reduceIte]
  · simp only [hbp, ↓reduceIte]
    refine ProgSpec.weaken (by decide) (fun _ _ h => h)
      (rotPreP_writeTail_spec hfr hwords haF hid1 hid2 hy1 hy2 hpar hpar_ne_id hpar_ne_y hpl
        hmod0 ?_)
    rw [hM0]
    simp only [show bid = 0 by omega, ↓reduceIte]

/-- Matches-preservation helper after `rotPreP`, parameterized by rotation direction `dir`. -/
private theorem rotP_pre_matches {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid) :
    par ≠ id ∧ par ≠ yid ∧ par ∉ b.inorder ∧
    ProgSpec w (rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]) s 12
      fun res s₁ =>
        res = yid ∧ s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s₁.mem ∧
        LevelMem.ofMem n base ℓ s₁.mem =
          (LevelMem.ofMem n base ℓ s.mem).rotPreMem dir.field dir.flip.field id yid b.root par
            isLeft ∧
        (LevelMem.ofMem n base ℓ s₁.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3) ∧
        a.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id ∧
        c.Matches n (LevelMem.ofMem n base ℓ s₁.mem) yid := by
  obtain ⟨_, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, hnd_b, ha_b, hb_c⟩ := mkPair_rot_nodup hnd
  have hb_na : b.root ∉ a.inorder := fun h =>
    ha_b _ h (root_mem_inorder_of_ne_zero (Nat.ne_of_gt (hma.mem_bounds h).1))
  have hb_nc : b.root ∉ c.inorder := fun h =>
    hb_c _ (root_mem_inorder_of_ne_zero (Nat.ne_of_gt (hmc.mem_bounds h).1)) h
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  have hbN := hmb.root_lt_nodeCount
  have hpar3 := hpl.le_bound_all
  have hparN : par < nodeCount n := Nat.lt_succ_of_le hpar3
  have hpar_not : par ∉ (mkPair dir id a (mkPair dir yid b c)).inorder :=
    hpl.not_mem_of_pos fun x hx => by
      simp only [mkPair_mem_inorder_iff] at hx
      rcases hx with ha | rfl | hb | rfl | hc
      exacts [(hma.mem_bounds ha).1, hid1, (hmb.mem_bounds hb).1, hy1, (hmc.mem_bounds hc).1]
  simp only [mkPair_mem_inorder_iff, not_or] at hpar_not
  obtain ⟨hpar_na, hpar_ne_id, hpar_nb, hpar_ne_y, hpar_nc⟩ := hpar_not
  have hS_sub : ∀ i ∈ [id, yid, b.root, par].filter (· ≠ 0), i < nodeCount n := by
    simp [hidN, hyN, hbN, hparN]
  have hpre := rotPreP_spec (w := w) (aF := dir.field) (bF := dir.flip.field) (id := id)
    (yid := yid) (bid := b.root) (par := par) (isLeft := isLeft) hfr hwords
    dir.field_lt_two dir.flip.field_lt_two hid1 hid2 hy1 hy2 (Nat.le_of_lt_succ hbN) hpar3
    hpar_ne_id hpar_ne_y (mem_child_of_ofMem dir.flip hidN hBx) (mem_child_of_ofMem dir hyN hAy)
    (mem_parent_of_ofMem hidN hPx)
    (or_iff_not_imp_left.mpr fun hp0 => by
      cases isLeft
      · exact fun h => hpl.left_not_mem hp0 rfl
          ((mkPair_mem_inorder_iff ..).mpr (Or.inr (Or.inl h)))
      · simpa only [↓reduceIte, mkPair_root] using hpl.child_eq hp0)
  refine ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre.weaken le_rfl ?_⟩
  rintro res s₁ ⟨hres, hfr1, hmod1, hM1_eq⟩
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_sub (by simp) hnil hown
  have hmb1 : b.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id := by
    cases b with
    | nil => trivial
    | node bid bl br =>
      rw [hM1_eq]
      dsimp only [LevelMem.rotPreMem, LevelMem.rotPreMemCore, NodeTree.root]
      simp only [Nat.ne_of_gt hmb.pos, ↓reduceIte]
      have hm2 : (NodeTree.node bid bl br).Matches n
          ((((((LevelMem.ofMem n base ℓ s.mem).setF dir.flip.field id bid).setF 2 bid id).setF
            dir.field yid id).setF 2 id yid).setF 2 yid par) id :=
        LevelMem.matches_setF_of_notMem (by decide) hny_b
          (LevelMem.matches_setF_of_notMem (by decide) hni_b
            (LevelMem.matches_setF_of_notMem (Nat.lt_trans dir.field_lt_two (by decide)) hny_b
              (LevelMem.matches_setF_parent_root (by simp) hnd_b
                (LevelMem.matches_setF_of_notMem (Nat.lt_trans dir.flip.field_lt_two (by decide))
                  hni_b hmb))))
      split_ifs <;>
        first | exact hm2 | exact LevelMem.matches_setF_of_notMem (by decide) hpar_nb hm2
  have hpres {t : NodeTree} {p : ℕ} (h : ∀ x ∈ [id, yid, b.root, par], x ∉ t.inorder)
      (ht : t.Matches n (LevelMem.ofMem n base ℓ s.mem) p) :
      t.Matches n (LevelMem.ofMem n base ℓ s₁.mem) p :=
    hmod1.preserves_tree hS_sub (fun i hi hm => h i (List.mem_filter.mp hm).1 hi) ht
  exact ⟨hres, hfr1, hmod1, hM1_eq, hnil1, hown1,
    hpres (by simp [hni_a, hny_a, hb_na, hpar_na]) hma, hmb1,
    hpres (by simp [hni_c, hny_c, hb_nc, hpar_nc]) hmc⟩

/-- Parent-link and parent-preservation check after a rotation in direction `dir`. -/
private theorem rotP_post_parentLink {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {b tOrig tNew : NodeTree} {M₀ M₁ M_fin : LevelMem n}
    (hpar_ne_id : par ≠ id) (hpar_ne_y : par ≠ yid) (hpar_nb : par ∉ b.inorder)
    (hpl : ParentLink n M₀ par tOrig isLeft)
    (hin_eq : tNew.inorder = tOrig.inorder) (hrt_new : tNew.root = yid)
    (hM1_eq : M₁ = M₀.rotPreMem dir.field dir.flip.field id yid b.root par isLeft)
    (hp_eq : M_fin.StructEqAt M₁ par) :
    ParentLink n M_fin par tNew isLeft ∧ ParPreserved M₀ M_fin par isLeft := by
  set M_2 := M₀.rotPreMemCore dir.field dir.flip.field id yid b.root par
  have h2child (d : Side) : M_2.child d par = M₀.child d par := by
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [LevelMem.setF_child_ne_node hpar_ne_y, LevelMem.setF_child_ne_node hpar_ne_id,
      LevelMem.setF_child_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (·.child d par)
        (LevelMem.setF_child_ne_field (Nat.ne_of_gt d.field_lt_two)),
      LevelMem.setF_child_ne_node hpar_ne_id]
  have h2L : M_2.left par = M₀.left par := h2child .left
  have h2R : M_2.right par = M₀.right par := h2child .right
  have h2aux (f : LevelMem n → ℕ)
      (hf : ∀ (M : LevelMem n) k i v, k < 3 → f (M.setF k i v) = f M) : f M_2 = f M₀ := by
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [hf _ _ _ _ (by decide), hf _ _ _ _ (by decide),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.field_lt_two),
      LevelMem.apply_ite_setF f (hf _ _ _ _ (by decide)),
      hf _ _ _ _ (Nat.lt_succ_of_lt dir.flip.field_lt_two)]
  have h2H := h2aux (·.height par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).1
  have h2S := h2aux (·.sz par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.1
  have h2M := h2aux (·.mask par) fun _ _ _ _ hk => (LevelMem.setF_aux_of_lt_three hk).2.2
  have h2P (hp0 : par ≠ 0) : M_2.parent par = M₀.parent par := by
    have hne_b : par ≠ b.root := fun h => hpar_nb (h ▸ root_mem_inorder_of_ne_zero (h ▸ hp0))
    dsimp only [M_2, LevelMem.rotPreMemCore]
    rw [LevelMem.setF_parent_ne_node hpar_ne_y, LevelMem.setF_parent_ne_node hpar_ne_id,
      LevelMem.setF_parent_ne_node hpar_ne_y,
      LevelMem.apply_ite_setF (·.parent par) (LevelMem.setF_parent_ne_node hne_b),
      LevelMem.setF_parent_ne_node hpar_ne_id]
  refine ⟨⟨hpl.pos, hpl.le_bound, fun hp0 => hin_eq ▸ hpl.not_mem hp0,
    fun hp0 => by
      cases isLeft <;>
        simp [hrt_new, hp_eq.left_eq, hp_eq.right_eq, hM1_eq, LevelMem.rotPreMem, hp0,
          LevelMem.setF],
    fun hp0 hf => by
      simpa [hin_eq, hp_eq.left_eq, hM1_eq, LevelMem.rotPreMem, hp0, hf, LevelMem.setF,
        M_2, h2L] using hpl.left_not_mem hp0 hf⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hp0 <;> cases isLeft <;>
    simp [hp_eq.parent_eq, hp_eq.height_eq, hp_eq.sz_eq, hp_eq.mask_eq, hp_eq.left_eq,
      hp_eq.right_eq, hM1_eq, LevelMem.rotPreMem, hp0, LevelMem.setF, M_2, h2P hp0, h2H, h2S, h2M,
      h2L, h2R]

/-- Unified specification of `rotLeftP` (`dir = .left`) and `rotRightP` (`dir = .right`),
with `memoryCost ≤ 36`. -/
private theorem rotP_spec {id yid par : ℕ} {dir : Side} {isLeft : Bool}
    {a b c : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : (mkPair dir id a (mkPair dir yid b c)).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par
      (mkPair dir id a (mkPair dir yid b c)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n) (hy1 : 1 ≤ yid) (hy2 : yid ≤ 3 * n)
    (hAx : (LevelMem.ofMem n base ℓ s.mem).child dir id = a.root)
    (hBx : (LevelMem.ofMem n base ℓ s.mem).child dir.flip id = yid)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hAy : (LevelMem.ofMem n base ℓ s.mem).child dir yid = b.root)
    (hBy : (LevelMem.ofMem n base ℓ s.mem).child dir.flip yid = c.root)
    (hma : a.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmb : b.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hmc : c.Matches n (LevelMem.ofMem n base ℓ s.mem) yid)
    (hht_a : a.ht ≤ 3 * n + 8) (hht_b : b.ht ≤ 3 * n + 8) (hht_c : c.ht ≤ 3 * n + 8)
    (hht_ab : max a.ht b.ht + 1 ≤ 3 * n + 8)
    (hsz : a.vertCount n + b.vertCount n + c.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s 36 fun res s' =>
      res = yid ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([id, yid, b.root, par].filter (· ≠ 0)) s.mem s'.mem ∧
      (mkPair dir yid (mkPair dir id a b) c).Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
      ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par
        (mkPair dir yid (mkPair dir id a b) c) isLeft ∧
      ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft := by
  obtain ⟨hid_ne_y, hni_a, hni_b, hni_c, hny_a, hny_b, hny_c, _, _, _⟩ := mkPair_rot_nodup hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hyN : yid < nodeCount n := Nat.lt_succ_of_le hy2
  obtain ⟨hpar_ne_id, hpar_ne_y, hpar_nb, hpre⟩ :=
    rotP_pre_matches hfr hwords hnil hown hnd hpl hid1 hid2 hy1 hy2 hBx hPx hAy hma hmb hmc
  have hprog : dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id] = (do
      let y ← rotPreP dir.field dir.flip.field ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, id]
      recomputeNodeP ![levelBase base n ℓ, nodeCount n, n, y]
      pure y) := by
    cases dir <;> simp [Side.rotProg, Side.field, Side.flip, rotLeftP, rotRightP]
  rw [hprog]
  refine ProgSpec.weaken (C₁ := 12 + (12 + (12 + 0))) (by decide) (fun _ _ h => h)
    (ProgSpec.bind hpre ?_)
  rintro y s₁ ⟨hy_res, hfr1, hmod1, hM1_eq, hnil1, hown1, hma1, hmb1, hmc1⟩
  rw [hy_res]
  obtain ⟨hidA1, hidB1, hidP1⟩ :=
    LevelMem.rotM1_id_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_id
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr1 ▸ hfr) hwords hnil1 hown1
    hid1 hid2 (hM1_eq.symm ▸ hAx ▸ hidA1) (hM1_eq.symm ▸ hidB1) (hM1_eq.symm ▸ hidP1) hma1 hmb1
    hni_a hni_b hht_a hht_b (by omega)) ?_
  rintro _ s₂ ⟨hfr2, hmod2, hm_id⟩
  have hS_id : ∀ i ∈ [id], i < nodeCount n := List.forall_mem_singleton.mpr hidN
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_id
    (by simp [(Nat.ne_of_gt hid1).symm]) hnil1 hown1
  have hy_eq2 := hmod2.ofMem_eq_of_notMem hS_id (j := yid) (by simp [hid_ne_y.symm])
  obtain ⟨hyA1, hyB1, hyP1⟩ :=
    LevelMem.rotM1_yid_fields (broot := b.root) (dir := dir) (isLeft := isLeft)
      (M₀ := LevelMem.ofMem n base ℓ s.mem) hid_ne_y hpar_ne_y
  rw [← hM1_eq] at hyA1 hyB1 hyP1
  have hsz_y : (mkPair dir id a b).vertCount n + c.vertCount n + 1 ≤ 4 * n + 32 := by
    rw [mkPair_vertCount]
    split_ifs <;> omega
  have hch (d : Side) : (LevelMem.ofMem n base ℓ s₂.mem).child d yid =
      (LevelMem.ofMem n base ℓ s₁.mem).child d yid := by
    cases d
    exacts [hy_eq2.left_eq, hy_eq2.right_eq]
  refine ProgSpec.bind (recomputeNodeP_spec_mkPair (dir := dir) (hfr2 ▸ hfr1 ▸ hfr) hwords
    hnil2 hown2 hy1 hy2 ((hch dir).trans (hyA1.trans (mkPair_root dir id a b).symm))
    ((hch dir.flip).trans (hyB1.trans hBy))
    (hy_eq2.parent_eq.trans hyP1) hm_id (hmod2.preserves_tree_single hidN hni_c hmc1)
    (by simp [mkPair_mem_inorder_iff, hny_a, hid_ne_y.symm, hny_b]) hny_c
    (mkPair_ht dir id a b ▸ hht_ab) hht_c hsz_y) ?_
  rintro _ s₃ ⟨hfr3, hmod3, hm_y⟩
  have hp_eq := (hmod2.trans hmod3).ofMem_eq_of_notMem (by simp [hidN, hyN]) (j := par)
    (by simp [hpar_ne_id, hpar_ne_y])
  obtain ⟨hpl', hpres'⟩ := rotP_post_parentLink hpar_ne_id hpar_ne_y hpar_nb hpl
    (mkPair_rot_inorder dir id yid a b c) (mkPair_root dir yid _ c) hM1_eq hp_eq.toStructEqAt
  refine ProgSpec.pure ⟨rfl, hfr3.trans (hfr2.trans hfr1),
    ((hmod1.trans hmod2).trans hmod3).mono fun i hi => ?_, hm_y, hpl', hpres'⟩
  simp only [List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi ⊢
  omega

end RecomputeAndRotate

/-! ## Verification of `rebalanceP` -/

/-- Postcondition shared across rebalance branches for `t` with child heights `h1, h2`. -/
structure RebalancePost (base n ℓ par : ℕ) (isLeft : Bool) (t : NodeTree)
    (h1 h2 : ℕ) (s : Memory.State) (res : ℕ) (s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s.frontier
  /-- Only nodes of `t` and non-zero `par` are modified. -/
  onlyMod : OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s.mem s'.mem
  /-- Resulting balanced tree matching memory at `par` with restored height bounds. -/
  exists_tree : ∃ t' : NodeTree,
    t'.Balanced ∧ t'.inorder = t.inorder ∧ t'.root = res ∧
    (if h1 + 1 < h2 ∨ h2 + 1 < h1 then max h1 h2 ≤ t'.ht else t'.ht = max h1 h2 + 1) ∧
    t'.ht ≤ max h1 h2 + 1 ∧
    t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) par ∧
    ParentLink n (LevelMem.ofMem n base ℓ s'.mem) par t' isLeft ∧
    ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s'.mem) par isLeft

section RebalanceVerification

variable {w base n ℓ : ℕ}

private theorem rebalance_onlyMod_single {id cid par : ℕ} {t mid : NodeTree}
    {m₀ m₁ m₂ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] m₀ m₁)
    (hmod2 : OnlyModNodes base n ℓ ([id, cid, mid.root, par].filter (· ≠ 0)) m₁ m₂)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder)
    (hmid : ∀ i ∈ mid.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) m₀ m₂ :=
  (hmod1.trans hmod2).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with rfl | ⟨rfl | rfl | rfl | rfl, hne⟩
    exacts [Or.inl hid, Or.inl hid, Or.inl hcid,
      Or.inl (hmid _ (root_mem_inorder_of_ne_zero hne)), Or.inr ⟨rfl, hne⟩]

private theorem rebalance_onlyMod_double {id cid zid par : ℕ} {t m1 m2 : NodeTree}
    {s₀ s₁ s₂ s₃ : ℕ → ℕ}
    (hmod1 : OnlyModNodes base n ℓ [id] s₀ s₁)
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m1.root, id].filter (· ≠ 0)) s₁ s₂)
    (hmod3 : OnlyModNodes base n ℓ ([id, zid, m2.root, par].filter (· ≠ 0)) s₂ s₃)
    (hid : id ∈ t.inorder) (hcid : cid ∈ t.inorder) (hzid : zid ∈ t.inorder)
    (hm1 : ∀ i ∈ m1.inorder, i ∈ t.inorder) (hm2 : ∀ i ∈ m2.inorder, i ∈ t.inorder) :
    OnlyModNodes base n ℓ (t.inorder ++ [par].filter (· ≠ 0)) s₀ s₃ :=
  ((hmod1.trans hmod2).trans hmod3).mono fun i hi => by
    simp only [List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, decide_eq_true_eq] at hi ⊢
    rcases hi with (rfl | ⟨rfl | rfl | rfl | rfl, hne⟩) | ⟨rfl | rfl | rfl | rfl, hne⟩
    exacts [Or.inl hid, Or.inl hcid, Or.inl hzid,
      Or.inl (hm1 _ (root_mem_inorder_of_ne_zero hne)), Or.inl hid, Or.inl hid, Or.inl hzid,
      Or.inl (hm2 _ (root_mem_inorder_of_ne_zero hne)), Or.inr ⟨rfl, hne⟩]

private theorem parPreserved_child_outer {id : ℕ} {dir : Side} {M₁ M₂ : LevelMem n}
    (hid1 : 1 ≤ id) (hpres : ParPreserved M₁ M₂ id (dir == .right)) :
    M₂.parent id = M₁.parent id ∧ M₂.child dir id = M₁.child dir id := by
  have hne : id ≠ 0 := Nat.ne_of_gt hid1
  refine ⟨hpres.parent_eq hne, ?_⟩
  have hOut := hpres.otherChild_eq hne
  cases dir <;> simpa [LevelMem.child] using hOut

private theorem parentLink_child_inner {id : ℕ} {dir : Side} {t : NodeTree} {M : LevelMem n}
    (hid1 : 1 ≤ id) (hpl : ParentLink n M id t (dir == .right)) :
    M.child dir.flip id = t.root := by
  have hpe := hpl.child_eq (Nat.ne_of_gt hid1)
  cases dir <;> simpa [LevelMem.child, Side.flip] using hpe

private theorem rot_double_mid_preserve {id cid zid par : ℕ} {dir : Side}
    {outer m1 m2 far : NodeTree} {m₁ m₂ : ℕ → ℕ} {isLeft : Bool}
    (hmod2 : OnlyModNodes base n ℓ ([cid, zid, m2.root, id].filter (· ≠ 0)) m₁ m₂)
    (hnil1 : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown1 : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hcidN : cid < nodeCount n) (hzidN : zid < nodeCount n) (hm2N : m2.root < nodeCount n)
    (hidN : id < nodeCount n)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hother : outer.Matches n (LevelMem.ofMem n base ℓ m₁) id)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ m₁) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft) :
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    outer.Matches n (LevelMem.ofMem n base ℓ m₂) id ∧
    (LevelMem.ofMem n base ℓ m₂).StructEqAt (LevelMem.ofMem n base ℓ m₁) par := by
  obtain ⟨hni_o, _, _, _, ho_c⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  have hS_sub : ∀ i ∈ [cid, zid, m2.root, id].filter (· ≠ 0), i < nodeCount n := by
    simp [hcidN, hzidN, hm2N, hidN]
  have hmem_hv : ∀ i ∈ [cid, zid, m2.root].filter (· ≠ 0),
      i ∈ (mkPair dir cid (mkPair dir zid m1 m2) far).inorder := by
    intro i hi
    obtain ⟨h1, hne⟩ := List.mem_filter.mp hi
    rcases List.mem_cons.mp h1 with rfl | h2
    · simp [mkPair_mem_inorder_iff]
    · rcases List.mem_cons.mp h2 with rfl | h3
      · simp [mkPair_mem_inorder_iff]
      · simp [mkPair_mem_inorder_iff, List.mem_singleton.mp h3,
          root_mem_inorder_of_ne_zero (List.mem_singleton.mp h3 ▸ of_decide_eq_true hne)]
  have hpar_nS : par ∉ [cid, zid, m2.root, id].filter (· ≠ 0) := fun hmem => by
    obtain ⟨h1, hp0⟩ := List.mem_filter.mp hmem
    have hp0' : par ≠ 0 := of_decide_eq_true hp0
    apply hpl.not_mem hp0'
    rw [mkPair_mem_inorder_iff]
    rcases List.mem_cons.mp h1 with rfl | h2
    · exact Or.inr (Or.inr (hmem_hv _ (by simp [hp0'])))
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact Or.inr (Or.inr (hmem_hv _ (by simp [hp0'])))
      · rcases List.mem_cons.mp h3 with rfl | h4
        · exact Or.inr (Or.inr (hmem_hv _ (by simp [hp0'])))
        · exact Or.inr (Or.inl (List.mem_singleton.mp h4))
  obtain ⟨hnil2, hown2⟩ := hmod2.preserves_nilZero_ownMask hS_sub (by simp) hnil1 hown1
  refine ⟨hnil2, hown2, hmod2.preserves_tree hS_sub (fun i hi hmem => ?_) hother,
    (hmod2.ofMem_eq_of_notMem hS_sub hpar_nS).toStructEqAt⟩
  obtain ⟨h1, hne⟩ := List.mem_filter.mp hmem
  have hne' : i ≠ 0 := of_decide_eq_true hne
  rcases List.mem_cons.mp h1 with rfl | h2
  · exact ho_c _ hi (hmem_hv _ (by simp [hne']))
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact ho_c _ hi (hmem_hv _ (by simp [hne']))
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact ho_c _ hi (hmem_hv _ (by simp [hne']))
      · exact hni_o (List.mem_singleton.mp h4 ▸ hi)

private theorem mkPair_child_parentLink {id : ℕ} {M : LevelMem n} {dir : Side}
    {outer heavy : NodeTree}
    (hnd : (mkPair dir id outer heavy).inorder.Nodup)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut : M.child dir id = outer.root) (hHv : M.child dir.flip id = heavy.root)
    (hmHv : heavy.Matches n M id) :
    ParentLink n M id heavy (dir == .right) := by
  obtain ⟨_, hni_h, _, _, ho_h⟩ := (mkPair_nodup_iff dir id outer heavy).mp hnd
  refine ⟨fun _ => hid1, fun _ => hid2, fun _ => hni_h,
    fun _ => by cases dir <;> simpa [LevelMem.child, Side.flip] using hHv,
    fun _ hf => ?_⟩
  cases dir with
  | right => simp at hf
  | left =>
    intro hmem
    cases outer with
    | nil =>
      have := (hmHv.mem_bounds hmem).1
      simp only [LevelMem.child, NodeTree.root] at hOut
      omega
    | node oid _ _ =>
      simp only [LevelMem.child, NodeTree.root] at hOut
      exact ho_h oid (by simp [NodeTree.inorder]) (hOut ▸ hmem)

/-- Common post-`recomputeNodeP` state invariants shared across the rebalance branch specs. -/
private structure RebalancePre (w base n ℓ id par : ℕ) (s s₁ : Memory.State) : Prop where
  fr_s1 : levelBase base n ℓ + levelStride n ≤ s₁.frontier
  fr1 : s₁.frontier = s.frontier
  words : Fits w (4 * n + 32)
  nil1 : (LevelMem.ofMem n base ℓ s₁.mem).NilZero
  own1 : ∀ i, (LevelMem.ofMem n base ℓ s₁.mem).ownMask i ≤ 3
  mod1 : OnlyModNodes base n ℓ [id] s.mem s₁.mem
  par_eq : (LevelMem.ofMem n base ℓ s₁.mem).StructEqAt (LevelMem.ofMem n base ℓ s.mem) par

/-- Double-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceDouble_spec {id par cid zid : ℕ} {dir : Side} {isLeft : Bool}
    {outer m1 m2 far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hm1_b : m1.Balanced) (hm2_b : m2.Balanced) (hfar_b : far.Balanced)
    (hmb1 : m1.ht ≤ m2.ht + 1) (hmb2 : m2.ht ≤ m1.ht + 1)
    (hcb1 : (mkPair dir zid m1 m2).ht ≤ far.ht + 1)
    (hcb2 : far.ht ≤ (mkPair dir zid m1 m2).ht + 1)
    (hdiff : (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid (mkPair dir zid m1 m2) far).ht)
    (hmid_big : far.ht < (mkPair dir zid m1 m2).ht)
    (hnd : (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid (mkPair dir zid m1 m2) far).Matches n (LevelMem.ofMem n base ℓ s₁.mem)
      id)
    (hht_hv : (mkPair dir cid (mkPair dir zid m1 m2) far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid (mkPair dir zid m1 m2) far).vertCount n + 2 ≤
      4 * n + 32) :
    ProgSpec w (do
        let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
        dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far))
        outer.ht (mkPair dir cid (mkPair dir zid m1 m2) far).ht s) := by
  have hflip_in : mkPair dir.flip cid far (mkPair dir.flip zid m2 m1) =
      mkPair dir cid (mkPair dir zid m1 m2) far := by cases dir <;> rfl
  have hflip_out : mkPair dir.flip zid (mkPair dir.flip cid far m2) m1 =
      mkPair dir zid m1 (mkPair dir cid m2 far) := by cases dir <;> rfl
  obtain ⟨_, _, _, hnd_c, _⟩ := (mkPair_nodup_iff dir id outer _).mp hnd
  obtain ⟨hc1, hc2, hAc, hBc, hPc, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  obtain ⟨hz1, hz2, hAz, hBz, _, _, _, _, hm1, hm2⟩ := mkPair_matches_iff.mp hmMid
  have hpl_c := mkPair_child_parentLink hnd hid1 hid2 hOut1
    (hHv1.trans (mkPair_root dir cid _ _).symm) hmHv1
  have hht_hv' : max (max m1.ht m2.ht + 1) far.ht + 1 ≤ 3 * n + 7 :=
    mkPair_ht dir zid m1 m2 ▸ mkPair_ht dir cid (mkPair dir zid m1 m2) far ▸ hht_hv
  rw [mkPair_vertCount, mkPair_vertCount] at hsz
  have hrot1 := rotP_spec (w := w) (dir := dir.flip) (a := far) (b := m2) (c := m1)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 (hflip_in ▸ hnd_c) (hflip_in ▸ hpl_c) hc1 hc2 hz1 hz2
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBc)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child, mkPair_root] using hAc) hPc
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hBz)
    (by cases dir <;> simpa only [Side.flip, LevelMem.child] using hAz)
    hmFar hm2 hm1 (by omega) (by omega) (by omega) (by omega) (by omega)
  refine (ProgSpec.bind hrot1 ?_).weaken (C₁ := 36 + 36) (by decide) fun _ _ h => h
  rintro _ s₂ ⟨_, hfr2, hmod2, hm_z, hpl2, hid_pres⟩
  obtain ⟨hnil2, hown2, hmOut2, hp_eq2⟩ :=
    rot_double_mid_preserve hmod2 hpre.nil1 hpre.own1 (Nat.lt_succ_of_le hc2)
      (Nat.lt_succ_of_le hz2) hm2.root_lt_nodeCount (Nat.lt_succ_of_le hid2) hnd hmOut1 hpl1
  have hin_mid : (mkPair dir id outer (mkPair dir zid m1 (mkPair dir cid m2 far))).inorder =
      (mkPair dir id outer (mkPair dir cid (mkPair dir zid m1 m2) far)).inorder := by
    cases dir <;> simp [mkPair, NodeTree.inorder, List.append_assoc]
  obtain ⟨hidP2, hidOut2⟩ := parPreserved_child_outer hid1 hid_pres
  obtain ⟨_, _, hAz2, hBz2, _, _, _, _, hm1_2, hmc_2⟩ :=
    mkPair_matches_iff.mp (hflip_out ▸ hm_z)
  have hsz_o : outer.vertCount n + m1.vertCount n + (mkPair dir cid m2 far).vertCount n + 2 ≤
      4 * n + 32 := by
    rw [mkPair_vertCount]
    omega
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := m1) (c := mkPair dir cid m2 far)
    (hfr2 ▸ hpre.fr_s1) hpre.words hnil2 hown2 (hin_mid ▸ hnd)
    (parentLink_of_mem_eq_inorder hpl1 hin_mid (by simp [mkPair_root]) hp_eq2.left_eq
      hp_eq2.right_eq)
    hid1 hid2 hz1 hz2 (hidOut2.trans hOut1)
    (by simpa only [mkPair_root] using parentLink_child_inner hid1 hpl2)
    (hidP2.trans hP1) hAz2 hBz2 hmOut2 hm1_2 hmc_2 (by omega) (by omega)
    ((mkPair_ht dir cid m2 far).symm ▸ by omega) (by omega) hsz_o).weaken le_rfl ?_
  rintro res s₃ ⟨hres, hfr3, hmod3, hm_fin, hpl_fin, hpar_fin⟩
  refine ⟨hfr3.trans (hfr2.trans hpre.fr1),
    rebalance_onlyMod_double hpre.mod1 hmod2 hmod3 (by simp [mkPair_mem_inorder_iff])
      (by simp [mkPair_mem_inorder_iff]) (by simp [mkPair_mem_inorder_iff])
      (fun _ h => by simp [mkPair_mem_inorder_iff, h])
      (fun _ h => by simp [mkPair_mem_inorder_iff, h]),
    mkPair dir zid (mkPair dir id outer m1) (mkPair dir cid m2 far), ?_⟩
  simp only [hbig, true_or, ↓reduceIte]
  simp only [mkPair_balanced_iff, mkPair_ht] at hcb1 hcb2 hdiff hbig hmid_big ⊢
  exact ⟨⟨⟨hout_b, hm1_b, by omega, by omega⟩, ⟨hm2_b, hfar_b, by omega, by omega⟩,
      by omega, by omega⟩,
    (mkPair_rot_inorder dir id zid outer m1 _).trans hin_mid,
    (mkPair_root dir zid _ _).trans hres.symm, by omega, by omega,
    hm_fin, hpl_fin, ParPreserved.trans_eq hpre.par_eq (ParPreserved.trans_eq hp_eq2 hpar_fin)⟩

/-- Single-rotation case of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceSingle_spec {id par cid : ℕ} {dir : Side} {isLeft : Bool}
    {outer mid far : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hmid_b : mid.Balanced) (hfar_b : far.Balanced)
    (hcb1 : mid.ht ≤ far.ht + 1) (hcb2 : far.ht ≤ mid.ht + 1)
    (hdiff : (mkPair dir cid mid far).ht ≤ outer.ht + 2)
    (hbig : outer.ht + 1 < (mkPair dir cid mid far).ht)
    (hnot_mid : ¬far.ht < mid.ht)
    (hnd : (mkPair dir id outer (mkPair dir cid mid far)).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par
      (mkPair dir id outer (mkPair dir cid mid far)) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = cid)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : (mkPair dir cid mid far).Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht_hv : (mkPair dir cid mid far).ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + (mkPair dir cid mid far).vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) s₁ 72
      (RebalancePost base n ℓ par isLeft
        (mkPair dir id outer (mkPair dir cid mid far))
        outer.ht (mkPair dir cid mid far).ht s) := by
  obtain ⟨hc1, hc2, hAc, hBc, _, _, _, _, hmMid, hmFar⟩ := mkPair_matches_iff.mp hmHv1
  have hht_hv' : max mid.ht far.ht + 1 ≤ 3 * n + 7 := by simpa only [mkPair_ht] using hht_hv
  rw [mkPair_vertCount] at hsz
  refine (rotP_spec (w := w) (dir := dir) (a := outer) (b := mid) (c := far)
    hpre.fr_s1 hpre.words hpre.nil1 hpre.own1 hnd hpl1 hid1 hid2 hc1 hc2 hOut1 hHv1 hP1 hAc hBc
    hmOut1 hmMid hmFar (by omega) (by omega) (by omega) (by omega) (by omega)).weaken (by decide) ?_
  rintro res s₂ ⟨hres, hfr2, hmod2, hm_fin, hpl_fin, hpar_fin⟩
  refine ⟨hfr2.trans hpre.fr1,
    rebalance_onlyMod_single hpre.mod1 hmod2 (by simp [mkPair_mem_inorder_iff])
      (by simp [mkPair_mem_inorder_iff]) (fun _ h => by simp [mkPair_mem_inorder_iff, h]),
    mkPair dir cid (mkPair dir id outer mid) far, ?_⟩
  simp only [hbig, true_or, ↓reduceIte]
  simp only [mkPair_balanced_iff, mkPair_ht] at hcb1 hcb2 hdiff hbig hnot_mid ⊢
  exact ⟨⟨⟨hout_b, hmid_b, by omega, by omega⟩, hfar_b, by omega, by omega⟩,
    mkPair_rot_inorder dir id cid outer mid far,
    (mkPair_root dir cid _ far).trans hres.symm, by omega, by omega,
    hm_fin, hpl_fin, ParPreserved.trans_eq hpre.par_eq hpar_fin⟩

/-- Heavy-branch dispatcher of `rebalanceP`, unified across right-heavy (`dir = .left`) and
left-heavy (`dir = .right`) imbalances. -/
private theorem rebalanceHeavy_spec {id par : ℕ} {dir : Side} {isLeft : Bool}
    {outer hv : NodeTree} {s s₁ : Memory.State}
    (hpre : RebalancePre w base n ℓ id par s s₁)
    (hout_b : outer.Balanced) (hhv_b : hv.Balanced)
    (hdiff : hv.ht ≤ outer.ht + 2) (hbig : outer.ht + 1 < hv.ht)
    (hnd : (mkPair dir id outer hv).inorder.Nodup)
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) par (mkPair dir id outer hv) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hOut1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir id = outer.root)
    (hHv1 : (LevelMem.ofMem n base ℓ s₁.mem).child dir.flip id = hv.root)
    (hP1 : (LevelMem.ofMem n base ℓ s₁.mem).parent id = par)
    (hmOut1 : outer.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hmHv1 : hv.Matches n (LevelMem.ofMem n base ℓ s₁.mem) id)
    (hht_hv : hv.ht ≤ 3 * n + 7)
    (hsz : outer.vertCount n + hv.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (do
        let cL ← Memory.read (levelBase base n ℓ + hv.root)
        let cR ← Memory.read (levelBase base n ℓ + nodeCount n + hv.root)
        let hcL ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cL)
        let hcR ← Memory.read (levelBase base n ℓ + 3 * nodeCount n + cR)
        dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id hv.root hcL hcR) s₁ 76
      (RebalancePost base n ℓ par isLeft (mkPair dir id outer hv) outer.ht hv.ht s) := by
  cases hv with
  | nil => simp [NodeTree.ht] at hbig
  | node cid cA cB =>
    refine rebalance_read_child_hts (C := 72) hpre.fr_s1 hpre.nil1
      (Nat.lt_succ_of_le hmHv1.le_bound) hmHv1.left_eq hmHv1.right_eq hmHv1.left_matches
      hmHv1.right_matches ?_
    let mid : NodeTree := dir.pick cB cA
    let far : NodeTree := dir.pick cA cB
    have hhv_eq : NodeTree.node cid cA cB = mkPair dir cid mid far := by cases dir <;> rfl
    have hprog : dir.rebalanceTail (levelBase base n ℓ) (nodeCount n) n id cid cA.ht cB.ht =
        (if far.ht < mid.ht then do
          let _ ← dir.flip.rotProg ![levelBase base n ℓ, nodeCount n, n, cid]
          dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]
        else dir.rotProg ![levelBase base n ℓ, nodeCount n, n, id]) := by
      cases dir <;> rfl
    dsimp only [NodeTree.root]
    rw [hprog]
    rw [hhv_eq] at hhv_b hdiff hbig hnd hpl1 hmHv1 hht_hv hsz ⊢
    obtain ⟨hmid_b, hfar_b, hcb_d1, hcb_d2⟩ := (mkPair_balanced_iff dir cid mid far).mp hhv_b
    split_ifs with hmid_big
    · rcases hmid_def : mid with _ | ⟨zid, mA, mB⟩
      · simp [hmid_def, NodeTree.ht] at hmid_big
      · have hmid_eq : NodeTree.node zid mA mB =
            mkPair dir zid (dir.pick mB mA) (dir.pick mA mB) := by cases dir <;> rfl
        rw [hmid_def, hmid_eq] at hmid_b hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1
        rw [hmid_def, hmid_eq] at hmHv1 hht_hv hsz
        rw [hmid_eq]
        obtain ⟨hm1_b, hm2_b, hmb_d1, hmb_d2⟩ := (mkPair_balanced_iff ..).mp hmid_b
        exact rebalanceDouble_spec hpre hout_b hm1_b hm2_b hfar_b hmb_d1 hmb_d2
          hcb_d1 hcb_d2 hdiff hbig hmid_big hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1
          hmHv1 hht_hv hsz
    · exact rebalanceSingle_spec hpre hout_b hmid_b hfar_b hcb_d1 hcb_d2 hdiff hbig hmid_big
        hnd hpl1 hid1 hid2 hOut1 hHv1 hP1 hmOut1 hmHv1 hht_hv hsz

/-- Pure `Memory.State` specification of `rebalanceP` (`memoryCost ≤ 96`). -/
theorem rebalanceP_spec {id par : ℕ} {isLeft : Bool} {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hlb : l.Balanced) (hrb : r.Balanced)
    (hdiff_lr : l.ht ≤ r.ht + 2) (hdiff_rl : r.ht ≤ l.ht + 2)
    (hnd : (NodeTree.node id l r).inorder.Nodup)
    (hpl : ParentLink n (LevelMem.ofMem n base ℓ s.mem) par (.node id l r) isLeft)
    (hid1 : 1 ≤ id) (hid2 : id ≤ 3 * n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left id = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right id = r.root)
    (hP : (LevelMem.ofMem n base ℓ s.mem).parent id = par)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) id)
    (hht_l : l.ht ≤ 3 * n + 7) (hht_r : r.ht ≤ 3 * n + 7)
    (hsz : l.vertCount n + r.vertCount n + 2 ≤ 4 * n + 32) :
    ProgSpec w (rebalanceP ![levelBase base n ℓ, nodeCount n, n, id]) s 96
      (RebalancePost base n ℓ par isLeft (.node id l r) l.ht r.ht s) := by
  obtain ⟨hni_l, hni_r, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
  have hidN : id < nodeCount n := Nat.lt_succ_of_le hid2
  have hpar_ne_id : par ≠ id := fun h => by
    subst h
    exact hpl.not_mem (Nat.ne_of_gt hid1) (by simp [NodeTree.inorder])
  have hS_id : ∀ i ∈ [id], i < nodeCount n := List.forall_mem_singleton.mpr hidN
  dsimp only [rebalanceP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 12 + (4 + 76)) (by decide) (fun _ _ h => h)
    (ProgSpec.bind (recomputeNodeP_spec hfr hwords hnil hown hid1 hid2 hL hR hP hml hmr
      hni_l hni_r (by omega) (by omega) (by omega)) ?_)
  rintro _ s₁ ⟨hfr1, hmod1, hm1⟩
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS_id
    (by simp [(Nat.ne_of_gt hid1).symm]) hnil hown
  have hp_eq1 := hmod1.ofMem_eq_of_notMem hS_id (j := par) (by simp [hpar_ne_id])
  have hpl1 := parentLink_of_mem_eq_inorder hpl rfl rfl hp_eq1.left_eq hp_eq1.right_eq
  have hpre : RebalancePre w base n ℓ id par s s₁ :=
    ⟨hfr1 ▸ hfr, hfr1, hwords, hnil1, hown1, hmod1, hp_eq1.toStructEqAt⟩
  refine rebalance_read_child_hts (hfr1 ▸ hfr) hnil1 hidN hm1.left_eq hm1.right_eq
    hm1.left_matches hm1.right_matches ?_
  split_ifs with hRbig hLbig
  · exact rebalanceHeavy_spec (dir := .left) hpre hlb hrb hdiff_rl hRbig hnd hpl1 hid1 hid2
      hm1.left_eq hm1.right_eq hm1.parent_eq hm1.left_matches hm1.right_matches hht_r hsz
  · refine (rebalanceHeavy_spec (dir := .right) (outer := r) (hv := l) hpre
      hrb hlb hdiff_lr hLbig hnd hpl1 hid1 hid2 hm1.right_eq hm1.left_eq hm1.parent_eq
      hm1.right_matches hm1.left_matches hht_l (by omega)).weaken le_rfl fun _ _ hpost => ?_
    obtain ⟨t', hb', hin', hrt', hlo', hhi', hm', hpl', hpr'⟩ := hpost.exists_tree
    simp only [hLbig, true_or, ↓reduceIte] at hlo'
    rw [Nat.max_comm] at hlo' hhi'
    exact ⟨hpost.frontier_eq, hpost.onlyMod, t', hb', hin', hrt',
      by simpa only [hLbig, or_true, ↓reduceIte] using hlo', hhi', hm', hpl', hpr'⟩
  · refine ProgSpec.weaken (by decide) (fun _ _ h => h) (ProgSpec.pure ?_)
    exact ⟨hfr1, hmod1.mono (by simp [NodeTree.inorder]), .node id l r,
      ⟨hlb, hrb, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht],
      hm1, hpl1,
      ⟨fun _ => hp_eq1.parent_eq, fun _ => hp_eq1.height_eq, fun _ => hp_eq1.sz_eq,
        fun _ => hp_eq1.mask_eq,
        fun _ => by cases isLeft <;> simp [hp_eq1.left_eq, hp_eq1.right_eq]⟩⟩

end RebalanceVerification

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
