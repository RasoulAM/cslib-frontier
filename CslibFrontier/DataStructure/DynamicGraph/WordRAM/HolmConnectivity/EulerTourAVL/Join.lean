/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Rebalance

/-!
# Height-Linear AVL Tree Join (`joinP`)

Verified `Memory.Prog` implementation and canonical `Memory.Triple` specification for the
three-way AVL join `joinP`, combining two balanced AVL Euler-tour trees `tA` and `tB` around an
isolated middle node `m` in `O(1 + |h(tA) - h(tB)|)` memory operations.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.joinP`: joins balanced AVL trees `A` and `B`
  around isolated node `m`, returning the balanced root ID.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.joinP_spec`: `joinP` produces a balanced
  `NodeTree` with inorder `tA.inorder ++ [m] ++ tB.inorder` and height in
  `[max tA.ht tB.ht, max tA.ht tB.ht + 1]` in at most
  `105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations, modifying only nodes in
  `(NodeTree.node m tA tB).inorder`.

## Implementation notes

When `|tA.ht - tB.ht| ≤ 1`, `joinP` splices `m` directly via `joinLinkBlockP`. Otherwise, the
deeper tree is descended along its inner spine (`joinDescRStepP` / `joinDescLStepP`) until a
subtree of height at most `min + 1` is reached, `m` is spliced in, and the zipper is ascended
with `joinAscStepP` calling `rebalanceP`. Both deep-tree cases are unified by parameterizing the
proof over `Side`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementation -/

/-- Right-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescRStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + nodeN + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Left-spine descent step for `joinP` (`d.1 = (lb, nodeN, n, hTarget)`, state `(c, p, hc)`). -/
private def joinDescLStepP (d : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) :=
  let ((lb, nodeN, _, _), (cur, _, _)) := d
  do
  let nxt ← Memory.read (lb + cur)
  let hn ← Memory.read (lb + 3 * nodeN + nxt)
  pure (nxt, cur, hn)

/-- Rebalancing ascent step for `joinP` (`d.1 = ![lb, nodeN, n]`, state `(cur, lastRoot)`). -/
private def joinAscStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let nr ← rebalanceP ![env 0, env 1, env 2, cur]
  let gp ← Memory.read (env 0 + 2 * env 1 + nr)
  pure (gp, nr)

/-- Splice helper shared by all 3 branches of `joinP`: links `m`'s children `(L, R)` and parent
`par`, updates child parent pointers, and recomputes `m`'s metadata. -/
private def joinLinkBlockP (d : Fin 7 → ℕ) : Memory.Prog Unit := do
  Memory.write (d 0 + d 4) (d 3)
  Memory.write (d 0 + d 1 + d 4) (d 5)
  Memory.write (d 0 + 2 * d 1 + d 4) (d 6)
  let _ ← (if 0 < d 3 then Memory.write (d 0 + 2 * d 1 + d 3) (d 4) else pure ())
  let _ ← (if 0 < d 5 then Memory.write (d 0 + 2 * d 1 + d 5) (d 4) else pure ())
  recomputeNodeP ![d 0, d 1, d 2, d 4]

/-- `joinP ![lb, nodeN, n, A, m, B]`: joins balanced AVL trees `A` and `B` around isolated node `m`,
returning the new balanced root in `O(1 + |h(A) - h(B)|)` memory operations. -/
def joinP (d : Fin 6 → ℕ) : Memory.Prog ℕ := do
  let hA ← Memory.read (d 0 + 3 * d 1 + d 3)
  let hB ← Memory.read (d 0 + 3 * d 1 + d 5)
  if hB + 1 < hA then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescRStepP
      (d 0, d 1, d 2, hB + 1) (3 * d 2 + 1) (d 3, 0, hA)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, c, d 4, d 5, p]
    Memory.write (d 0 + d 1 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else if hA + 1 < hB then do
    let desc ← boundedWhile (fun (_, _, _, hT) (_, _, hc) => hT < hc) joinDescLStepP
      (d 0, d 1, d 2, hA + 1) (3 * d 2 + 1) (d 5, 0, hB)
    let (c, p, _) := desc
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, c, p]
    Memory.write (d 0 + p) (d 4)
    let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (p, p)
    pure asc.2
  else do
    joinLinkBlockP ![d 0, d 1, d 2, d 3, d 4, d 5, 0]
    pure (d 4)

private def Side.descStepP : Side → (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | .right => joinDescRStepP
  | .left => joinDescLStepP

/-! ## Local Zipper and Memory Helpers -/

section LocalHelpers

private def ctxIsLeft : List ZipperFrame → Bool
  | [] => true
  | f :: _ => f.side == .left

private def plugOrigHt : List ZipperFrame → ℕ → ℕ
  | [], h => h
  | f :: ctx, h => plugOrigHt ctx (max h f.sibling.ht + 1)

private theorem vertCount_eq_filter_inorder (n : ℕ) (u : NodeTree) :
    u.vertCount n = (u.inorder.filter fun i => 1 ≤ i ∧ i ≤ n).length := by
  induction u with
  | nil => rfl
  | node x _ _ ihl ihr =>
    simp only [NodeTree.vertCount, NodeTree.inorder, List.filter_append, List.length_append,
      List.filter_cons, List.filter_nil, ihl, ihr]
    by_cases hx : 1 ≤ x ∧ x ≤ n <;> simp [hx]

private theorem NodeTree.vertCount_le_of_nodup (n : ℕ) {t : NodeTree} (hnd : t.inorder.Nodup) :
    t.vertCount n ≤ n := by
  rw [vertCount_eq_filter_inorder, ← List.toFinset_card_of_nodup (hnd.filter _)]
  exact (Finset.card_le_card (t := Finset.Icc 1 n) fun x hx => Finset.mem_Icc.mpr
    (by simpa only [decide_eq_true_eq] using
      (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)).trans (by simp)

private theorem plug_inorder_congr (c : List ZipperFrame) {a b : NodeTree}
    (hab : a.inorder = b.inorder) : (plug c a).inorder = (plug c b).inorder := by
  induction c generalizing a b with
  | nil => exact hab
  | cons g _ ihc => rcases g with ⟨_ | _, _, _⟩ <;> exact ihc (by simp [NodeTree.inorder, hab])

private theorem plugOrigHt_eq_plug_ht (ctx : List ZipperFrame) (sub : NodeTree) :
    plugOrigHt ctx sub.ht = (plug ctx sub).ht := by
  induction ctx generalizing sub with
  | nil => rfl
  | cons f _ ih =>
    rcases f with ⟨_ | _, id, sib⟩
    · exact ih (.node id sub sib)
    · simpa only [plugOrigHt, plug, NodeTree.ht, Nat.max_comm] using ih (.node id sib sub)

private theorem le_plugOrigHt (ctx : List ZipperFrame) (h : ℕ) : h ≤ plugOrigHt ctx h := by
  induction ctx generalizing h with
  | nil => exact le_rfl
  | cons f _ ih => exact (Nat.le_succ_of_le (Nat.le_max_left ..)).trans (ih _)

private theorem vertCount_le_plug (n : ℕ) (ctx : List ZipperFrame) (u : NodeTree) :
    u.vertCount n ≤ (plug ctx u).vertCount n := by
  induction ctx generalizing u with
  | nil => exact le_rfl
  | cons f _ ih =>
    rcases f with ⟨_ | _, gid, gsib⟩
    · exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (ih (.node gid u gsib))
    · exact (Nat.le_add_left _ _).trans (ih (.node gid gsib u))

private theorem plug_inorder_uniform_side (m : ℕ) (side : Side) (ctx : List ZipperFrame)
    (u v : NodeTree) (hall : ∀ f ∈ ctx, f.side = side) :
    (plug ctx (.node m u v)).inorder =
      match side with
      | .right => (plug ctx u).inorder ++ [m] ++ v.inorder
      | .left => u.inorder ++ [m] ++ (plug ctx v).inorder := by
  induction ctx generalizing u v with
  | nil => cases side <;> rfl
  | cons f cs ih =>
    rcases f with ⟨fs, fid, sib⟩
    obtain rfl : fs = side := hall _ (List.mem_cons_self ..)
    have hcs : ∀ g ∈ cs, g.side = fs := fun g hg => hall g (List.mem_cons_of_mem _ hg)
    cases fs <;>
      exact (plug_inorder_congr cs (by simp [NodeTree.inorder, List.append_assoc])).trans
        (ih _ _ hcs)

private theorem LevelMem.linkBlock_fields {n m lr rr par : ℕ} {M₀ M₃ M₄ M₅ : LevelMem n}
    (hM3 : M₃ = ((M₀.setF 0 m lr).setF 1 m rr).setF 2 m par)
    (hM4 : M₄ = if lr = 0 then M₃ else M₃.setF 2 lr m)
    (hM5 : M₅ = if rr = 0 then M₄ else M₄.setF 2 rr m)
    (hl : m ≠ lr) (hr : m ≠ rr) :
    M₅.left m = lr ∧ M₅.right m = rr ∧ M₅.parent m = par := by
  refine ⟨?_, ?_, ?_⟩
  · change M₅.child .left m = lr
    rw [hM5, apply_ite_setF (·.child .left m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (·.child .left m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide), setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .left)
  · change M₅.child .right m = rr
    rw [hM5, apply_ite_setF (·.child .right m) (setF_child_ne_field (by decide)),
      hM4, apply_ite_setF (·.child .right m) (setF_child_ne_field (by decide)),
      hM3, setF_child_ne_field (by decide)]
    exact setF_child_self (dir := .right)
  · rw [hM5, apply_ite_setF (·.parent m) (setF_parent_ne_node hr),
      hM4, apply_ite_setF (·.parent m) (setF_parent_ne_node hl), hM3, setF_parent_self]

private theorem matches_setF3_of_notMem {n x v0 v1 v2 par : ℕ} {M : LevelMem n} {t : NodeTree}
    (hx : x ∉ t.inorder) (hm : t.Matches n M par) :
    t.Matches n (((M.setF 0 x v0).setF 1 x v1).setF 2 x v2) par :=
  LevelMem.matches_setF_of_notMem (by decide) hx
    (LevelMem.matches_setF_of_notMem (by decide) hx
      (LevelMem.matches_setF_of_notMem (by decide) hx hm))

private theorem onlyModNodes_set3_ofMem {base n ℓ x v0 v1 v2 : ℕ} {m : ℕ → ℕ}
    (hxN : x < nodeCount n) :
    LevelMem.ofMem n base ℓ
      (Function.update (Function.update (Function.update m
        (levelBase base n ℓ + x) v0)
        (levelBase base n ℓ + nodeCount n + x) v1)
        (levelBase base n ℓ + 2 * nodeCount n + x) v2) =
      (((LevelMem.ofMem n base ℓ m).setF 0 x v0).setF 1 x v1).setF 2 x v2 := by
  have h0 : LevelMem.ofMem n base ℓ (Function.update m (levelBase base n ℓ + x) v0) =
      (LevelMem.ofMem n base ℓ m).setF 0 x v0 := by
    simpa only [Nat.zero_mul, Nat.add_zero] using
      LevelMem.ofMem_update_field (k := 0) (by decide) hxN
  have h1 : LevelMem.ofMem n base ℓ (Function.update
      (Function.update m (levelBase base n ℓ + x) v0) (levelBase base n ℓ + nodeCount n + x) v1) =
      ((LevelMem.ofMem n base ℓ m).setF 0 x v0).setF 1 x v1 := by
    rw [← h0]
    simpa only [Nat.one_mul] using LevelMem.ofMem_update_field (k := 1) (by decide) hxN
  rw [LevelMem.ofMem_update_field (by decide) hxN, h1]

private theorem joinAscInv_to_parentLink {n fid oh : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {curTree : NodeTree}
    (hnd : (plug ctx curTree).inorder.Nodup)
    (hpos : ∀ i ∈ curTree.inorder, 1 ≤ i) (hrt : curTree.root = fid)
    (hinv : JoinAscInv n M ctx fid oh) :
    ParentLink n M (ctxParent ctx) curTree (ctxIsLeft ctx) := by
  cases ctx with
  | nil =>
    exact ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd
    rcases g with ⟨gs, gid, gsib⟩
    refine ⟨fun _ => hinv.pos, fun _ => hinv.le_bound,
      fun _ h => hdisj gid h (by simp [zipperNodes]),
      fun _ => by
        cases gs <;> simpa [ctxIsLeft, ctxParent, LevelMem.child, hrt] using hinv.child_eq,
      fun _ hf => ?_⟩
    cases gs with
    | left => simp [ctxIsLeft] at hf
    | right =>
      intro hmem
      have hL : M.left gid = gsib.root := hinv.sib_eq
      cases gsib with
      | nil =>
        exact Nat.not_succ_le_zero 0 (by simpa [ctxParent, hL, NodeTree.root] using hpos _ hmem)
      | node gsid _ _ =>
        exact hdisj gsid (by simpa [ctxParent, hL, NodeTree.root] using hmem)
          (by simp [zipperNodes, NodeTree.inorder])

end LocalHelpers

/-! ## Verification of Ascent, Descent, and Splice Phases -/

section JoinVerification

variable {w base n ℓ : ℕ}

private theorem joinAscInv_after_rebalance {fid oh' : ℕ}
    {ctx' : List ZipperFrame} {curTree t₁ : NodeTree} {m₁ m₂ : ℕ → ℕ}
    (hnd' : (plug ctx' curTree).inorder.Nodup)
    (hmod1 : OnlyModNodes base n ℓ (curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)) m₁ m₂)
    (hS1_sub : ∀ i ∈ curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0), i < nodeCount n)
    (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx' fid oh')
    (hpl1 : ParentLink n (LevelMem.ofMem n base ℓ m₂) (ctxParent ctx') t₁ (ctxIsLeft ctx'))
    (hpres1 : ParPreserved (LevelMem.ofMem n base ℓ m₁) (LevelMem.ofMem n base ℓ m₂)
      (ctxParent ctx') (ctxIsLeft ctx')) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx' t₁.root oh' := by
  cases ctx' with
  | nil => trivial
  | cons g ctx'' =>
    have hdisj := disjoint_sub_zipperNodes hnd'
    rcases g with ⟨gs, gid, gsib⟩
    have hgid0 : gid ≠ 0 := Nat.ne_of_gt hinv'.pos
    have hnd_p : (plug ctx'' (mkPair gs gid curTree gsib)).inorder.Nodup :=
      plug_cons ⟨gs, gid, gsib⟩ ctx'' curTree ▸ hnd'
    have hnotS (i : ℕ) (hiz : i ∈ zipperNodes (⟨gs, gid, gsib⟩ :: ctx'')) (hne : i ≠ gid) :
        i ∉ curTree.inorder ++ [ctxParent (⟨gs, gid, gsib⟩ :: ctx'')].filter (· ≠ 0) :=
      fun hiS => (List.mem_append.mp hiS).elim (fun hc => hdisj i hc hiz)
        fun hp => hne (List.mem_singleton.mp (List.mem_filter.mp hp).1)
    have hpe := hpl1.child_eq hgid0
    have hother := hpres1.otherChild_eq hgid0
    exact ⟨hinv'.pos, hinv'.le_bound, hinv'.sib_balanced, hinv'.orig_le_sib_succ,
      hinv'.sib_le_orig_succ,
      by cases gs <;> simpa [ctxIsLeft, ctxParent, LevelMem.child] using hpe,
      by cases gs <;> exact hother.trans hinv'.sib_eq,
      (hpres1.parent_eq hgid0).trans hinv'.parent_eq,
      hmod1.preserves_tree hS1_sub
        (fun i hi => hnotS i (by simp [zipperNodes, hi]) fun h =>
          ((mkPair_nodup_iff gs gid curTree gsib).mp (nodup_of_plug hnd_p)).2.1 (h ▸ hi))
        hinv'.sib_matches,
      joinAscInv_pres hS1_sub hmod1
        (fun i hi => hnotS i (by simp [zipperNodes, hi]) fun h =>
          disjoint_sub_zipperNodes hnd_p gid
            ((mkPair_mem_inorder_iff ..).mpr (Or.inr (Or.inl rfl))) (h ▸ hi))
        hinv'.tail⟩

/-- Single ascent step of `joinAscStepP` on frame `⟨side, fid, sib⟩`, calling `rebalanceP` and
reading the new root's parent (`memoryCost ≤ 97`). -/
private theorem joinAscStepP_spec {fid oh lastR : ℕ} {side : Side}
    {sib sub : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hsb : sub.Balanced) (hlo : oh ≤ sub.ht) (hhi : sub.ht ≤ oh + 1)
    (hnd : (plug (⟨side, fid, sib⟩ :: ctx') sub).inorder.Nodup)
    (hht_lim : plugOrigHt (⟨side, fid, sib⟩ :: ctx') oh ≤ 3 * n + 6)
    (hsz_lim : (plug (⟨side, fid, sib⟩ :: ctx') sub).vertCount n + 2 ≤ 4 * n + 32)
    (hm : sub.Matches n (LevelMem.ofMem n base ℓ s.mem) fid)
    (hinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, fid, sib⟩ :: ctx') sub.root oh) :
    ProgSpec w (joinAscStepP (![levelBase base n ℓ, nodeCount n, n], (fid, lastR))) s 97
      fun q s₁ =>
        s₁.frontier = s.frontier ∧
        OnlyModNodes base n ℓ
          ((mkPair side fid sub sib).inorder ++ [ctxParent ctx'].filter (· ≠ 0)) s.mem s₁.mem ∧
        ∃ t₁ : NodeTree,
          q = (ctxParent ctx', t₁.root) ∧ t₁.Balanced ∧
          t₁.inorder = (mkPair side fid sub sib).inorder ∧
          max oh sib.ht + 1 ≤ t₁.ht ∧ t₁.ht ≤ max oh sib.ht + 1 + 1 ∧
          t₁.Matches n (LevelMem.ofMem n base ℓ s₁.mem) (ctxParent ctx') ∧
          ParentLink n (LevelMem.ofMem n base ℓ s₁.mem) (ctxParent ctx') t₁ (ctxIsLeft ctx') ∧
          ParPreserved (LevelMem.ofMem n base ℓ s.mem) (LevelMem.ofMem n base ℓ s₁.mem)
            (ctxParent ctx') (ctxIsLeft ctx') := by
  set curTree := mkPair side fid sub sib
  let tl : NodeTree := side.pick sib sub
  let tr : NodeTree := side.pick sub sib
  have hcur_eq : curTree = .node fid tl tr := by cases side <;> rfl
  have hplug_eq := plug_cons ⟨side, fid, sib⟩ ctx' sub
  have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
  have ⟨hLf, hRf, hml, hmr⟩ :
      (LevelMem.ofMem n base ℓ s.mem).left fid = tl.root ∧
      (LevelMem.ofMem n base ℓ s.mem).right fid = tr.root ∧
      tl.Matches n (LevelMem.ofMem n base ℓ s.mem) fid ∧
      tr.Matches n (LevelMem.ofMem n base ℓ s.mem) fid := by
    cases side
    exacts [⟨hinv.child_eq, hinv.sib_eq, hm, hinv.sib_matches⟩,
      ⟨hinv.sib_eq, hinv.child_eq, hinv.sib_matches, hm⟩]
  have hoh_b : max oh sib.ht + 1 ≤ 3 * n + 6 := (le_plugOrigHt ctx' _).trans hht_lim
  have hvc_cur : tl.vertCount n + tr.vertCount n + 2 ≤ 4 * n + 32 := by
    have hvc := (Nat.add_le_add_right (vertCount_le_plug n ctx' curTree) 2).trans
      (hplug_eq ▸ hsz_lim)
    rw [hcur_eq] at hvc
    simp only [NodeTree.vertCount] at hvc
    split_ifs at hvc <;> omega
  have hpl_cur : ParentLink n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx')
      (.node fid tl tr) (ctxIsLeft ctx') :=
    hcur_eq ▸ joinAscInv_to_parentLink hnd' (fun i hi => by
      rcases (mkPair_mem_inorder_iff ..).mp hi with ha | rfl | hb
      exacts [(hm.mem_bounds ha).1, hinv.pos, (hinv.sib_matches.mem_bounds hb).1])
      (mkPair_root ..) hinv.tail
  have h1 := hinv.orig_le_sib_succ
  have h2 := hinv.sib_le_orig_succ
  have hsib_b := hinv.sib_balanced
  dsimp only [joinAscStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 96 + (1 + 0)) (by decide) (fun _ _ h => h)
    (ProgSpec.bind (rebalanceP_spec hfr hwords hnil hown
      (by cases side <;> assumption) (by cases side <;> assumption)
      (by cases side <;> dsimp only [tl, tr, Side.pick] <;> omega)
      (by cases side <;> dsimp only [tl, tr, Side.pick] <;> omega)
      (hcur_eq ▸ nodup_of_plug hnd') hpl_cur hinv.pos hinv.le_bound hLf hRf hinv.parent_eq hml hmr
      (by cases side <;> dsimp only [tl, Side.pick] <;> omega)
      (by cases side <;> dsimp only [tr, Side.pick] <;> omega) hvc_cur) ?_)
  rintro nr s₁ ⟨hfr1, hmod1, t₁, hb1, hin1, hrt1, hlo1, hhi1, hm1, hpl1, hpres1⟩
  have hnrN : nr < nodeCount n := hrt1 ▸ hm1.root_lt_nodeCount
  refine ProgSpec.read_bind (field_addr_lt_frontier (hfr1 ▸ hfr) 2 (by decide) nr hnrN) ?_
  cases t₁ with
  | nil => simp [NodeTree.inorder] at hin1
  | node y _ _ =>
    obtain rfl : y = nr := hrt1
    rw [mem_parent_of_ofMem hnrN hm1.parent_eq]
    rw [← hcur_eq] at hmod1 hin1
    refine ProgSpec.pure ⟨hfr1, hmod1, _, rfl, hb1, hin1, ?_,
      by cases side <;> dsimp only [tl, tr, Side.pick] at hhi1 ⊢ <;> omega, hm1, hpl1, hpres1⟩
    cases side <;> simp only [tl, tr, Side.pick] at hlo1 ⊢ <;> split_ifs at hlo1 <;> omega

/-- Rebalancing ascent loop of `joinP`: walks `ctx` upward calling `rebalanceP`, restoring a
balanced tree with height in `[plugOrigHt ctx oh, plugOrigHt ctx oh + 1]` in `≤ 97 * ctx.length`
memory operations. -/
private theorem joinAscLoop_spec (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (sub : NodeTree) (oh lastR : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      sub.Balanced → oh ≤ sub.ht → sub.ht ≤ oh + 1 →
      (plug ctx sub).inorder.Nodup →
      plugOrigHt ctx oh ≤ 3 * n + 6 →
      (plug ctx sub).vertCount n + 2 ≤ 4 * n + 32 →
      sub.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx sub.root oh →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.1) joinAscStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (ctxParent ctx, lastR)) s (97 * ctx.length)
        fun res s' =>
        res.1 = 0 ∧
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (plug ctx sub).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (plug ctx sub).inorder ∧
          (if ctx = [] then t' = sub ∧ res.2 = lastR else t'.root = res.2) ∧
          plugOrigHt ctx oh ≤ t'.ht ∧ t'.ht ≤ plugOrigHt ctx oh + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro _ sub oh lastR s _ _ _ _ hsb hlo hhi _ _ _ hm _
    dsimp only [ctxParent]
    rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.1) _ _ _ _ (by simp)]
    exact ProgSpec.pure ⟨rfl, rfl, OnlyModNodes.refl s.mem, sub, hsb, rfl, ⟨rfl, rfl⟩, hlo, hhi, hm⟩
  | cons f ctx' ih =>
    intro fuel sub oh lastR s hle hfr hnil hown hsb hlo hhi hnd hht_lim hsz_lim hm hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      rcases f with ⟨side, fid, sib⟩
      set curTree := mkPair side fid sub sib
      have hplug_eq := plug_cons ⟨side, fid, sib⟩ ctx' sub
      have hnd' : (plug ctx' curTree).inorder.Nodup := hplug_eq ▸ hnd
      dsimp only [ctxParent]
      refine ProgSpec.weaken (C₁ := 97 + 97 * ctx'.length)
        (by simp [Nat.mul_succ, Nat.add_comm]) (fun _ _ h => h)
        (ProgSpec.boundedWhile_pos (show 0 < fid from hinv.pos) ?_)
      refine ProgSpec.bind (joinAscStepP_spec (lastR := lastR) hfr hwords hnil hown
        hsb hlo hhi hnd hht_lim hsz_lim hm hinv) ?_
      rintro q s₁ ⟨hfr1, hmod1, t₁, hq, hb1, hin1, hlo1, hhi1, hm1, hpl1, hpres1⟩
      subst hq
      set S₁ := curTree.inorder ++ [ctxParent ctx'].filter (· ≠ 0)
      have hS1_b (i : ℕ) (hi : i ∈ S₁) : 1 ≤ i ∧ i ≤ 3 * n :=
        (List.mem_append.mp hi).elim (fun hc => hm1.mem_bounds (hin1.symm ▸ hc)) fun hp => by
          rcases ctx' with _ | ⟨_, _⟩
          · simp [ctxParent] at hp
          · exact List.mem_singleton.mp (List.mem_filter.mp hp).1 ▸
              ⟨hinv.tail.pos, hinv.tail.le_bound⟩
      have hS1_sub : ∀ i ∈ S₁, i < nodeCount n := fun i hi => Nat.lt_succ_of_le (hS1_b i hi).2
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hS1_sub
        (fun h => Nat.not_succ_le_zero 0 (hS1_b 0 h).1) hnil hown
      have hplug_in_eq := plug_inorder_congr ctx' hin1
      have hvc_eq : (plug ctx' t₁).vertCount n = (plug ctx' curTree).vertCount n := by
        rw [vertCount_eq_filter_inorder, vertCount_eq_filter_inorder, hplug_in_eq]
      refine (ih fuel' t₁ (max oh sib.ht + 1) t₁.root s₁ (Nat.le_of_succ_le_succ hle) (hfr1 ▸ hfr)
        hnil1 hown1 hb1 hlo1 hhi1 (hplug_in_eq ▸ hnd') hht_lim (hvc_eq ▸ hplug_eq ▸ hsz_lim) hm1
        (joinAscInv_after_rebalance hnd' hmod1 hS1_sub hinv.tail hpl1 hpres1)).weaken le_rfl ?_
      rintro res s₂ ⟨hz2, hfr2, hmod2, t₂, hb2, hin2, hrt2, hlo2, hhi2, hm2⟩
      refine ⟨hz2, hfr2.trans hfr1, ?_, t₂, hb2,
        hin2.trans (hplug_in_eq.trans (congrArg NodeTree.inorder hplug_eq.symm)), ?_,
        hlo2, hhi2, hm2⟩
      · rw [hplug_eq]
        refine (hmod1.trans hmod2).mono fun i hi => (List.mem_append.mp hi).elim (fun h1 =>
          (List.mem_append.mp h1).elim (fun hc => (mem_plug_inorder_iff ..).mpr (Or.inl hc))
            fun hp => ?_) (hplug_in_eq ▸ ·)
        rcases ctx' with _ | ⟨⟨_, gid, _⟩, _⟩
        · simp [ctxParent] at hp
        · exact List.mem_singleton.mp (List.mem_filter.mp hp).1 ▸
            (mem_plug_inorder_iff _ curTree gid).mpr (Or.inr (by simp [zipperNodes]))
      · simp only [List.cons_ne_nil, ↓reduceIte]
        split_ifs at hrt2
        · exact hrt2.1 ▸ hrt2.2.symm
        · exact hrt2

/-- Single read-only step of `joinDescRStepP` / `joinDescLStepP`. -/
private theorem joinDescStep_spec {hT x par : ℕ} (side : Side) {l r : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hxN : x < nodeCount n)
    (hL : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hR : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    ProgSpec w (side.descStepP ((levelBase base n ℓ, nodeCount n, n, hT),
        (x, par, (NodeTree.node x l r).ht))) s 2
      (fun q s₁ => q = ((side.pick r l).root, x, (side.pick r l).ht) ∧ s₁ = s) := by
  cases side
  · refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h)
      (ProgSpec.read_bind (by simpa only [Nat.zero_mul, Nat.add_zero] using
        field_addr_lt_frontier hfr 0 (by decide) x hxN) ?_)
    rw [mem_left_of_ofMem hxN hL]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) l.root hml.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hml]
    exact ProgSpec.pure ⟨rfl, rfl⟩
  · refine ProgSpec.weaken (C₁ := 1 + (1 + 0)) (by decide) (fun _ _ h => h)
      (ProgSpec.read_bind (by simpa only [Nat.one_mul] using
        field_addr_lt_frontier hfr 1 (by decide) x hxN) ?_)
    rw [mem_right_of_ofMem hxN hR]
    refine ProgSpec.read_bind
      (field_addr_lt_frontier hfr 3 (by decide) r.root hmr.root_lt_nodeCount) ?_
    rw [mem_height_of_matches hnil hmr]
    exact ProgSpec.pure ⟨rfl, rfl⟩

/-- Spine descent loop of `joinP`, unified over right-spine (`side = .right`) and left-spine
(`side = .left`) traversal (`memoryCost ≤ 2 * (t.ht - hT)`). -/
private theorem joinDescLoop_spec {hT : ℕ} {s : Memory.State} (side : Side)
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (fuel : ℕ) (t : NodeTree) (ctx : List ZipperFrame),
      t.ht < fuel → t.Balanced →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx) →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx t.root t.ht →
      (∀ f ∈ ctx, f.side = side) →
      (ctx = [] ∨ hT ≤ t.ht + 1) →
      ProgSpec w (boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc)
        side.descStepP (levelBase base n ℓ, nodeCount n, n, hT) fuel
        (t.root, ctxParent ctx, t.ht)) s (2 * (t.ht - hT)) fun res s' =>
        s' = s ∧ ∃ c ctx',
          c.Balanced ∧ c.ht ≤ hT ∧ (∀ f ∈ ctx', f.side = side) ∧
          ((ctx ≠ [] ∨ hT < t.ht) → ctx' ≠ [] ∧ hT ≤ c.ht + 1) ∧
          res.1 = c.root ∧ res.2.1 = ctxParent ctx' ∧
          ctx'.length ≤ ctx.length + (t.ht - hT) ∧
          plug ctx' c = plug ctx t ∧
          c.Matches n (LevelMem.ofMem n base ℓ s.mem) (ctxParent ctx') ∧
          JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx' c.root c.ht := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)
  | succ fuel' ih =>
    intro t ctx hlt hb hm hinv hall hlow
    by_cases hgt : hT < t.ht
    · cases t with
      | nil => simp [NodeTree.ht] at hgt
      | node x l r =>
        obtain ⟨hbl, hbr, hbd⟩ := hb
        let child : NodeTree := side.pick r l
        let sib : NodeTree := side.pick l r
        dsimp only [NodeTree.root]
        refine ProgSpec.weaken (C₁ := 2 + 2 * (child.ht - hT))
          (by cases side <;> simp [child, Side.pick, NodeTree.ht] at hgt ⊢ <;> omega)
          (fun _ _ h => h) (ProgSpec.boundedWhile_pos hgt ?_)
        refine (joinDescStep_spec side hfr hnil (Nat.lt_succ_of_le hm.le_bound) hm.left_eq
          hm.right_eq hm.left_matches hm.right_matches).bind fun q s₁ ⟨hq, hs1⟩ => ?_
        subst hq hs1
        have hht_eq : (NodeTree.node x l r).ht = max l.ht r.ht + 1 := rfl
        have hml := hm.left_matches
        have hmr := hm.right_matches
        refine (ih child (⟨side, x, sib⟩ :: ctx)
          (by cases side <;> simp only [child, Side.pick, NodeTree.ht] at hlt ⊢ <;> omega)
          (by cases side <;> dsimp only [child, Side.pick] <;> assumption)
          (by cases side <;> dsimp only [child, Side.pick, ctxParent] <;> assumption)
          ⟨hm.pos, hm.le_bound, by cases side <;> dsimp only [sib, Side.pick] <;> assumption,
            by cases side <;> simp only [child, sib, Side.pick] <;> omega,
            by cases side <;> simp only [child, sib, Side.pick] <;> omega,
            by cases side <;> simp [child, Side.pick, LevelMem.child, hm.left_eq, hm.right_eq],
            by cases side <;>
                 simp [sib, Side.pick, LevelMem.child, Side.flip, hm.left_eq, hm.right_eq],
            hm.parent_eq,
            by cases side <;> dsimp only [sib, Side.pick] <;> assumption,
            by cases side <;> simpa only [child, sib, Side.pick, NodeTree.root, NodeTree.ht,
              Nat.max_comm] using hinv⟩
          (List.forall_mem_cons.mpr ⟨rfl, hall⟩)
          (Or.inr (by cases side <;> simp only [child, Side.pick] <;> omega))).weaken le_rfl ?_
        rintro res _ ⟨hs', c, ctx', hcb, hcle, hall'', hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
        exact ⟨hs', c, ctx', hcb, hcle, hall'', fun _ => hgt_c (Or.inl (List.cons_ne_nil _ _)),
          hr1, hr2,
          by cases side <;>
               simp only [child, Side.pick, List.length_cons, NodeTree.ht] at hlen hgt ⊢ <;> omega,
          by cases side <;> exact hplg, hcm, hci⟩
    · rw [boundedWhile_of_not
        (fun (e : ℕ × ℕ × ℕ × ℕ) (st : ℕ × ℕ × ℕ) => e.2.2.2 < st.2.2) _ _ _ _ hgt]
      exact ProgSpec.weaken (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, t, ctx, hb, by omega, hall, fun h => by
          have hcne : ctx ≠ [] := h.elim id fun h' => absurd h' hgt
          exact ⟨hcne, hlow.elim (fun h0 => absurd h0 hcne) id⟩,
          rfl, rfl, Nat.le_add_right _ _, rfl, hm, hinv⟩)

/-- Shared splice block inside `joinP`: wires `m`'s children `(tL, tR)` and parent `par`, updates
children's parent pointers, and recomputes `m`'s metadata (`memoryCost ≤ 17`). -/
private theorem joinLinkBlock_spec {m par parL parR : ℕ} {tL tR : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hpar : par ≤ 3 * n)
    (hnd : (NodeTree.node m tL tR).inorder.Nodup)
    (hml : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) parL)
    (hmr : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) parR)
    (hhl : tL.ht ≤ 3 * n + 8) (hhr : tR.ht ≤ 3 * n + 8)
    (hsz : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32) :
    ProgSpec w (joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, tL.root, m, tR.root, par])
      s 17 fun _ s' =>
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ ([m, tL.root, tR.root].filter (· ≠ 0)) s.mem s'.mem ∧
      (NodeTree.node m tL tR).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  obtain ⟨hnm_l, hnm_r, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp hnd
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hlN := hml.root_lt_nodeCount
  have hrN := hmr.root_lt_nodeCount
  have hl_le : tL.root ≤ 3 * n := Nat.le_of_lt_succ hlN
  have hr_le : tR.root ≤ 3 * n := Nat.le_of_lt_succ hrN
  have hlt := field_addr_lt_frontier hfr
  dsimp only [joinLinkBlockP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set S := [m, tL.root, tR.root].filter (· ≠ 0)
  have hmS : m ∈ S := by simp [S, Nat.ne_of_gt hm1]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + 12))))) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) m hmN)
    (hwords.of_le (by omega)) ?_
  refine ProgSpec.write_bind (by simpa only [Nat.one_mul] using hlt 1 (by decide) m hmN)
    (hwords.of_le (by omega)) ?_
  refine ProgSpec.write_bind (hlt 2 (by decide) m hmN) (by fits) ?_
  have hM3 := onlyModNodes_set3_ofMem (base := base) (n := n) (ℓ := ℓ) (v0 := tL.root)
    (v1 := tR.root) (v2 := par) (m := s.mem) hmN
  have hmod3 : OnlyModNodes base n ℓ S s.mem
      (Function.update (Function.update (Function.update s.mem
        (levelBase base n ℓ + m) tL.root)
        (levelBase base n ℓ + nodeCount n + m) tR.root)
        (levelBase base n ℓ + 2 * nodeCount n + m) par) :=
    onlyModNodes_write3.mono fun _ hi => List.mem_singleton.mp hi ▸ hmS
  refine ProgSpec.bind (setRootParent_spec (S := S) hfr (by fits) hnd_l
    (hM3 ▸ matches_setF3_of_notMem hnm_l hml) (fun h => by simp [S, h])) ?_
  rintro _ s₄ ⟨hfr4, hmodL, hM4, hml4⟩
  refine ProgSpec.bind (setRootParent_spec (S := S) (hfr4 ▸ hfr) (by fits) hnd_r
    (setRootParent_preserves_disj hM4 hl_r (hM3 ▸ matches_setF3_of_notMem hnm_r hmr))
    (fun h => by simp [S, h])) ?_
  rintro _ s₅ ⟨hfr5, hmodR, hM5, hmr5⟩
  have hmod5 : OnlyModNodes base n ℓ S s.mem s₅.mem :=
    ((hmod3.trans hmodL).trans hmodR).mono (by simp)
  have hS_sub : ∀ i ∈ S, i < nodeCount n := by simp [S, hmN, hlN, hrN]
  obtain ⟨hnil5, hown5⟩ := hmod5.preserves_nilZero_ownMask hS_sub (by simp [S]) hnil hown
  have hne_lm : m ≠ tL.root := fun h => hnm_l (h ▸ root_mem_inorder_of_ne_zero (by omega))
  have hne_rm : m ≠ tR.root := fun h => hnm_r (h ▸ root_mem_inorder_of_ne_zero (by omega))
  obtain ⟨hL5, hR5, hP5⟩ := LevelMem.linkBlock_fields hM3 hM4 hM5 hne_lm hne_rm
  exact (recomputeNodeP_spec (w := w) (par := par) (hfr5 ▸ hfr4 ▸ hfr) hwords hnil5 hown5 hm1 hm2
    hL5 hR5 hP5 (setRootParent_preserves_disj hM5 (fun i h1 h2 => hl_r i h2 h1) hml4) hmr5
    hnm_l hnm_r hhl hhr hsz).weaken le_rfl fun _ _ ⟨hfr6, hmod6, hm6⟩ =>
      ⟨hfr6.trans (hfr5.trans hfr4),
        (hmod5.trans hmod6).mono fun _ hi =>
          (List.mem_append.mp hi).elim id fun h => List.mem_singleton.mp h ▸ hmS, hm6⟩

private theorem joinAscInv_set_child {m p oldR oh : ℕ} {side : Side}
    {sib tL tR : NodeTree} {ctx' : List ZipperFrame} {m₂ m₃ : ℕ → ℕ}
    (hpN : p < nodeCount n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup)
    (hinv2 : JoinAscInv n (LevelMem.ofMem n base ℓ m₂) (⟨side, p, sib⟩ :: ctx') oldR oh)
    (hu : LevelMem.ofMem n base ℓ m₃ = (LevelMem.ofMem n base ℓ m₂).setF side.field p m)
    (hu_mod : OnlyModNodes base n ℓ [p] m₂ m₃) :
    JoinAscInv n (LevelMem.ofMem n base ℓ m₃) (⟨side, p, sib⟩ :: ctx') m oh := by
  have hnd_p : (plug ctx' (mkPair side p (.node m tL tR) sib)).inorder.Nodup :=
    plug_cons ⟨side, p, sib⟩ ctx' (.node m tL tR) ▸ hnd_all
  have hp_nsib : p ∉ sib.inorder := ((mkPair_nodup_iff side p _ sib).mp (nodup_of_plug hnd_p)).2.1
  have hp_nc' : ∀ i ∈ zipperNodes ctx', i ∉ [p] := fun i hi hip =>
    disjoint_sub_zipperNodes hnd_p i
      ((mkPair_mem_inorder_iff side p i _ sib).mpr
        (Or.inr (Or.inl (List.mem_singleton.mp hip)))) hi
  exact ⟨hinv2.pos, hinv2.le_bound, hinv2.sib_balanced, hinv2.orig_le_sib_succ,
    hinv2.sib_le_orig_succ, hu ▸ LevelMem.setF_child_self,
    (hu ▸ LevelMem.setF_child_ne_field side.flip_field_ne.symm).trans hinv2.sib_eq,
    (hu ▸ LevelMem.setF_parent_ne_field (Nat.ne_of_lt side.field_lt_two)).trans hinv2.parent_eq,
    hu ▸ LevelMem.matches_setF_of_notMem (by cases side <;> decide) hp_nsib hinv2.sib_matches,
    joinAscInv_pres (List.forall_mem_singleton.mpr hpN) hu_mod hp_nc' hinv2.tail⟩

/-- Links `m` to `(tL, tR)` with parent `p` and attaches `p`'s `side`-child pointer to `m`,
establishing the ascent loop preconditions (`memoryCost ≤ 18`). -/
private theorem joinP_splice_link_spec {m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hhtA : tA.ht ≤ 3 * n) (hhtB : tB.ht ≤ 3 * n)
    (hnd_all : (plug (⟨side, p, sib⟩ :: ctx')
      (.node m (side.pick c tA) (side.pick tB c))).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    ProgSpec w (do
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, (side.pick c tA).root, m,
          (side.pick tB c).root, p]
        Memory.write (side.pick (levelBase base n ℓ + nodeCount n + p) (levelBase base n ℓ + p)) m)
      s 18 fun _ s₃ =>
        s₃.frontier = s.frontier ∧
        OnlyModNodes base n ℓ
          (p :: [m, (side.pick c tA).root, (side.pick tB c).root].filter (· ≠ 0)) s.mem s₃.mem ∧
        (LevelMem.ofMem n base ℓ s₃.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₃.mem).ownMask i ≤ 3) ∧
        (NodeTree.node m (side.pick c tA) (side.pick tB c)).Matches n
          (LevelMem.ofMem n base ℓ s₃.mem) p ∧
        JoinAscInv n (LevelMem.ofMem n base ℓ s₃.mem) (⟨side, p, sib⟩ :: ctx') m c.ht := by
  set tL := side.pick c tA
  set tR := side.pick tB c
  set addr := side.pick (levelBase base n ℓ + nodeCount n + p) (levelBase base n ℓ + p)
  have hnd_m : (NodeTree.node m tL tR).inorder.Nodup := nodup_of_plug hnd_all
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hci.le_bound
  have hmN : m < nodeCount n := Nat.lt_succ_of_le hm2
  have hht_c : c.ht ≤ (side.pick tA tB).ht := hplg ▸ ht_le_plug_ht (⟨side, p, sib⟩ :: ctx') c
  have hvc_m : tL.vertCount n + tR.vertCount n + 1 ≤ 4 * n + 32 := by
    have hvc := NodeTree.vertCount_le_of_nodup n hnd_m
    simp only [NodeTree.vertCount] at hvc
    split_ifs at hvc <;> omega
  refine ProgSpec.weaken (C₁ := 17 + 1) (by decide) (fun _ _ h => h)
    (ProgSpec.bind (joinLinkBlock_spec (w := w) (m := m) (par := p)
      (parL := side.pick p 0) (parR := side.pick 0 p)
      hfr hwords hnil hown hm1 hm2 hci.le_bound hnd_m
      (by cases side <;> dsimp only [tL, Side.pick] <;> assumption)
      (by cases side <;> dsimp only [tR, Side.pick] <;> assumption)
      (by cases side <;> simp only [tL, Side.pick] at hht_c ⊢ <;> omega)
      (by cases side <;> simp only [tR, Side.pick] at hht_c ⊢ <;> omega) hvc_m) ?_)
  rintro _ s₂ ⟨hfr2, hmod2, hm_m2⟩
  have haddr_eq : addr = levelBase base n ℓ + side.field * nodeCount n + p := by
    cases side <;> simp [addr, Side.pick, Side.field]
  have hk_lt : side.field < 6 := Nat.lt_trans side.field_lt_two (by decide)
  refine ProgSpec.write (haddr_eq.symm ▸ field_addr_lt_frontier (hfr2 ▸ hfr) _ (by omega) p hpN)
    (by fits) ?_
  set S₂ := [m, tL.root, tR.root].filter (· ≠ 0)
  have hS2_sub : ∀ i ∈ S₂, i < nodeCount n := by
    cases side <;>
      simp [S₂, tL, tR, Side.pick, hmN, hmA.root_lt_nodeCount, hmB.root_lt_nodeCount,
        hcm.root_lt_nodeCount]
  have hdisj2 := disjoint_sub_zipperNodes hnd_all
  have hS2_nz : ∀ i ∈ zipperNodes (⟨side, p, sib⟩ :: ctx'), i ∉ S₂ := fun i hi hiS => by
    obtain ⟨h1, hne⟩ := List.mem_filter.mp hiS
    have hne' : i ≠ 0 := of_decide_eq_true hne
    apply hdisj2 i _ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl
    · simp [NodeTree.inorder]
    · exact List.mem_append_left _ (List.mem_append_left _ (root_mem_inorder_of_ne_zero hne'))
    · exact List.mem_append_right _ (root_mem_inorder_of_ne_zero hne')
  have hu_mod : OnlyModNodes base n ℓ [p] s₂.mem (Function.update s₂.mem addr m) :=
    haddr_eq ▸ OnlyModNodes.of_update hk_lt (List.mem_singleton_self p)
  have hmod23 : OnlyModNodes base n ℓ (p :: S₂) s.mem (Function.update s₂.mem addr m) :=
    (hmod2.trans hu_mod).mono fun _ hi => (List.mem_append.mp hi).elim
      (List.mem_cons_of_mem _) fun h => List.mem_singleton.mp h ▸ List.mem_cons_self ..
  obtain ⟨hnil3, hown3⟩ := hmod23.preserves_nilZero_ownMask
    (List.forall_mem_cons.mpr ⟨hpN, hS2_sub⟩) (by simp [S₂, (Nat.ne_of_gt hci.pos).symm]) hnil hown
  have hu : LevelMem.ofMem n base ℓ (Function.update s₂.mem addr m) =
      (LevelMem.ofMem n base ℓ s₂.mem).setF side.field p m :=
    haddr_eq ▸ LevelMem.ofMem_update_field (by omega) hpN
  exact ⟨hfr2, hmod23, hnil3, hown3,
    hu ▸ LevelMem.matches_setF_of_notMem hk_lt (fun h => hdisj2 p h (by simp [zipperNodes])) hm_m2,
    joinAscInv_set_child hpN hnd_all (joinAscInv_pres hS2_sub hmod2 hS2_nz hci) hu hu_mod⟩

/-- Splice-and-ascend tail of `joinP`, unified across right-spine (`side = .right`, `tA` deeper)
and left-spine (`side = .left`, `tB` deeper) branches. -/
private theorem joinP_splice_asc_spec {m p : ℕ} {side : Side}
    {sib c tA tB : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hcb : c.Balanced)
    (hcle : c.ht ≤ side.pick (tB.ht + 1) (tA.ht + 1))
    (hcge : side.pick (tB.ht + 1) (tA.ht + 1) ≤ c.ht + 1)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht)
    (hall : ∀ f ∈ (⟨side, p, sib⟩ :: ctx'), f.side = side)
    (hlen : (⟨side, p, sib⟩ :: ctx').length ≤
      side.pick (tA.ht - (tB.ht + 1)) (tB.ht - (tA.ht + 1)))
    (hplg : plug (⟨side, p, sib⟩ :: ctx') c = side.pick tA tB)
    (hcm : c.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hci : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') c.root c.ht) :
    ProgSpec w (do
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, (side.pick c tA).root, m,
          (side.pick tB c).root, p]
        Memory.write (side.pick (levelBase base n ℓ + nodeCount n + p) (levelBase base n ℓ + p)) m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
          ![levelBase base n ℓ, nodeCount n, n] (3 * n + 1) (p, p)
        pure asc.2)
      s (17 + (1 + (97 * ((side.pick tA tB).ht - side.pick (tB.ht + 1) (tA.ht + 1)) + 0)))
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let tL := side.pick c tA
  let tR := side.pick tB c
  let tDeep := side.pick tA tB
  have hhtA := hmA.ht_le
  have hhtB := hmB.ht_le
  have hin_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder =
      (NodeTree.node m tA tB).inorder := by
    rw [plug_inorder_uniform_side m _ _ _ _ hall]
    cases side <;> simp only [tL, tR, Side.pick] at hplg ⊢ <;> rw [hplg] <;> rfl
  have hnd_all : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).inorder.Nodup := hin_all ▸ hnd
  have hvc_all := NodeTree.vertCount_le_of_nodup n hnd
  have horig : plugOrigHt (⟨side, p, sib⟩ :: ctx') c.ht = tDeep.ht :=
    (plugOrigHt_eq_plug_ht _ _).trans (congrArg NodeTree.ht hplg)
  rw [← bind_assoc]
  refine ProgSpec.weaken (C₁ := 18 + (97 * (⟨side, p, sib⟩ :: ctx').length + 0))
    (by cases side <;> simp only [Side.pick] at hlen ⊢ <;> omega) (fun _ _ h => h)
    (ProgSpec.bind (joinP_splice_link_spec hfr hwords hnil hown hm1 hm2 hhtA hhtB hnd_all
      hmA hmB hplg hcm hci) ?_)
  rintro _ s₃ ⟨hfr3, hmod23, hnil3, hown3, hm_m3, hinv3⟩
  have hvc_m : (plug (⟨side, p, sib⟩ :: ctx') (.node m tL tR)).vertCount n + 2 ≤ 4 * n + 32 := by
    rw [vertCount_eq_filter_inorder, hin_all, ← vertCount_eq_filter_inorder]
    omega
  have hasc := joinAscLoop_spec (w := w) hwords (⟨side, p, sib⟩ :: ctx') (3 * n + 1)
    (.node m tL tR) c.ht p s₃ (by cases side <;> simp only [Side.pick] at hlen <;> omega)
    (hfr3 ▸ hfr) hnil3 hown3
    (by cases side <;> simp only [tL, tR, Side.pick] at hcle hcge ⊢ <;>
        exact ⟨by assumption, by assumption, by omega⟩)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] <;> omega)
    (by cases side <;> simp only [tL, tR, Side.pick, NodeTree.ht] at hcle hcge ⊢ <;> omega) hnd_all
    (horig.symm ▸ by cases side <;> simp only [tDeep, Side.pick] <;> omega)
    hvc_m hm_m3 hinv3
  dsimp only [ctxParent] at hasc
  refine hasc.bind fun _ _ ⟨_, hfr4, hmod4, t', hb', hin', hrt', hlo', hhi', hm'⟩ => ?_
  simp only [List.cons_ne_nil, ↓reduceIte] at hrt'
  rw [horig] at hlo' hhi'
  refine ProgSpec.pure ⟨hfr4.trans hfr3, (hmod23.trans hmod4).mono fun i hi => ?_,
    t', hb', hin'.trans hin_all, hrt',
    by cases side <;> simp only [tDeep, Side.pick] at hlo' <;> omega,
    by cases side <;> simp only [tDeep, Side.pick] at hhi' <;> omega, hm'⟩
  rw [← hin_all]
  simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi
  rcases hi with (rfl | ⟨rfl | rfl | rfl, hne⟩) | h4
  · exact (mem_plug_inorder_iff ..).mpr (Or.inr (by simp [zipperNodes]))
  · exact (mem_plug_inorder_iff ..).mpr (Or.inl (by simp [NodeTree.inorder]))
  · exact (mem_plug_inorder_iff ..).mpr
      (Or.inl (List.mem_append_left _ (List.mem_append_left _ (root_mem_inorder_of_ne_zero hne))))
  · exact (mem_plug_inorder_iff ..).mpr
      (Or.inl (List.mem_append_right _ (root_mem_inorder_of_ne_zero hne)))
  · exact h4

/-- Unified deep-side branch of `joinP`: descends `tDeep` along `side`, splices `m`, and ascends
via `joinP_splice_asc_spec`. -/
private theorem joinP_deep_branch_spec {m : ℕ} (side : Side)
    {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n) (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hbig : match side with | .right => tB.ht + 1 < tA.ht | .left => tA.ht + 1 < tB.ht) :
    ProgSpec w (do
        let desc ← boundedWhile (fun (_, _, _, hTarget) (_, _, hc) => hTarget < hc) side.descStepP
          (levelBase base n ℓ, nodeCount n, n, side.pick (tB.ht + 1) (tA.ht + 1)) (3 * n + 1)
          ((side.pick tA tB).root, 0, (side.pick tA tB).ht)
        joinLinkBlockP ![levelBase base n ℓ, nodeCount n, n, side.pick desc.1 tA.root, m,
          side.pick tB.root desc.1, desc.2.1]
        Memory.write
          (side.pick (levelBase base n ℓ + nodeCount n + desc.2.1) (levelBase base n ℓ + desc.2.1))
          m
        let asc ← boundedWhile (fun _ st => 0 < st.1) joinAscStepP
          ![levelBase base n ℓ, nodeCount n, n] (3 * n + 1) (desc.2.1, desc.2.1)
        pure asc.2)
      s (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)
      fun res s₄ =>
        s₄.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s₄.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s₄.mem) 0 := by
  let hT := side.pick (tB.ht + 1) (tA.ht + 1)
  let tDeep := side.pick tA tB
  have hhtA := hmA.ht_le
  have hhtB := hmB.ht_le
  refine ProgSpec.weaken (C₁ := 2 * (tDeep.ht - hT) + (17 + (1 + (97 * (tDeep.ht - hT) + 0))))
    (by cases side <;> simp only [tDeep, hT, Side.pick] <;> omega) (fun _ _ h => h)
    (ProgSpec.bind (joinDescLoop_spec (w := w) (hT := hT) side hfr hnil (3 * n + 1) tDeep []
      (by cases side <;> simp only [tDeep, Side.pick] <;> omega)
      (by cases side <;> assumption) (by cases side <;> assumption)
      trivial (fun _ h => nomatch h) (Or.inl rfl)) ?_)
  rintro desc s₁ ⟨hs1, c, ctx, hcb, hcle, hall, hgt_c, hr1, hr2, hlen, hplg, hcm, hci⟩
  subst hs1
  obtain ⟨hctx_ne, hcge⟩ := hgt_c (Or.inr (by cases side <;> exact hbig))
  rcases ctx with _ | ⟨⟨fs, p, sib⟩, ctx'⟩
  · exact absurd rfl hctx_ne
  · obtain rfl : fs = side := hall _ (List.mem_cons_self ..)
    simp only [List.length_nil, Nat.zero_add] at hlen
    dsimp only [ctxParent] at hr2 hcm
    rw [hr1, hr2, show fs.pick c.root tA.root = (fs.pick c tA).root by cases fs <;> rfl,
      show fs.pick tB.root c.root = (fs.pick tB c).root by cases fs <;> rfl]
    exact joinP_splice_asc_spec (w := w) (side := fs) (sib := sib) (c := c) (p := p)
      hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hcb hcle hcge
      (by cases fs <;> exact hbig) hall (by cases fs <;> exact hlen) hplg hcm hci

/-- Canonical `Memory.Triple` specification of `joinP`: joins balanced trees `tA` and `tB` around
`m` in `≤ 105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))` memory operations. -/
theorem joinP_spec {m : ℕ} {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 * n)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (NodeTree.node m tA tB).inorder.Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (joinP ![levelBase base n ℓ, nodeCount n, n, tA.root, m, tB.root])
      (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht))) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node m tA tB).inorder s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = (NodeTree.node m tA tB).inorder ∧ t'.root = res ∧
          max tA.ht tB.ht ≤ t'.ht ∧ t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hlt := field_addr_lt_frontier hfr
  dsimp only [joinP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (105 * (1 + (tA.ht - tB.ht) + (tB.ht - tA.ht)) - 2)))
    (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt 3 (by decide) tA.root hmA.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmA]
  refine ProgSpec.read_bind (hlt 3 (by decide) tB.root hmB.root_lt_nodeCount) ?_
  rw [mem_height_of_matches hnil hmB]
  split_ifs with hAbig hBbig
  · exact joinP_deep_branch_spec .right hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hAbig
  · exact joinP_deep_branch_spec .left hfr hwords hnil hown hm1 hm2 hbA hbB hnd hmA hmB hBbig
  · obtain ⟨_, _, hndA, hndB, _⟩ := NodeTree.nodup_node_iff.mp hnd
    have hhtA := hmA.ht_le
    have hhtB := hmB.ht_le
    have h1 := NodeTree.vertCount_le_of_nodup n hndA
    have h2 := NodeTree.vertCount_le_of_nodup n hndB
    refine ProgSpec.weaken (C₁ := 17 + 0) (by omega) (fun _ _ h => h)
      ((joinLinkBlock_spec (w := w) (m := m) (par := 0) (parL := 0) (parR := 0)
        hfr hwords hnil hown hm1 hm2 (Nat.zero_le _) hnd hmA hmB (by omega) (by omega)
        (by omega)).bind fun _ _ ⟨hfr1, hmod1, hm1'⟩ => ?_)
    refine ProgSpec.pure ⟨hfr1, hmod1.mono fun i hi => ?_, .node m tA tB,
      ⟨hbA, hbB, by omega⟩, rfl, rfl, by simp [NodeTree.ht], by simp [NodeTree.ht], hm1'⟩
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at hi
    rcases hi with ⟨rfl | rfl | rfl, hne⟩ <;>
      simp [NodeTree.inorder, root_mem_inorder_of_ne_zero, hne]

end JoinVerification

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
