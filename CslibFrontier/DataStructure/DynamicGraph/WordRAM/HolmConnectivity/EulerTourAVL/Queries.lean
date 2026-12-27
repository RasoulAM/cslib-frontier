/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Core

/-!
# Read-Only Tree Queries and Ancestor Mask Refresh

Verified `Memory.Prog` implementations and canonical `Memory.Triple` specifications for the
three non-structural AVL Euler-tour primitives: parent-pointer root lookup (`findRootP`),
bit-flag-guided descent (`findFlaggedP`), and upward aggregate-mask refresh (`updateAncestorsP`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP`: read-only parent walk returning
  the root ID of a node's AVL tree.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findFlaggedP`: read-only descent guided by
  aggregate masks to a node with a requested bit set in `ownMask`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.updateAncestorsP`: bottom-up ancestor walk
  recomputing cached `mask` values after an `ownMask` update.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findRootP_spec`: `findRootP` returns `t.root`
  without modifying memory in at most `t.ht + 1` memory operations.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.findFlaggedP_spec`: `findFlaggedP` returns a
  matching flagged node in `t.inorder` without modifying memory in at most `4 * t.ht` memory
  operations.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.updateAncestorsP_spec`: `updateAncestorsP`
  restores `t.Matches` after a single-node `ownMask` update in at most `7 * t.ht` memory
  operations, modifying only structural fields of nodes in `t.inorder`.

## Implementation notes

`findRootP_spec` and `updateAncestorsP_spec` decompose the tree around the starting node `x` using
a binary tree zipper (`exists_zipper_of_mem_inorder`), so the loop fuel bound `3 * n + 1` covers
any path of length at most `t.ht ≤ 3 * n`. `updateAncestorsP_spec` tracks the unrefreshed ancestor
spine through a `Prop`-valued frame structure `SpineFrame` parameterized by `Side`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementations -/

/-- One parent-pointer hop for `findRootP`. -/
private def findRootStepP (d : (Fin 4 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  pure (p, gp)

/-- `findRootP ![lb, nodeN, n, x]`: read-only parent walk returning the root of `x`'s tree. -/
def findRootP (d : Fin 4 → ℕ) : Memory.Prog ℕ := do
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let res ← boundedWhile (fun _ st => 0 < st.2) findRootStepP d (3 * d 2 + 1) (d 3, p)
  pure res.1

/-- One descent step for `findFlaggedP` (`d.1 = ![lb, nodeN, n, root, bit]`, state `(cur, active)`).
-/
private def findFlaggedStepP (d : (Fin 5 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (cur, _)) := d
  do
  let l ← Memory.read (env 0 + cur)
  let mL ← Memory.read (env 0 + 5 * env 1 + l)
  if 0 < (mL &&& env 4) then pure (l, 1)
  else do
    let ow ← Memory.read (env 0 + 6 * env 1 + cur)
    if 0 < (ow &&& env 4) then pure (cur, 0)
    else do
      let r ← Memory.read (env 0 + env 1 + cur)
      pure (r, 1)

/-- `findFlaggedP ![lb, nodeN, n, root, bit]`: read-only descent to a node with `bit` set in
`ownMask`. -/
def findFlaggedP (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP d (3 * d 2 + 1) (d 3, 1)
  pure res.1

/-- One mask-refresh step for `updateAncestorsP`. -/
private def updateAncStepP (d : (Fin 4 → ℕ) × ℕ) : Memory.Prog ℕ := do
  let l ← Memory.read (d.1 0 + d.2)
  let r ← Memory.read (d.1 0 + d.1 1 + d.2)
  let mL ← Memory.read (d.1 0 + 5 * d.1 1 + l)
  let mR ← Memory.read (d.1 0 + 5 * d.1 1 + r)
  let ow ← Memory.read (d.1 0 + 6 * d.1 1 + d.2)
  Memory.write (d.1 0 + 5 * d.1 1 + d.2) ((mL ||| mR) ||| ow)
  Memory.read (d.1 0 + 2 * d.1 1 + d.2)

/-- `updateAncestorsP ![lb, nodeN, n, id]`: walks up from `id` refreshing `mask`. -/
def updateAncestorsP (d : Fin 4 → ℕ) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun _ cur => 0 < cur) updateAncStepP d (3 * d 2 + 1) (d 3)
  pure ()

/-! ## Shared Zipper Spine Helpers -/

section SpineHelpers

variable {n : ℕ}

/-- Zipper depth plus `1` never exceeds the height of plugging a non-empty node. -/
private theorem length_add_one_le_plug_node_ht (ctx : List ZipperFrame) (x : ℕ) (l r : NodeTree) :
    ctx.length + 1 ≤ (plug ctx (.node x l r)).ht :=
  (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) ctx.length).trans
    (length_add_ht_le_plug_ht ctx (.node x l r))

/-- One frame of the unrefreshed-mask spine invariant for `updateAncestorsP`. -/
private structure SpineFrame (n : ℕ) (M : LevelMem n) (side : Side) (id : ℕ) (sib child : NodeTree)
    (ctx : List ZipperFrame) (rest : Prop) : Prop where
  pos : 1 ≤ id
  le_bound : id ≤ 3 * n
  child_eq : M.child side id = child.root
  sib_eq : M.child side.flip id = sib.root
  parent_eq : M.parent id = ctxParent ctx
  height_eq : M.height id = (mkPair side id child sib).ht
  sz_eq : M.sz id = (mkPair side id child sib).vertCount n
  sib_matches : sib.Matches n M id
  tail : rest

/-- Every frame on the zipper `ctx` matches `M` in `left`, `right`, `parent`, `height`, `sz`, and
sibling subtrees (leaving only `mask` along the spine unverified). -/
private def SpineMatches (n : ℕ) (M : LevelMem n) : List ZipperFrame → NodeTree → Prop
  | [], _ => True
  | ⟨side, id, sib⟩ :: ctx, child =>
    SpineFrame n M side id sib child ctx (SpineMatches n M ctx (mkPair side id child sib))

/-- Extract `SpineMatches` from a full `NodeTree.Matches` along any zipper decomposition. -/
private theorem matches_to_spine {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Matches n M 0 →
      sub.Matches n M (ctxParent ctx) ∧ SpineMatches n M ctx sub
  | [], sub, hm => ⟨hm, trivial⟩
  | ⟨side, id, sib⟩ :: ctx, sub, hm => by
    obtain ⟨hm', hsp⟩ := matches_to_spine ctx (mkPair side id sub sib)
      (plug_cons ⟨side, id, sib⟩ ctx sub ▸ hm)
    obtain ⟨h1, h2, hC, hS, hP, hH, hSz, _, hmSub, hmSib⟩ := mkPair_matches_iff.mp hm'
    exact ⟨hmSub, ⟨h1, h2, hC, hS, hP, hH, hSz, hmSib, hsp⟩⟩

end SpineHelpers

/-! ## Verification of `findRootP` -/

section FindRoot

variable {w base n ℓ : ℕ}

/-- Walking up `ctx` with `findRootStepP` reaches `(plug ctx sub).root` in `≤ ctx.length` reads
without modifying memory. -/
private theorem findRootLoop_spec {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (ctx : List ZipperFrame) (fuel x0 : ℕ) (sub : NodeTree),
      ctx.length ≤ fuel → sub ≠ .nil → (plug ctx sub).Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      ProgSpec w
        (boundedWhile (fun _ st => 0 < st.2) findRootStepP
          ![levelBase base n ℓ, nodeCount n, n, x0] fuel
          (sub.root, s.mem (levelBase base n ℓ + 2 * nodeCount n + sub.root))) s
        ctx.length fun res s' => s' = s ∧ res.1 = (plug ctx sub).root := by
  intro ctx
  induction ctx with
  | nil =>
    intro _ _ sub _ hne hm
    cases sub with
    | nil => exact absurd rfl hne
    | node x _ _ =>
      dsimp only [NodeTree.root]
      rw [mem_parent_of_ofMem (Nat.lt_succ_of_le hm.le_bound) hm.parent_eq,
        boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
      exact ProgSpec.pure ⟨rfl, rfl⟩
  | cons f ctx' ih =>
    intro fuel x0 sub hle hne hm
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      cases sub with
      | nil => exact absurd rfl hne
      | node x l r =>
        obtain ⟨hmsub, hsp⟩ := matches_to_spine (f :: ctx') (.node x l r) hm
        rcases f with ⟨side, fid, sib⟩
        have hfN : fid < nodeCount n := Nat.lt_succ_of_le hsp.le_bound
        set nxt := mkPair side fid (.node x l r) sib
        have hplug : plug (⟨side, fid, sib⟩ :: ctx') (.node x l r) = plug ctx' nxt :=
          plug_cons ⟨side, fid, sib⟩ ctx' (.node x l r)
        dsimp only [NodeTree.root, ctxParent] at hmsub ⊢
        rw [mem_parent_of_ofMem (Nat.lt_succ_of_le hmsub.le_bound) hmsub.parent_eq]
        refine ProgSpec.weaken (C₁ := 1 + ctx'.length) (by simp [Nat.add_comm]) (fun _ _ h => h)
          (ProgSpec.boundedWhile_pos (show 0 < fid from hsp.pos) ?_)
        dsimp only [findRootStepP]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bind_assoc, pure_bind]
        refine ProgSpec.read_bind (field_addr_lt_frontier hfr 2 (by decide) fid hfN) ?_
        rw [hplug]
        exact (mkPair_root side fid (.node x l r) sib).symm ▸
          ih fuel' x0 nxt (Nat.le_of_succ_le_succ hle)
            (by cases side <;> simp [nxt, mkPair]) (hplug ▸ hm)

/-- Canonical `Memory.Triple` specification of `findRootP` (read-only, `cost ≤ t.ht + 1`). -/
theorem findRootP_spec {x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hx : x ∈ t.inorder) :
    Memory.Triple w s (findRootP ![levelBase base n ℓ, nodeCount n, n, x]) (t.ht + 1)
      fun res s' => s' = s ∧ res = t.root := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hlen : ctx.length + 1 ≤ t.ht := hplug ▸ length_add_one_le_plug_node_ht ctx x l r
  dsimp only [findRootP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (ctx.length + 0)) (by omega) (fun _ _ h => h)
    (ProgSpec.read_bind
      (field_addr_lt_frontier hfr 2 (by decide) x (Nat.lt_succ_of_le (hm.mem_bounds hx).2)) ?_)
  exact (findRootLoop_spec hfr ctx (3 * n + 1) x (.node x l r) (by omega) (by simp)
    (hplug ▸ hm)).bind fun _ _ ⟨hs, hr⟩ =>
      ProgSpec.pure ⟨hs, hr.trans (congrArg NodeTree.root hplug)⟩

end FindRoot

/-! ## Verification of `findFlaggedP` -/

section FindFlagged

variable {w base n ℓ bit : ℕ}

/-- One step of `findFlaggedStepP` inspects the left child mask, then `ownMask[x]`, then descends
right (`memoryCost ≤ 4`). -/
private theorem findFlaggedStepP_spec {x par r0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s.mem) par) :
    ProgSpec w
      (findFlaggedStepP (![levelBase base n ℓ, nodeCount n, n, r0, bit], (x, 1))) s 4
      fun q s₁ =>
        s₁ = s ∧
        (if 0 < (l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) then q = (l.root, 1)
         else if 0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit) then q = (x, 0)
         else q = (r.root, 1)) := by
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hm.le_bound
  have hlt := field_addr_lt_frontier hfr
  dsimp only [findFlaggedStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + 0)))) (by decide) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) x hxN) ?_
  rw [mem_left_of_ofMem hxN hm.left_eq]
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hm.left_matches.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hm.left_matches]
  by_cases hLpos : 0 < l.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit
  · simp only [hLpos, ↓reduceIte]
    exact ProgSpec.weaken (by decide) (fun _ _ h => h) (ProgSpec.pure ⟨rfl, rfl⟩)
  · simp only [hLpos, ↓reduceIte]
    refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
    rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
    by_cases hOwpos : 0 < (LevelMem.ofMem n base ℓ s.mem).ownMask x &&& bit
    · simp only [hOwpos, ↓reduceIte]
      exact ProgSpec.weaken (by decide) (fun _ _ h => h) (ProgSpec.pure ⟨rfl, rfl⟩)
    · simp only [hOwpos, ↓reduceIte]
      refine ProgSpec.read_bind (by simpa only [Nat.one_mul] using hlt 1 (by decide) x hxN) ?_
      rw [mem_right_of_ofMem hxN hm.right_eq]
      exact ProgSpec.pure ⟨rfl, rfl⟩

/-- If a bitwise mask is positive on `.node x l r` but zero on `l` and `x`, it is positive on
`r`. -/
private theorem aggMask_right_pos_of_node {own : ℕ → ℕ} {x bit : ℕ} {l r : NodeTree}
    (hmask : 0 < ((NodeTree.node x l r).aggMask own &&& bit))
    (hL0 : ¬ 0 < (l.aggMask own &&& bit)) (hO0 : ¬ 0 < (own x &&& bit)) :
    0 < (r.aggMask own &&& bit) := by
  simp only [NodeTree.aggMask] at hmask
  rwa [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left,
    Nat.and_comm bit, Nat.and_comm bit, Nat.and_comm bit,
    Nat.eq_zero_of_not_pos hL0, Nat.eq_zero_of_not_pos hO0, Nat.zero_or, Nat.zero_or] at hmask

/-- Descent loop of `findFlaggedP` finds a flagged node in `≤ 4 * t.ht` reads. -/
private theorem findFlaggedLoop_spec {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero) :
    ∀ (t : NodeTree) (fuel par r0 : ℕ), t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit) →
      ProgSpec w
        (boundedWhile (fun _ st => 0 < st.2) findFlaggedStepP
          ![levelBase base n ℓ, nodeCount n, n, r0, bit] fuel (t.root, 1)) s
        (4 * t.ht) fun res s' =>
          s' = s ∧
          res.1 ∈ t.inorder ∧
          0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res.1 &&& bit) ∧
          res.2 = 0 := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ _ _ hmask
    exact absurd hmask (by simp [NodeTree.aggMask])
  | node x l r ihl ihr =>
    intro fuel _ r0 hle hm hmask
    cases fuel with
    | zero => simp [NodeTree.ht] at hle
    | succ fuel' =>
      dsimp only [NodeTree.root]
      refine ProgSpec.boundedWhile_pos Nat.zero_lt_one
        (ProgSpec.bind_dep (findFlaggedStepP_spec hfr hnil hm) ?_)
      rintro q s₁ ⟨hs1, hq⟩
      subst hs1
      have hht_eq : (NodeTree.node x l r).ht = max l.ht r.ht + 1 := rfl
      split_ifs at hq with hLpos hOwpos
      · subst hq
        exact ⟨4 * l.ht, by omega, (ihl fuel' x r0 (by omega) hm.left_matches hLpos).weaken le_rfl
          fun _ _ ⟨hs2, hm', hb', hz'⟩ =>
            ⟨hs2, List.mem_append_left _ (List.mem_append_left _ hm'), hb', hz'⟩⟩
      · subst hq
        rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
        exact ⟨0, by omega, ProgSpec.pure ⟨rfl, by simp [NodeTree.inorder], hOwpos, rfl⟩⟩
      · subst hq
        exact ⟨4 * r.ht, by omega,
          (ihr fuel' x r0 (by omega) hm.right_matches
            (aggMask_right_pos_of_node hmask hLpos hOwpos)).weaken le_rfl
            fun _ _ ⟨hs2, hm', hb', hz'⟩ => ⟨hs2, List.mem_append_right _ hm', hb', hz'⟩⟩

/-- Canonical `Memory.Triple` specification of `findFlaggedP` (read-only, `cost ≤ 4 * t.ht`). -/
theorem findFlaggedP_spec {par : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) par)
    (hmask : 0 < (t.aggMask (LevelMem.ofMem n base ℓ s.mem).ownMask &&& bit)) :
    Memory.Triple w s (findFlaggedP ![levelBase base n ℓ, nodeCount n, n, t.root, bit])
      (4 * t.ht) fun res s' =>
        s' = s ∧
        res ∈ t.inorder ∧
        0 < ((LevelMem.ofMem n base ℓ s.mem).ownMask res &&& bit) := by
  refine ProgSpec.to_triple ?_
  have hht := hm.ht_le
  dsimp only [findFlaggedP]
  simp only [Matrix.cons_val]
  exact ProgSpec.weaken (by omega) (fun _ _ h => h)
    ((findFlaggedLoop_spec hfr hnil t (3 * n + 1) par t.root (by omega) hm hmask).bind
      fun _ _ ⟨hs, hmem, hbit, _⟩ => ProgSpec.pure ⟨hs, hmem, hbit⟩)

end FindFlagged

/-! ## Verification of `updateAncestorsP` -/

section UpdateAncestors

variable {w base n ℓ : ℕ}

/-- Every spine node ID belongs to `zipperNodes ctx`. -/
private theorem mem_zipperNodes_of_mem_map_node : ∀ {ctx : List ZipperFrame} {i : ℕ},
    i ∈ ctx.map (·.node) → i ∈ zipperNodes ctx
  | [], _, hi => nomatch hi
  | _ :: _, _, hi => (List.mem_cons.mp hi).elim (fun h => by simp [zipperNodes, h])
      fun h => by simp [zipperNodes, mem_zipperNodes_of_mem_map_node h]

private theorem SpineMatches.congr {x : ℕ} {M₁ M₂ : LevelMem n}
    (hnode : ∀ i, M₂.left i = M₁.left i ∧ M₂.right i = M₁.right i ∧ M₂.parent i = M₁.parent i ∧
      M₂.height i = M₁.height i ∧ M₂.sz i = M₁.sz i)
    (hsib : ∀ (u : NodeTree) (p : ℕ), x ∉ u.inorder → u.Matches n M₁ p → u.Matches n M₂ p) :
    ∀ {ctx : List ZipperFrame} {child : NodeTree},
      (plug ctx child).inorder.Nodup → x ∈ child.inorder →
      SpineMatches n M₁ ctx child → SpineMatches n M₂ ctx child
  | [], _, _, _, _ => trivial
  | ⟨side, id, sib⟩ :: ctx, child, hnd, hx, hsp => by
    have hnd' : (plug ctx (mkPair side id child sib)).inorder.Nodup :=
      plug_cons ⟨side, id, sib⟩ ctx child ▸ hnd
    have hnx : x ∉ sib.inorder :=
      ((mkPair_nodup_iff side id child sib).mp (nodup_of_plug hnd')).2.2.2.2 x hx
    obtain ⟨d1, d2, d3, d4, d5⟩ := hnode id
    refine ⟨hsp.pos, hsp.le_bound, ?_, ?_, d3.trans hsp.parent_eq, d4.trans hsp.height_eq,
      d5.trans hsp.sz_eq, hsib sib id hnx hsp.sib_matches,
      SpineMatches.congr hnode hsib hnd'
        ((mkPair_mem_inorder_iff side id x child sib).mpr (Or.inl hx)) hsp.tail⟩
    · cases side
      exacts [d1.trans hsp.child_eq, d2.trans hsp.child_eq]
    · cases side
      exacts [d2.trans hsp.sib_eq, d1.trans hsp.sib_eq]

private theorem spineMatches_setF_mask {x v : ℕ} {M : LevelMem n}
    {ctx : List ZipperFrame} {child : NodeTree}
    (hnd : (plug ctx child).inorder.Nodup) (hx : x ∈ child.inorder)
    (hsp : SpineMatches n M ctx child) : SpineMatches n (M.setF 5 x v) ctx child :=
  SpineMatches.congr (fun _ => by simp [LevelMem.setF])
    (fun _ _ hnx hu => LevelMem.matches_setF_of_notMem (by decide) hnx hu) hnd hx hsp

/-- One step of `updateAncStepP` refreshes `mask` at `x` and returns its parent `par`. -/
private theorem updateAncStepP_spec {x par x0 : ℕ} {l r : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 3 * n) (hnl : x ∉ l.inorder) (hnr : x ∉ r.inorder)
    (hLx : (LevelMem.ofMem n base ℓ s.mem).left x = l.root)
    (hRx : (LevelMem.ofMem n base ℓ s.mem).right x = r.root)
    (hPx : (LevelMem.ofMem n base ℓ s.mem).parent x = par)
    (hHx : (LevelMem.ofMem n base ℓ s.mem).height x = (NodeTree.node x l r).ht)
    (hSx : (LevelMem.ofMem n base ℓ s.mem).sz x = (NodeTree.node x l r).vertCount n)
    (hml : l.Matches n (LevelMem.ofMem n base ℓ s.mem) x)
    (hmr : r.Matches n (LevelMem.ofMem n base ℓ s.mem) x) :
    ProgSpec w (updateAncStepP (![levelBase base n ℓ, nodeCount n, n, x0], x)) s 7 fun res s' =>
      res = par ∧
      s'.frontier = s.frontier ∧
      OnlyModNodes base n ℓ [x] s.mem s'.mem ∧
      (∃ v, LevelMem.ofMem n base ℓ s'.mem = (LevelMem.ofMem n base ℓ s.mem).setF 5 x v) ∧
      (NodeTree.node x l r).Matches n (LevelMem.ofMem n base ℓ s'.mem) par := by
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hx2
  have hlt := field_addr_lt_frontier hfr
  let own := (LevelMem.ofMem n base ℓ s.mem).ownMask
  set newM := (l.aggMask own ||| r.aggMask own) ||| own x
  have hnewM_eq : newM = (NodeTree.node x l r).aggMask own := by
    simp only [newM, NodeTree.aggMask]
    rw [Nat.or_assoc, Nat.or_comm (r.aggMask _), ← Nat.or_assoc]
  have hfitM : Fits w newM := hwords.of_le
    ((hnewM_eq ▸ NodeTree.aggMask_le_three hown (.node x l r)).trans (by omega))
  dsimp only [updateAncStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + 1)))))) (by decide)
    (fun _ _ h => h) (ProgSpec.read_children_bind hfr hxN hLx hRx ?_)
  refine ProgSpec.read_bind (hlt 5 (by decide) l.root hml.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hml]
  refine ProgSpec.read_bind (hlt 5 (by decide) r.root hmr.root_lt_nodeCount) ?_
  rw [mem_mask_of_matches hnil hmr]
  refine ProgSpec.read_bind (hlt 6 (by decide) x hxN) ?_
  rw [mem_ownMask_ofMem (base := base) (ℓ := ℓ) (m := s.mem) hxN]
  refine ProgSpec.write_bind (hlt 5 (by decide) x hxN) hfitM
    (ProgSpec.read (hlt 2 (by decide) x hxN) ?_)
  have hof := LevelMem.ofMem_update_field (n := n) (base := base) (ℓ := ℓ) (k := 5) (i := x)
    (v := newM) (mem := s.mem) (by decide) hxN
  have hne_addr : levelBase base n ℓ + 2 * nodeCount n + x ≠
      levelBase base n ℓ + 5 * nodeCount n + x := by
    unfold nodeCount
    omega
  refine ⟨(Function.update_of_ne hne_addr ..).trans (mem_parent_of_ofMem hxN hPx), rfl,
    OnlyModNodes.of_update (by decide) (List.mem_singleton_self x), ⟨newM, hof⟩, ?_⟩
  rw [hof]
  exact ⟨hx1, hx2, by simp [LevelMem.setF, hLx], by simp [LevelMem.setF, hRx],
    by simp [LevelMem.setF, hPx], by simp [LevelMem.setF, hHx], by simp [LevelMem.setF, hSx],
    by simp [LevelMem.setF, own, hnewM_eq],
    LevelMem.matches_setF_of_notMem (by decide) hnl hml,
    LevelMem.matches_setF_of_notMem (by decide) hnr hmr⟩

/-- Loop specification of `updateAncestorsP`: refreshes `mask` along `x :: ctx` in
`≤ 7 * (ctx.length + 1)` memory operations. -/
private theorem updateAncestorsLoop_spec {x0 : ℕ} (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel x : ℕ) (l r : NodeTree) (s : Memory.State),
      ctx.length + 1 ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      (plug ctx (.node x l r)).inorder.Nodup →
      1 ≤ x → x ≤ 3 * n →
      (LevelMem.ofMem n base ℓ s.mem).left x = l.root →
      (LevelMem.ofMem n base ℓ s.mem).right x = r.root →
      (LevelMem.ofMem n base ℓ s.mem).parent x = ctxParent ctx →
      (LevelMem.ofMem n base ℓ s.mem).height x = (NodeTree.node x l r).ht →
      (LevelMem.ofMem n base ℓ s.mem).sz x = (NodeTree.node x l r).vertCount n →
      l.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      r.Matches n (LevelMem.ofMem n base ℓ s.mem) x →
      SpineMatches n (LevelMem.ofMem n base ℓ s.mem) ctx (.node x l r) →
      ProgSpec w (boundedWhile (fun _ cur => 0 < cur) updateAncStepP
        ![levelBase base n ℓ, nodeCount n, n, x0] fuel x) s (7 * (ctx.length + 1)) fun _ s' =>
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (x :: ctx.map (·.node)) s.mem s'.mem ∧
          (plug ctx (.node x l r)).Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr _
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp hnd
      refine ProgSpec.weaken (C₁ := 7 + 0) (by simp) (fun _ _ h => h)
        (ProgSpec.boundedWhile_pos (show 0 < x from hx1) ?_)
      refine (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr hLx hRx hPx hHx hSx
        hml hmr).bind fun res _ ⟨hres, hfr1, hmod1, _, hm1⟩ => ?_
      subst hres
      dsimp only [ctxParent] at hm1 ⊢
      rw [boundedWhile_of_not (fun _ cur => 0 < cur) _ _ _ _ (by decide)]
      exact ProgSpec.pure ⟨hfr1, hmod1, hm1⟩
  | cons f ctx' ih =>
    intro fuel x l r s hle hfr hnil hown hnd hx1 hx2 hLx hRx hPx hHx hSx hml hmr hsp
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd)
      refine ProgSpec.weaken (C₁ := 7 + 7 * (ctx'.length + 1))
        (by simp [Nat.mul_add, Nat.add_comm]) (fun _ _ h => h)
        (ProgSpec.boundedWhile_pos (show 0 < x from hx1) ?_)
      refine (updateAncStepP_spec hfr hwords hnil hown hx1 hx2 hnl hnr hLx hRx hPx hHx hSx
        hml hmr).bind fun res s₁ ⟨hres, hfr1, hmod1, ⟨v, hM1⟩, hm1⟩ => ?_
      subst hres
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask
        (List.forall_mem_singleton.mpr (Nat.lt_succ_of_le hx2))
        (by simp [(Nat.ne_of_gt hx1).symm]) hnil hown
      have hsp1 := hM1.symm ▸ spineMatches_setF_mask hnd (by simp [NodeTree.inorder]) hsp
      have hle' : ctx'.length + 1 ≤ fuel' := Nat.le_of_succ_le_succ hle
      rcases f with ⟨_ | _, fid, sib⟩
      · exact (ih fuel' fid (.node x l r) sib s₁ hle' (hfr1 ▸ hfr) hnil1 hown1 hnd hsp1.pos
          hsp1.le_bound hsp1.child_eq hsp1.sib_eq hsp1.parent_eq hsp1.height_eq hsp1.sz_eq hm1
          hsp1.sib_matches hsp1.tail).weaken le_rfl fun _ _ ⟨hfr2, hmod2, hm2⟩ =>
            ⟨hfr2.trans hfr1, (hmod1.trans hmod2).mono (by simp), hm2⟩
      · exact (ih fuel' fid sib (.node x l r) s₁ hle' (hfr1 ▸ hfr) hnil1 hown1 hnd hsp1.pos
          hsp1.le_bound hsp1.sib_eq hsp1.child_eq hsp1.parent_eq hsp1.height_eq hsp1.sz_eq
          hsp1.sib_matches hm1 hsp1.tail).weaken le_rfl fun _ _ ⟨hfr2, hmod2, hm2⟩ =>
            ⟨hfr2.trans hfr1, (hmod1.trans hmod2).mono (by simp), hm2⟩

/-- Canonical `Memory.Triple` specification of `updateAncestorsP` after updating `ownMask[x]`:
restores `t.Matches` in `≤ 7 * t.ht` memory operations. -/
theorem updateAncestorsP_spec {x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    {M_old : LevelMem n} (hm_old : t.Matches n M_old 0)
    (hM_diff : ∀ i, (LevelMem.ofMem n base ℓ s.mem).StructEqAt M_old i)
    (hown_diff : ∀ i, i ≠ x → (LevelMem.ofMem n base ℓ s.mem).ownMask i = M_old.ownMask i) :
    Memory.Triple w s (updateAncestorsP ![levelBase base n ℓ, nodeCount n, n, x]) (7 * t.ht)
      fun _ s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        t.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hht : t.ht ≤ 3 * n := hm_old.ht_le
  obtain ⟨ctx, l, r, hplug⟩ := exists_zipper_of_mem_inorder hx
  have hlen : ctx.length + 1 ≤ t.ht := hplug ▸ length_add_one_le_plug_node_ht ctx x l r
  have hm_no_x (u : NodeTree) (p : ℕ) (hnx : x ∉ u.inorder) (hu : u.Matches n M_old p) :
      u.Matches n (LevelMem.ofMem n base ℓ s.mem) p :=
    NodeTree.Matches.congr (fun i hi => ⟨hM_diff i, hown_diff i fun h => hnx (h ▸ hi)⟩) hu
  obtain ⟨hmx_old, hsp_old⟩ := matches_to_spine ctx (.node x l r) (hplug ▸ hm_old)
  have dx := hM_diff x
  have hnd' : (plug ctx (.node x l r)).inorder.Nodup := hplug ▸ hnd
  obtain ⟨hnl, hnr, _, _, _⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd')
  have hloop := updateAncestorsLoop_spec (w := w) (x0 := x) hwords ctx (3 * n + 1) x l r s
    (by omega) hfr hnil hown hnd' hmx_old.pos hmx_old.le_bound
    (dx.left_eq.trans hmx_old.left_eq) (dx.right_eq.trans hmx_old.right_eq)
    (dx.parent_eq.trans hmx_old.parent_eq) (dx.height_eq.trans hmx_old.height_eq)
    (dx.sz_eq.trans hmx_old.sz_eq)
    (hm_no_x l x hnl hmx_old.left_matches) (hm_no_x r x hnr hmx_old.right_matches)
    (SpineMatches.congr (fun i => ⟨(hM_diff i).left_eq, (hM_diff i).right_eq,
      (hM_diff i).parent_eq, (hM_diff i).height_eq, (hM_diff i).sz_eq⟩)
      hm_no_x hnd' (by simp [NodeTree.inorder]) hsp_old)
  dsimp only [updateAncestorsP]
  simp only [Matrix.cons_val]
  refine (hloop.bind fun _ _ ⟨hfr', hmod, hm'⟩ => ProgSpec.pure ⟨hfr', hmod.mono fun i hi => ?_,
    hplug ▸ hm'⟩).weaken (by omega) fun _ _ h => h
  rw [← hplug, mem_plug_inorder_iff]
  exact (List.mem_cons.mp hi).elim (fun h => Or.inl (by simp [NodeTree.inorder, h]))
    (Or.inr ∘ mem_zipperNodes_of_mem_map_node)

end UpdateAncestors

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
