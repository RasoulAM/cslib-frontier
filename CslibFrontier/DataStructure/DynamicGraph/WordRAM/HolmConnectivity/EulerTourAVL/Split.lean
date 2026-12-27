/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Arena

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Core
import CslibFrontier.DataStructure.DynamicGraph.WordRAM.HolmConnectivity.EulerTourAVL.Join

/-!
# Height-Linear AVL Tree Split and Two-Way Join (`splitAtP`, `join2P`)

Verified `Memory.Prog` implementations and canonical `Memory.Triple` specifications for bottom-up
AVL splitting around a node (`splitAtP`) and two-way AVL joining without a middle node (`join2P`).

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.splitAtP`: isolates node `x` and splits its
  balanced AVL tree into balanced left and right halves `(L, R)`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.join2P`: joins two balanced AVL trees `A`
  and `B` directly by extracting the rightmost node of `A` via `splitAtP` and calling `joinP`.

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.splitAtP_spec`: `splitAtP` splits `t` around
  `x ∈ t.inorder` into balanced `(Lf, Rf)` with `Lf.inorder ++ [x] ++ Rf.inorder = t.inorder` in
  at most `440 * t.ht + 10` memory operations via a telescoping potential bound on `joinP`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.join2P_spec`: `join2P` joins balanced trees
  `tA` and `tB` into a balanced tree with inorder `tA.inorder ++ tB.inorder` in at most
  `550 * (tA.ht + tB.ht + 1) + 20` memory operations.

## Implementation notes

`splitAtLoop_spec` charges each ascent step with the telescoping budget
`220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)` where `H = (plug ctx orig).ht`, so
individual `joinP` calls of cost `105 * (1 + |h₁ - h₂|)` cancel across the zipper ascent to give
an overall `O(t.ht)` bound. `join2P_spec` handles empty inputs in `0` memory operations and
otherwise splits off the rightmost node of `tA` (`rightmostLoop_spec`) to serve as the middle node
for `joinP_spec`.
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open scoped Cslib.WordRAM

/-! ## `Memory.Prog` Implementations -/

/-- Bottom-up split step (`d.1 = ![lb, nodeN, n]`, state `(L, R, cur, p)`). -/
private def splitAtStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ × ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ × ℕ × ℕ) :=
  let (env, (sL, sR, cur, p)) := d
  do
  let gp ← Memory.read (env 0 + 2 * env 1 + p)
  let pL ← Memory.read (env 0 + p)
  let pR ← Memory.read (env 0 + env 1 + p)
  Memory.write (env 0 + p) 0
  Memory.write (env 0 + env 1 + p) 0
  Memory.write (env 0 + 2 * env 1 + p) 0
  if cur = pR then do
    let _ ← (if 0 < pL then Memory.write (env 0 + 2 * env 1 + pL) 0 else pure ())
    let l' ← joinP ![env 0, env 1, env 2, pL, p, sL]
    pure (l', sR, p, gp)
  else do
    let _ ← (if 0 < pR then Memory.write (env 0 + 2 * env 1 + pR) 0 else pure ())
    let r' ← joinP ![env 0, env 1, env 2, sR, p, pR]
    pure (sL, r', p, gp)

/-- `splitAtP ![lb, nodeN, n, x]`: isolates `x` and splits its AVL tree into `(L, R)` in
`O(h)` memory operations via telescoping `joinP`. -/
def splitAtP (d : Fin 4 → ℕ) : Memory.Prog (ℕ × ℕ) := do
  let l ← Memory.read (d 0 + d 3)
  let r ← Memory.read (d 0 + d 1 + d 3)
  let p ← Memory.read (d 0 + 2 * d 1 + d 3)
  let _ ← (if 0 < l then Memory.write (d 0 + 2 * d 1 + l) 0 else pure ())
  let _ ← (if 0 < r then Memory.write (d 0 + 2 * d 1 + r) 0 else pure ())
  Memory.write (d 0 + d 3) 0
  Memory.write (d 0 + d 1 + d 3) 0
  Memory.write (d 0 + 2 * d 1 + d 3) 0
  let res ← boundedWhile (fun _ (_, _, _, p) => 0 < p) splitAtStepP
    ![d 0, d 1, d 2] (3 * d 2 + 1) (l, r, d 3, p)
  let (resL, resR, _, _) := res
  pure (resL, resR)

/-- Rightmost-node walk step for `join2P`. -/
private def rightmostStepP (d : (Fin 3 → ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (env, (_, cur)) := d
  do
  let rr ← Memory.read (env 0 + env 1 + cur)
  pure (cur, rr)

/-- `join2P ![lb, nodeN, n, A, B]`: joins balanced AVL trees `A` and `B` without a middle node. -/
def join2P (d : Fin 5 → ℕ) : Memory.Prog ℕ := do
  if d 3 = 0 then pure (d 4)
  else if d 4 = 0 then pure (d 3)
  else do
    let r0 ← Memory.read (d 0 + d 1 + d 3)
    let rm ← boundedWhile (fun _ st => 0 < st.2) rightmostStepP
      ![d 0, d 1, d 2] (3 * d 2 + 1) (d 3, r0)
    let sp ← splitAtP ![d 0, d 1, d 2, rm.1]
    joinP ![d 0, d 1, d 2, sp.1, rm.1, d 4]

/-! ## Verification of `splitAtP` -/

section SplitVerification

variable {w base n ℓ : ℕ}

/-- Extracts `JoinAscInv` from a balanced matching tree along any zipper decomposition. -/
private theorem balanced_matches_to_joinAscInv {M : LevelMem n} :
    ∀ (ctx : List ZipperFrame) (sub : NodeTree),
      (plug ctx sub).Balanced → (plug ctx sub).Matches n M 0 →
      sub.Balanced ∧ sub.Matches n M (ctxParent ctx) ∧ JoinAscInv n M ctx sub.root sub.ht
  | [], sub, hb, hm => ⟨hb, hm, trivial⟩
  | ⟨.left, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨⟨hbl, hbr, _⟩, hm', hinv'⟩ :=
      balanced_matches_to_joinAscInv ctx (.node id sub sib) hb hm
    exact ⟨hbl, hm'.left_matches, ⟨hm'.pos, hm'.le_bound, hbr, by omega, by omega, hm'.left_eq,
      hm'.right_eq, hm'.parent_eq, hm'.right_matches, hinv'⟩⟩
  | ⟨.right, id, sib⟩ :: ctx, sub, hb, hm => by
    obtain ⟨⟨hbl, hbr, _⟩, hm', hinv'⟩ :=
      balanced_matches_to_joinAscInv ctx (.node id sib sub) hb hm
    exact ⟨hbr, hm'.right_matches, ⟨hm'.pos, hm'.le_bound, hbl, by omega, by omega, hm'.right_eq,
      hm'.left_eq, hm'.parent_eq, hm'.left_matches,
      by simpa only [NodeTree.root, NodeTree.ht, Nat.max_comm] using hinv'⟩⟩

/-- State obtained from `s` after zeroing node `p`'s three pointer fields (`left`, `right`,
`parent`). -/
private def clearNodeState (base n ℓ p : ℕ) (s : Memory.State) : Memory.State :=
  ⟨Function.update (Function.update (Function.update s.mem
    (levelBase base n ℓ + p) 0)
    (levelBase base n ℓ + nodeCount n + p) 0)
    (levelBase base n ℓ + 2 * nodeCount n + p) 0, s.frontier⟩

/-- Clears node `p`'s link fields and disconnects `sib.root`'s parent pointer before joining in
`splitAtStepP`. -/
private theorem splitAtStep_clear_spec {p : ℕ} {sib tL tR orig : NodeTree}
    {s : Memory.State} (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 3 * n)
    (hnd_sib : sib.inorder.Nodup) (hp_nsib : p ∉ sib.inorder) (hp_norig : p ∉ orig.inorder)
    (hdisj_so : ∀ i ∈ sib.inorder, i ∉ orig.inorder)
    (hsubL : ∀ i ∈ tL.inorder, i ∈ orig.inorder) (hsubR : ∀ i ∈ tR.inorder, i ∈ orig.inorder)
    (hmsib : sib.Matches n (LevelMem.ofMem n base ℓ s.mem) p)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    ProgSpec w
      (if 0 < sib.root then Memory.write (levelBase base n ℓ + 2 * nodeCount n + sib.root) 0
       else pure ())
      (clearNodeState base n ℓ p s) 1
      fun _ s₂ =>
        s₂.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (p :: [sib.root].filter (· ≠ 0)) s.mem s₂.mem ∧
        (LevelMem.ofMem n base ℓ s₂.mem).NilZero ∧
        (∀ i, (LevelMem.ofMem n base ℓ s₂.mem).ownMask i ≤ 3) ∧
        sib.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
        tL.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 ∧
        tR.Matches n (LevelMem.ofMem n base ℓ s₂.mem) 0 := by
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hp2
  have hmod1 : OnlyModNodes base n ℓ [p] s.mem (clearNodeState base n ℓ p s).mem :=
    onlyModNodes_write3
  obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask (List.forall_mem_singleton.mpr hpN)
    (by simp [(Nat.ne_of_gt hp1).symm]) hnil hown
  refine (setRootParent_spec (s := clearNodeState base n ℓ p s) (S := [sib.root].filter (· ≠ 0))
    hfr (hwords.of_le (Nat.zero_le _)) hnd_sib (hmod1.preserves_tree_single hpN hp_nsib hmsib)
    (fun h => by simp [h])).weaken le_rfl fun _ s₂ ⟨hfr2, hmodu, hM2, hmsib2⟩ => ?_
  obtain ⟨hnil2, hown2⟩ := hmodu.preserves_nilZero_ownMask
    (by simp [hmsib.root_lt_nodeCount]) (by simp) hnil1 hown1
  exact ⟨hfr2, (hmod1.trans hmodu).mono (by simp), hnil2, hown2, hmsib2,
    setRootParent_preserves_disj hM2 (fun i h1 h2 => hdisj_so i h1 (hsubL i h2))
      (hmod1.preserves_tree_single hpN (fun h => hp_norig (hsubL _ h)) hmL),
    setRootParent_preserves_disj hM2 (fun i h1 h2 => hdisj_so i h1 (hsubR i h2))
      (hmod1.preserves_tree_single hpN (fun h => hp_norig (hsubR _ h)) hmR)⟩

/-- Combinatorial disjointness and non-collision facts for one `splitAtStepP` join. -/
private theorem splitAtStep_nodup_ne {p xMid : ℕ} {side : Side} {sib tL tR orig : NodeTree}
    {M : LevelMem n} (hxMid1 : 1 ≤ xMid) (horig_ne : orig ≠ .nil)
    (hnd_p : (mkPair side p orig sib).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n M 0) (hmR : tR.Matches n M 0) :
    (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder.Nodup ∧
      (side = .left → orig.root ≠ sib.root) := by
  obtain ⟨hp_norig, hp_nsib, hnd_orig, hnd_sib, hdisj_os⟩ :=
    (mkPair_nodup_iff side p orig sib).mp hnd_p
  have hsubL : ∀ i ∈ tL.inorder, i ∈ orig.inorder := fun _ h =>
    hin ▸ List.mem_append_left _ (List.mem_append_left _ h)
  have hsubR : ∀ i ∈ tR.inorder, i ∈ orig.inorder := fun _ h => hin ▸ List.mem_append_right _ h
  refine ⟨NodeTree.nodup_node_iff.mpr ?_, fun hside h => ?_⟩
  · rw [← hin] at hnd_orig
    cases side
    · exact ⟨fun h => hp_norig (hsubR _ h), hp_nsib, (List.nodup_append.mp hnd_orig).2.1, hnd_sib,
        fun i hR => hdisj_os i (hsubR i hR)⟩
    · exact ⟨hp_nsib, fun h => hp_norig (hsubL _ h), hnd_sib,
        (List.nodup_append.mp (List.nodup_append.mp hnd_orig).1).1,
        fun i hs hL => hdisj_os i (hsubL i hL) hs⟩
  · subst hside
    cases orig with
    | nil => exact absurd rfl horig_ne
    | node oid ol or_ =>
      have hoid_in : oid ∈ (NodeTree.node oid ol or_).inorder := by simp [NodeTree.inorder]
      cases sib with
      | nil =>
        rw [← hin] at hoid_in
        rcases List.mem_append.mp hoid_in with h1 | hR
        · rcases List.mem_append.mp h1 with hL | hx
          · exact Nat.ne_of_gt (hmL.mem_bounds hL).1 h
          · exact Nat.ne_of_gt (List.mem_singleton.mp hx ▸ hxMid1) h
        · exact Nat.ne_of_gt (hmR.mem_bounds hR).1 h
      | node sid _ _ =>
        exact hdisj_os oid hoid_in ((show oid = sid from h) ▸ by simp [NodeTree.inorder])

/-- Single ascent step of `splitAtStepP` on frame `⟨side, p, sib⟩`, unified across left and right
zipper sides (`memoryCost ≤ 7 + 105 * (1 + |(side.pick sib tR).ht - (side.pick tL sib).ht|)`). -/
private theorem splitAtStepP_spec {p xMid : ℕ} {side : Side}
    {sib tL tR orig : NodeTree} {ctx' : List ZipperFrame} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hxMid1 : 1 ≤ xMid) (horig_ne : orig ≠ .nil)
    (hbL : tL.Balanced) (hbR : tR.Balanced)
    (hnd : (plug (⟨side, p, sib⟩ :: ctx') orig).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hinv : JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) (⟨side, p, sib⟩ :: ctx') orig.root
      orig.ht) :
    ProgSpec w (splitAtStepP (![levelBase base n ℓ, nodeCount n, n],
        (tL.root, tR.root, orig.root, p))) s
      (7 + 105 * (1 + ((side.pick sib tR).ht - (side.pick tL sib).ht) +
        ((side.pick tL sib).ht - (side.pick sib tR).ht))) fun q s₃ =>
        s₃.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder
          s.mem s₃.mem ∧
        ∃ J' : NodeTree,
          J'.Balanced ∧
          J'.inorder = (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder ∧
          q = ((if side = .right then J'.root else tL.root),
               (if side = .right then tR.root else J'.root), p, ctxParent ctx') ∧
          max (side.pick sib tR).ht (side.pick tL sib).ht ≤ J'.ht ∧
          J'.ht ≤ max (side.pick sib tR).ht (side.pick tL sib).ht + 1 ∧
          J'.Matches n (LevelMem.ofMem n base ℓ s₃.mem) 0 := by
  set aT := side.pick sib tR
  set bT := side.pick tL sib
  have hpN : p < nodeCount n := Nat.lt_succ_of_le hinv.le_bound
  have hlt := field_addr_lt_frontier hfr
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  have hnd_p : (mkPair side p orig sib).inorder.Nodup := nodup_of_plug (by cases side <;> exact hnd)
  obtain ⟨hp_norig, hp_nsib, _, hnd_sib, hdisj_os⟩ := (mkPair_nodup_iff side p orig sib).mp hnd_p
  obtain ⟨hnd_J, hne_left⟩ := splitAtStep_nodup_ne hxMid1 horig_ne hnd_p hin hmL hmR
  have ⟨hLp, hRp⟩ : (LevelMem.ofMem n base ℓ s.mem).left p = (side.pick sib orig).root ∧
      (LevelMem.ofMem n base ℓ s.mem).right p = (side.pick orig sib).root := by
    cases side
    exacts [⟨hinv.child_eq, hinv.sib_eq⟩, ⟨hinv.sib_eq, hinv.child_eq⟩]
  dsimp only [splitAtStepP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (105 * (1 + (aT.ht - bT.ht) + (bT.ht - aT.ht)) + 0))))))))
    (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_bind (hlt 2 (by decide) p hpN) ?_
  rw [mem_parent_of_ofMem hpN hinv.parent_eq]
  refine ProgSpec.read_children_bind hfr hpN hLp hRp
    (ProgSpec.write_bind (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt 0 (by decide) p hpN)
      hfit0 (ProgSpec.write_bind (by simpa only [Nat.one_mul] using hlt 1 (by decide) p hpN) hfit0
        (ProgSpec.write_bind (hlt 2 (by decide) p hpN) hfit0 ?_)))
  dsimp only
  refine Eq.ndrec (motive := fun prog => ProgSpec w prog (clearNodeState base n ℓ p s) _ _) ?_
    (by cases side
        · dsimp only [aT, bT, Side.pick]
          simp only [hne_left rfl, reduceCtorEq, ↓reduceIte]
          rfl
        · dsimp only [aT, bT, Side.pick]
          simp only [↓reduceIte]
          rfl :
      (do
        let _ ← (if 0 < sib.root then
          Memory.write (levelBase base n ℓ + 2 * nodeCount n + sib.root) 0 else pure ())
        let j' ← joinP ![levelBase base n ℓ, nodeCount n, n, aT.root, p, bT.root]
        pure (if side = .right then j' else tL.root,
          if side = .right then tR.root else j', p, ctxParent ctx')) = _)
  refine ProgSpec.bind (splitAtStep_clear_spec hfr hwords hnil hown hinv.pos hinv.le_bound hnd_sib
    hp_nsib hp_norig (fun i hs ho => hdisj_os i ho hs)
    (fun _ h => hin ▸ List.mem_append_left _ (List.mem_append_left _ h))
    (fun _ h => hin ▸ List.mem_append_right _ h) hinv.sib_matches hmL hmR) ?_
  rintro _ s₂ ⟨hfr2, hmod2, hnil2, hown2, hmsib2, hmL2, hmR2⟩
  have hsb_sib := hinv.sib_balanced
  refine (ProgSpec.of_triple (joinP_spec (w := w) (hfr2 ▸ hfr) hwords hnil2 hown2
    hinv.pos hinv.le_bound (by cases side <;> dsimp only [aT, Side.pick] <;> assumption)
    (by cases side <;> dsimp only [bT, Side.pick] <;> assumption) hnd_J
    (by cases side <;> dsimp only [aT, Side.pick] <;> assumption)
    (by cases side <;> dsimp only [bT, Side.pick] <;> assumption))).bind ?_
  rintro _ _ ⟨hfr3, hmod3, J', hbJ', hinJ', hrtJ', hloJ', hhiJ', hmJ'⟩
  refine ProgSpec.pure ⟨hfr3.trans hfr2, (hmod2.trans hmod3).mono fun i hi => ?_,
    J', hbJ', hinJ', by rw [hrtJ'], hloJ', hhiJ', hmJ'⟩
  simp only [List.mem_append, List.mem_cons, List.mem_filter, List.not_mem_nil, or_false,
    decide_eq_true_eq] at hi
  rcases hi with (rfl | ⟨rfl, hne⟩) | h3
  · simp [NodeTree.inorder]
  · cases side <;> simp [aT, bT, Side.pick, NodeTree.inorder, root_mem_inorder_of_ne_zero hne]
  · exact h3

/-- Frame preservation across one `splitAtStepP` join: lifts `NilZero`, `ownMask`, the untouched
split half, and the remaining zipper invariant `JoinAscInv`. -/
private theorem splitAtLoop_step_frame {p xMid : ℕ} {side : Side}
    {sib tL tR orig J' : NodeTree} {ctx' : List ZipperFrame} {m₁ m₂ : ℕ → ℕ}
    (hnil : (LevelMem.ofMem n base ℓ m₁).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ m₁).ownMask i ≤ 3)
    (hnd : (plug ctx' (mkPair side p orig sib)).inorder.Nodup)
    (hin : tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder)
    (hmL : tL.Matches n (LevelMem.ofMem n base ℓ m₁) 0)
    (hmR : tR.Matches n (LevelMem.ofMem n base ℓ m₁) 0)
    (hinv' : JoinAscInv n (LevelMem.ofMem n base ℓ m₁) ctx' p (mkPair side p orig sib).ht)
    (hmod3 : OnlyModNodes base n ℓ
      (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder m₁ m₂)
    (hinJ' : J'.inorder = (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder)
    (hmJ' : J'.Matches n (LevelMem.ofMem n base ℓ m₂) 0) :
    (∀ i ∈ (NodeTree.node p (side.pick sib tR) (side.pick tL sib)).inorder,
      i ∈ (mkPair side p orig sib).inorder) ∧
    (LevelMem.ofMem n base ℓ m₂).NilZero ∧
    (∀ i, (LevelMem.ofMem n base ℓ m₂).ownMask i ≤ 3) ∧
    (if side = .right then tR else tL).Matches n (LevelMem.ofMem n base ℓ m₂) 0 ∧
    JoinAscInv n (LevelMem.ofMem n base ℓ m₂) ctx' p (mkPair side p orig sib).ht := by
  set aT := side.pick sib tR
  set bT := side.pick tL sib
  obtain ⟨hp_norig, _, hnd_orig, _, hdisj_os⟩ :=
    (mkPair_nodup_iff side p orig sib).mp (nodup_of_plug hnd)
  have hS3_sub : ∀ i ∈ (NodeTree.node p aT bT).inorder, i < nodeCount n := fun i hi =>
    Nat.lt_succ_of_le (hmJ'.mem_bounds (hinJ'.symm ▸ hi)).2
  obtain ⟨hnil3, hown3⟩ := hmod3.preserves_nilZero_ownMask hS3_sub
    (fun h => Nat.not_succ_le_zero 0 (hmJ'.mem_bounds (hinJ'.symm ▸ h)).1) hnil hown
  have hsubL : ∀ i ∈ tL.inorder, i ∈ orig.inorder := fun _ h =>
    hin ▸ List.mem_append_left _ (List.mem_append_left _ h)
  have hsubR : ∀ i ∈ tR.inorder, i ∈ orig.inorder := fun _ h => hin ▸ List.mem_append_right _ h
  have hjoin_in_p (i : ℕ) (hi : i ∈ (NodeTree.node p aT bT).inorder) :
      i ∈ (mkPair side p orig sib).inorder := by
    rw [mkPair_mem_inorder_iff]
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at hi
    cases side <;> simp only [aT, bT, Side.pick] at hi <;> rcases hi with (h1 | rfl) | h2
    exacts [Or.inl (hsubR i h1), Or.inr (Or.inl rfl), Or.inr (Or.inr h2),
      Or.inr (Or.inr h1), Or.inr (Or.inl rfl), Or.inl (hsubL i h2)]
  have hdisj_other (i : ℕ) (hi : i ∈ (if side = .right then tR else tL).inorder)
      (h3 : i ∈ (NodeTree.node p aT bT).inorder) : False := by
    rw [← hin] at hnd_orig
    simp only [NodeTree.inorder, List.mem_append, List.mem_singleton] at h3
    cases side <;> simp only [reduceCtorEq, ↓reduceIte, aT, bT, Side.pick] at hi h3 <;>
      rcases h3 with (h1 | rfl) | h2
    exacts [(List.nodup_append.mp hnd_orig).2.2 i (by simp [hi]) i h1 rfl, hp_norig (hsubL i hi),
      hdisj_os i (hsubL i hi) h2, hdisj_os i (hsubR i hi) h1, hp_norig (hsubR i hi),
      (List.nodup_append.mp hnd_orig).2.2 i (by simp [h2]) i hi rfl]
  exact ⟨hjoin_in_p, hnil3, hown3,
    hmod3.preserves_tree hS3_sub hdisj_other
      (by cases side <;> simp only [reduceCtorEq, ↓reduceIte] <;> assumption),
    joinAscInv_pres hS3_sub hmod3
      (fun i hi h3 => disjoint_sub_zipperNodes hnd i (hjoin_in_p i h3) hi) hinv'⟩

/-- Bottom-up split loop of `splitAtP`: ascends `ctx` joining siblings into `(tL, tR)` with
telescoping cost `≤ 220 * ctx.length + 105 * (H - tL.ht) + 105 * (H - tR.ht)` where
`H = (plug ctx orig).ht`. -/
private theorem splitAtLoop_spec (hwords : Fits w (4 * n + 32)) :
    ∀ (ctx : List ZipperFrame) (fuel : ℕ) (tL tR orig : NodeTree) (xMid : ℕ) (s : Memory.State),
      ctx.length ≤ fuel →
      levelBase base n ℓ + levelStride n ≤ s.frontier →
      (LevelMem.ofMem n base ℓ s.mem).NilZero →
      (∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3) →
      1 ≤ xMid → orig ≠ .nil →
      tL.Balanced → tR.Balanced →
      tL.ht ≤ orig.ht → tR.ht ≤ orig.ht →
      (plug ctx orig).inorder.Nodup →
      tL.inorder ++ [xMid] ++ tR.inorder = orig.inorder →
      tL.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      tR.Matches n (LevelMem.ofMem n base ℓ s.mem) 0 →
      JoinAscInv n (LevelMem.ofMem n base ℓ s.mem) ctx orig.root orig.ht →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2.2.2) splitAtStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel (tL.root, tR.root, orig.root, ctxParent ctx)) s
        (220 * ctx.length + 105 * ((plug ctx orig).ht - tL.ht) +
          105 * ((plug ctx orig).ht - tR.ht)) fun res s' =>
          s'.frontier = s.frontier ∧
          OnlyModNodes base n ℓ (plug ctx orig).inorder s.mem s'.mem ∧
          ∃ Lf Rf : NodeTree,
            Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2.1 ∧
            Lf.ht ≤ (plug ctx orig).ht ∧ Rf.ht ≤ (plug ctx orig).ht ∧
            Lf.inorder ++ [xMid] ++ Rf.inorder = (plug ctx orig).inorder ∧
            Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
            Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  intro ctx
  induction ctx with
  | nil =>
    intro _ tL tR _ _ s _ _ _ _ _ _ hbL hbR hLle hRle _ hin hmL hmR _
    dsimp only [ctxParent]
    rw [boundedWhile_of_not (fun _ (st : ℕ × ℕ × ℕ × ℕ) => 0 < st.2.2.2) _ _ _ _ (by simp)]
    exact ProgSpec.weaken (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, tL, tR, hbL, hbR, rfl, rfl,
        hLle, hRle, hin, hmL, hmR⟩)
  | cons f ctx' ih =>
    intro fuel tL tR orig xMid s hle hfr hnil hown hxMid1 horig_ne hbL hbR hLle hRle hnd hin
      hmL hmR hinv
    cases fuel with
    | zero => simp at hle
    | succ fuel' =>
      rcases f with ⟨side, p, sib⟩
      set pTree := mkPair side p orig sib
      have ⟨hp1, _, _, hpd1, hpd2, _, _, _, _, htail⟩ := hinv
      have hplug_eq := plug_cons ⟨side, p, sib⟩ ctx' orig
      have hH_ge := ht_le_plug_ht ctx' pTree
      dsimp only [ctxParent]
      refine ProgSpec.boundedWhile_pos (show 0 < p from hp1)
        (ProgSpec.bind_dep (splitAtStepP_spec hfr hwords hnil hown hxMid1 horig_ne
          hbL hbR hnd hin hmL hmR hinv) ?_)
      rintro q s₃ ⟨hfr3, hmod3, J', hbJ', hinJ', hq, hloJ', hhiJ', hmJ'⟩
      subst hq
      obtain ⟨hjoin_in_p, hnil3, hown3, hmOther3, hinv3⟩ := splitAtLoop_step_frame hnil hown
        (hplug_eq ▸ hnd) hin hmL hmR
        (by cases side <;> simpa only [pTree, mkPair, NodeTree.ht, Nat.max_comm] using htail)
        hmod3 hinJ' hmJ'
      let L' := side.pick J' tL
      let R' := side.pick tR J'
      have hih := ih fuel' L' R' pTree xMid s₃ (Nat.le_of_succ_le_succ hle) (hfr3 ▸ hfr) hnil3
        hown3 hxMid1 (by cases side <;> simp [pTree, mkPair])
        (by cases side <;> assumption) (by cases side <;> assumption)
        (by cases side <;> simp only [L', Side.pick, pTree, mkPair_ht] at hhiJ' ⊢ <;> omega)
        (by cases side <;> simp only [R', Side.pick, pTree, mkPair_ht] at hhiJ' ⊢ <;> omega)
        (hplug_eq ▸ hnd)
        (by cases side <;> simp [L', R', Side.pick, pTree, mkPair, hinJ',
              NodeTree.inorder, List.append_assoc, ← hin])
        (by cases side <;> simp only [reduceCtorEq, ↓reduceIte] at hmOther3 <;> assumption)
        (by cases side <;> simp only [reduceCtorEq, ↓reduceIte] at hmOther3 <;> assumption)
        (by simpa only [pTree, mkPair_root] using hinv3)
      have hst : ((if side = .right then J'.root else tL.root),
          (if side = .right then tR.root else J'.root), p, ctxParent ctx') =
          (L'.root, R'.root, pTree.root, ctxParent ctx') := by cases side <;> rfl
      rw [hplug_eq, hst]
      refine ⟨220 * ctx'.length + 105 * ((plug ctx' pTree).ht - L'.ht) +
        105 * ((plug ctx' pTree).ht - R'.ht), ?_,
        hih.weaken le_rfl fun _ _ ⟨hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf,
          hin4, hmLf, hmRf⟩ => ⟨hfr4.trans hfr3,
            (hmod3.trans hmod4).mono fun i hi => (List.mem_append.mp hi).elim
              (fun h3 => (mem_plug_inorder_iff ctx' pTree i).mpr (Or.inl (hjoin_in_p i h3))) id,
            Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4, hmLf, hmRf⟩⟩
      cases side <;>
        simp only [List.length_cons, L', R', Side.pick, pTree, mkPair_ht]
          at hloJ' hhiJ' hH_ge ⊢ <;> omega

/-- Canonical `Memory.Triple` specification of `splitAtP`: isolates `x` and splits `t` into
balanced `(L, R)` with `L.inorder ++ [x] ++ R.inorder = t.inorder` in `≤ 440 * t.ht + 10`
memory operations. -/
theorem splitAtP_spec {x : ℕ} {t : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbt : t.Balanced) (hnd : t.inorder.Nodup) (hx : x ∈ t.inorder)
    (hm : t.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (splitAtP ![levelBase base n ℓ, nodeCount n, n, x]) (440 * t.ht + 10)
      fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ t.inorder s.mem s'.mem ∧
        ∃ Lf Rf : NodeTree,
          Lf.Balanced ∧ Rf.Balanced ∧ Lf.root = res.1 ∧ Rf.root = res.2 ∧
          Lf.ht ≤ t.ht ∧ Rf.ht ≤ t.ht ∧
          Lf.inorder ++ [x] ++ Rf.inorder = t.inorder ∧
          Lf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 ∧
          Rf.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  have hht := hm.ht_le
  obtain ⟨ctx, l, r, rfl⟩ := exists_zipper_of_mem_inorder hx
  obtain ⟨⟨hbl, hbr, _⟩, hm_x, hinv_x⟩ := balanced_matches_to_joinAscInv ctx (.node x l r) hbt hm
  have hxN : x < nodeCount n := Nat.lt_succ_of_le hm_x.le_bound
  have hlt := field_addr_lt_frontier hfr
  have hfit0 : Fits w 0 := hwords.of_le (Nat.zero_le _)
  obtain ⟨hx_nl, hx_nr, hnd_l, hnd_r, hl_r⟩ := NodeTree.nodup_node_iff.mp (nodup_of_plug hnd)
  have hlen := length_add_ht_le_plug_ht ctx (.node x l r)
  dsimp only [splitAtP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ProgSpec.weaken (C₁ := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    ((220 * ctx.length + 105 * ((plug ctx (.node x l r)).ht - l.ht) +
      105 * ((plug ctx (.node x l r)).ht - r.ht)) + 0))))))))) (by omega) (fun _ _ h => h) ?_
  refine ProgSpec.read_children_bind hfr hxN hm_x.left_eq hm_x.right_eq
    (ProgSpec.read_bind (hlt 2 (by decide) x hxN) ?_)
  rw [mem_parent_of_ofMem hxN hm_x.parent_eq]
  set S0 := [l.root, r.root, x].filter (· ≠ 0)
  have hS0_sub : ∀ i ∈ S0, i < nodeCount n := by
    simp [S0, hm_x.left_matches.root_lt_nodeCount, hm_x.right_matches.root_lt_nodeCount, hxN]
  have hS0_in (i : ℕ) (hi : i ∈ S0) : i ∈ (NodeTree.node x l r).inorder := by
    obtain ⟨h1, hne⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl <;>
      simp [NodeTree.inorder, root_mem_inorder_of_ne_zero, of_decide_eq_true hne]
  refine ProgSpec.bind (setRootParent_spec (S := S0) hfr hfit0 hnd_l hm_x.left_matches
    (fun h => by simp [S0, h])) ?_
  rintro _ s₁ ⟨hfr1, hmod1, hM1, hmL1⟩
  refine ProgSpec.bind (setRootParent_spec (S := S0) (hfr1 ▸ hfr) hfit0 hnd_r
    (setRootParent_preserves_disj hM1 hl_r hm_x.right_matches) (fun h => by simp [S0, h])) ?_
  rintro _ s₂ ⟨hfr2, hmodR, hM2, hmR2⟩
  have hfr2' : s₂.frontier = s.frontier := hfr2.trans hfr1
  have hlt2 := field_addr_lt_frontier (hfr2' ▸ hfr)
  refine ProgSpec.write_bind
    (by simpa only [Nat.zero_mul, Nat.add_zero] using hlt2 0 (by decide) x hxN) hfit0
    (ProgSpec.write_bind (by simpa only [Nat.one_mul] using hlt2 1 (by decide) x hxN) hfit0
      (ProgSpec.write_bind (hlt2 2 (by decide) x hxN) hfit0 ?_))
  dsimp only
  set s₃ := clearNodeState base n ℓ x s₂
  have hmod23 : OnlyModNodes base n ℓ [x] s₂.mem s₃.mem := onlyModNodes_write3
  have hxS : x ∈ S0 := by simp [S0, Nat.ne_of_gt hm_x.pos]
  have hmod03 : OnlyModNodes base n ℓ S0 s.mem s₃.mem :=
    ((hmod1.trans hmodR).trans hmod23).mono fun _ hi =>
      (List.mem_append.mp hi).elim (fun h => (List.mem_append.mp h).elim id id)
        fun h => List.mem_singleton.mp h ▸ hxS
  obtain ⟨hnil3, hown3⟩ := hmod03.preserves_nilZero_ownMask hS0_sub (by simp [S0]) hnil hown
  refine (splitAtLoop_spec (w := w) hwords ctx (3 * n + 1) l r (.node x l r) x s₃ (by omega)
    (hfr2' ▸ hfr) hnil3 hown3 hm_x.pos (by simp) hbl hbr
    (Nat.le_succ_of_le (Nat.le_max_left ..)) (Nat.le_succ_of_le (Nat.le_max_right ..)) hnd rfl
    (hmod23.preserves_tree_single hxN hx_nl
      (setRootParent_preserves_disj hM2 (fun i h1 h2 => hl_r i h2 h1) hmL1))
    (hmod23.preserves_tree_single hxN hx_nr hmR2)
    (joinAscInv_pres hS0_sub hmod03
      (fun i hi hiS => disjoint_sub_zipperNodes hnd i (hS0_in i hiS) hi) hinv_x)).bind ?_
  rintro _ _ ⟨hfr4, hmod4, Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4, hmLf, hmRf⟩
  exact ProgSpec.pure ⟨hfr4.trans hfr2',
    (hmod03.trans hmod4).mono fun i hi => (List.mem_append.mp hi).elim
      (fun h => (mem_plug_inorder_iff ..).mpr (Or.inl (hS0_in i h))) id,
    Lf, Rf, hbLf, hbRf, hrtLf, hrtRf, hleLf, hleRf, hin4, hmLf, hmRf⟩

/-! ## Verification of `join2P` -/

/-- Rightmost-node descent loop of `join2P`: finds the last node of `t.inorder` in `≤ t.ht` reads.
-/
private theorem rightmostLoop_spec {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier) :
    ∀ (t : NodeTree) (fuel par : ℕ), t ≠ .nil → t.ht ≤ fuel →
      t.Matches n (LevelMem.ofMem n base ℓ s.mem) par →
      ProgSpec w (boundedWhile (fun _ st => 0 < st.2) rightmostStepP
        ![levelBase base n ℓ, nodeCount n, n] fuel
        (t.root, s.mem (levelBase base n ℓ + nodeCount n + t.root))) s t.ht fun res s' =>
          res.2 = 0 ∧ s' = s ∧ res.1 ∈ t.inorder ∧ ∃ pre, t.inorder = pre ++ [res.1] := by
  intro t
  induction t with
  | nil => exact fun _ _ h => absurd rfl h
  | node x l r _ ihr =>
    intro fuel _ _ hle hm
    have hRx' := mem_right_of_ofMem (Nat.lt_succ_of_le hm.le_bound) hm.right_eq
    cases r with
    | nil =>
      dsimp only [NodeTree.root] at hRx' ⊢
      rw [hRx', boundedWhile_of_not (fun _ (st : ℕ × ℕ) => 0 < st.2) _ _ _ _ (by simp)]
      exact ProgSpec.weaken (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, rfl, by simp [NodeTree.inorder], l.inorder,
          by simp [NodeTree.inorder]⟩)
    | node rx rl rr =>
      cases fuel with
      | zero => simp [NodeTree.ht] at hle
      | succ fuel' =>
        dsimp only [NodeTree.root] at hRx' ⊢
        rw [hRx']
        have hht_eq : (NodeTree.node x l (.node rx rl rr)).ht =
            max l.ht (NodeTree.node rx rl rr).ht + 1 := rfl
        refine ProgSpec.weaken (C₁ := 1 + (NodeTree.node rx rl rr).ht) (by omega)
          (fun _ _ h => h) (ProgSpec.boundedWhile_pos (show 0 < rx from hm.right_matches.pos) ?_)
        dsimp only [rightmostStepP]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bind_assoc, pure_bind]
        have hrxN : rx < nodeCount n := Nat.lt_succ_of_le hm.right_matches.le_bound
        refine ProgSpec.read_bind
          (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) rx hrxN) ?_
        exact (ihr fuel' x (by simp) (by omega) hm.right_matches).weaken le_rfl
          fun _ _ ⟨hz, hs, hmem, pre, hpre⟩ =>
            ⟨hz, hs, List.mem_append_right _ hmem, l.inorder ++ [x] ++ pre,
              show l.inorder ++ [x] ++ (NodeTree.node rx rl rr).inorder = _ by
                rw [hpre, ← List.append_assoc]⟩

private theorem nodup_split_at_last_nil {x : ℕ} {pre : List ℕ} {Lf Rf : NodeTree}
    (hnd : (Lf.inorder ++ [x] ++ Rf.inorder).Nodup)
    (heq : Lf.inorder ++ [x] ++ Rf.inorder = pre ++ [x]) : Rf = .nil := by
  cases Rf with
  | nil => rfl
  | node z zl zr =>
    have hne : Lf.inorder ++ [x] ++ (NodeTree.node z zl zr).inorder ≠ [] := by
      simp [NodeTree.inorder]
    have h1 := congrArg List.getLast? heq
    rw [List.getLast?_eq_some_getLast hne,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at h1
    have hlast_in : x ∈ (NodeTree.node z zl zr).inorder := by
      rw [← Option.some.inj h1, List.getLast_append_of_ne_nil _ (by simp [NodeTree.inorder])]
      exact List.getLast_mem _
    exact absurd rfl ((List.nodup_append.mp hnd).2.2 x (by simp) x hlast_in)

/-- Canonical `Memory.Triple` specification of `join2P`: joins balanced trees `tA` and `tB`
without a middle node in `≤ 550 * (tA.ht + tB.ht + 1) + 20` memory operations. -/
theorem join2P_spec {tA tB : NodeTree} {s : Memory.State}
    (hfr : levelBase base n ℓ + levelStride n ≤ s.frontier)
    (hwords : Fits w (4 * n + 32))
    (hnil : (LevelMem.ofMem n base ℓ s.mem).NilZero)
    (hown : ∀ i, (LevelMem.ofMem n base ℓ s.mem).ownMask i ≤ 3)
    (hbA : tA.Balanced) (hbB : tB.Balanced)
    (hnd : (tA.inorder ++ tB.inorder).Nodup)
    (hmA : tA.Matches n (LevelMem.ofMem n base ℓ s.mem) 0)
    (hmB : tB.Matches n (LevelMem.ofMem n base ℓ s.mem) 0) :
    Memory.Triple w s (join2P ![levelBase base n ℓ, nodeCount n, n, tA.root, tB.root])
      (550 * (tA.ht + tB.ht + 1) + 20) fun res s' =>
        s'.frontier = s.frontier ∧
        OnlyModNodes base n ℓ (tA.inorder ++ tB.inorder) s.mem s'.mem ∧
        ∃ t' : NodeTree,
          t'.Balanced ∧ t'.inorder = tA.inorder ++ tB.inorder ∧ t'.root = res ∧
          t'.ht ≤ max tA.ht tB.ht + 1 ∧
          t'.Matches n (LevelMem.ofMem n base ℓ s'.mem) 0 := by
  refine ProgSpec.to_triple ?_
  dsimp only [join2P]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  cases tA with
  | nil =>
    exact ProgSpec.weaken (Nat.zero_le _) (fun _ _ h => h)
      (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, tB, hbB, rfl, rfl,
        by simp [NodeTree.ht], hmB⟩)
  | node aid al ar =>
    simp only [NodeTree.root, Nat.ne_of_gt hmA.pos, ↓reduceIte]
    cases tB with
    | nil =>
      exact ProgSpec.weaken (Nat.zero_le _) (fun _ _ h => h)
        (ProgSpec.pure ⟨rfl, OnlyModNodes.refl s.mem, .node aid al ar, hbA,
          by simp [NodeTree.inorder], rfl, by simp [NodeTree.ht], hmA⟩)
    | node bid bl br =>
      simp only [Nat.ne_of_gt hmB.pos, ↓reduceIte]
      set tA' := NodeTree.node aid al ar
      set tB' := NodeTree.node bid bl br
      have hnd_A : tA'.inorder.Nodup := (List.nodup_append.mp hnd).1
      have hhtA := hmA.ht_le
      refine ProgSpec.weaken (C₁ := 1 + (tA'.ht + ((440 * tA'.ht + 10) +
        (105 * (1 + tA'.ht + tB'.ht))))) (by omega) (fun _ _ h => h) ?_
      have haidN : aid < nodeCount n := Nat.lt_succ_of_le hmA.le_bound
      refine ProgSpec.read_bind
        (by simpa only [Nat.one_mul] using field_addr_lt_frontier hfr 1 (by decide) aid haidN)
        ((rightmostLoop_spec (w := w) hfr tA' (3 * n + 1) 0 (by simp [tA']) (by omega) hmA).bind ?_)
      rintro rm s₀ ⟨_, hs0, hrm_mem, pre, hpre⟩
      subst hs0
      refine (ProgSpec.of_triple
        (splitAtP_spec (w := w) hfr hwords hnil hown hbA hnd_A hrm_mem hmA)).bind ?_
      rintro sp s₁ ⟨hfr1, hmod1, Lf, Rf, hbLf, _, hrtLf, _, hleLf, _, hin_sp, hmLf, _⟩
      have hRf_nil := nodup_split_at_last_nil (hin_sp.symm ▸ hnd_A) (hin_sp.trans hpre)
      have hLf_in : Lf.inorder ++ [rm.1] = tA'.inorder := by
        simpa [hRf_nil, NodeTree.inorder] using hin_sp
      have hSA_sub : ∀ i ∈ tA'.inorder, i < nodeCount n := fun i hi =>
        Nat.lt_succ_of_le (hmA.mem_bounds hi).2
      obtain ⟨hnil1, hown1⟩ := hmod1.preserves_nilZero_ownMask hSA_sub
        (fun h => Nat.not_succ_le_zero 0 (hmA.mem_bounds h).1) hnil hown
      have hmB1 := hmod1.preserves_tree hSA_sub
        (fun i hi hA => (List.nodup_append.mp hnd).2.2 i hA i hi rfl) hmB
      have hrm_b := hmA.mem_bounds hrm_mem
      rw [← hrtLf]
      refine (ProgSpec.of_triple (joinP_spec (w := w) (hfr1 ▸ hfr) hwords hnil1 hown1
        hrm_b.1 hrm_b.2 hbLf hbB (by simpa [NodeTree.inorder, hLf_in] using hnd) hmLf
        hmB1)).weaken (by omega) ?_
      rintro res _ ⟨hfr2, hmod2, t', hb', hin', hrt', _, hhi', hm'⟩
      exact ⟨hfr2.trans hfr1, (hmod1.trans hmod2).mono (by simp [NodeTree.inorder, hLf_in]),
        t', hb', by simpa [NodeTree.inorder, hLf_in] using hin', hrt', by omega, hm'⟩

end SplitVerification

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
