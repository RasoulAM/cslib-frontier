/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTable
public import CslibFrontier.Computability.WordRAM.LayoutVolume
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionRowForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkForms
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoomCapacity
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# The row writer's word bound is linear in the volume

The row writer of `NativeDecidingGraph.Block.rows_program`, and with it the program of
`NativeDecidingGraph.Block.PrepProgram`, writes the rows of an iteration in any word size that
fits `NativeDecidingGraph.Block.writerCapacity`: its countdown and the largest
`NativeDecidingGraph.Block.rowBound` of its rows. This file shows that this bound is linear in
the volume, in the sense of `LayoutExpression.linear`: along a family of first visits, it is at
most a constant times the volume `B` times a polynomial in the scale `S`. It suffices that the
base count after the last visit is polynomial in `S`, and that the iteration's
`NativeDecidingGraph.Block.tableBound`, the first cursor's graph, width and guess words, the
shape table and the first row's address are linear in `B`.

Every row holds the registers of a visit, the initial registers of its frame and, for an earlier
visit, the arguments of the graph link into the next one. The register forms
(`NativeDecidingGraph.Block.initialState_forms`, `RegisterForms.routeBank`) give these as
expressions in the frame's words, with the base counts multiplied only by lane spans and fixed
numbers. Each frame of the iteration asks to fit its cursor's base, its frontier, its raw refresh
index, its width bound and its lane span (`NativeBlock.two_pow_laneBits_le_roomBound`), so these
are at most `tableBound`, and so is the countdown. Each earlier visit reads at most a constant
times the base count after the last visit times `tableBound` guess words (`guessRows_le`), and
the number of visits is at most that base count when it is nonzero, since a visit at least
doubles the bases. So every frame's guess words start below the first guess word plus a constant
times the square of that base count times `tableBound`.

## Main results

* `NativeDecidingGraph.Block.writerCapacity_mem_linear`: the word bound of the row writer is
  linear in the volume.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM NativeBlock LayoutExpression RegisterForms
open Turing.MultiTapeTM (PolyBounded)

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Every frame asks to fit the lane span of its block. -/
private theorem span_le_frameBound (x : FrameLayout) :
    2 ^ laneBits T.port x.suffix (T.degrees.headD T.port :: T.degrees.tail) ≤ frameBound T x :=
  le_max_of_le_left (le_max_of_le_left (two_pow_laneBits_le_roomBound ..))

/-- A frame asks to fit its width bound, its raw refresh index and its frontier. -/
private theorem words_le_frameBound (x : FrameLayout) :
    x.cursor.widthBound ≤ frameBound T x ∧ x.raw ≤ frameBound T x ∧
      x.frontier T ≤ frameBound T x := by
  have middle : x.cursor.widthBound ≤ middleBound T x :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
  have old : middleBound T x ≤ 2 * (2 ^ T.port * 2 ^ T.port) * middleBound T x ^ 2 :=
    (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [frameBound, scanBound, le_max_iff]
  omega

/-- A visit at least doubles the number of bases. -/
private theorem two_le_nextBases : 2 ≤ T.nextBases 1 := by
  have one := T.le_nextBases 1
  have degree := T.two_le_degree
  unfold BlockTables.nextBases at one ⊢
  cases h : T.degrees with
  | nil => simpa [h, beforeRefresh] using degree
  | cons j js =>
    have tag : 2 ≤ 2 ^ tagBits (2 ^ j) := ((Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos j)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))).trans (tagBits_capacity _).le
    rw [h] at one
    simp only [beforeRefresh, Nat.one_mul] at one ⊢
    rw [← Nat.mul_one (2 ^ tagBits (2 ^ j)), beforeRefresh_scale, Nat.mul_assoc] at one ⊢
    exact Nat.mul_le_mul tag (Nat.pos_of_ne_zero fun zero => by simp [zero] at one)

/-- Along `depth` visits from `n` bases and the cursor `c`, every frame asks to fit at most the
`tableBound` of the iteration, keeps the shape table, has at most the base count after the last
visit, has an allocated cursor unless it is the first, and starts its guess words below `depth`
times a bound on the guess words of one visit, after those of `c`. -/
private theorem frame_of_mem {E : ℕ} (degree : ∀ j ∈ T.degrees.headD T.port :: T.degrees.tail,
    2 ^ j ≤ E) {r shapes depth n raw : ℕ} {c : Cursor} {x : FrameLayout}
    (hx : x ∈ publicLayouts T r shapes depth n c raw) :
    frameBound T x ≤ tableBound T r shapes depth n c raw ∧ x.shapes = shapes ∧
      x.n ≤ T.outputBases depth n ∧ (CursorAllocated x.cursor ∨ x.cursor = c) ∧
      x.cursor.guesses ≤ c.guesses +
        depth * (8 * E * T.outputBases depth n * tableBound T r shapes depth n c raw) := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts] at hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_max_left .., rfl, T.le_outputBases _ _, .inr rfl, Nat.le_add_right ..⟩
    set f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    have room : frameBound T f ≤ tableBound T r shapes (k + 1) n c raw := le_max_left ..
    obtain ⟨frame, hshapes, nodes, first, guesses⟩ := ih hx
    have tail : tableBound T r shapes k (T.nextBases n) (f.nextCursor T) (raw + f.indexWords T) ≤
        tableBound T r shapes (k + 1) n c raw := le_max_right ..
    have words : f.guessWords T ≤
        8 * E * T.outputBases (k + 1) n * tableBound T r shapes (k + 1) n c raw :=
      (Nat.mul_le_mul_right 8 ((guessRows_le _ _ _ _ _ degree).trans (Nat.mul_le_mul_left E
        (Nat.mul_le_mul (T.le_outputBases _ _) ((span_le_frameBound T f).trans room))))).trans_eq
          (by ring)
    have more := Nat.mul_le_mul_left k (Nat.mul_le_mul_left (8 * E * T.outputBases (k + 1) n) tail)
    refine ⟨frame.trans tail, hshapes, nodes,
      .inl (first.elim id (· ▸ FrameLayout.nextCursor_allocated _ T)), ?_⟩
    change x.cursor.guesses ≤ c.guesses + f.guessWords T +
      k * (8 * E * T.outputBases (k + 1) n * _) at guesses
    rw [Nat.succ_mul]
    omega

/-- The words of frame `x` that a row of the writer holds: its base count is at most `s`, and
its other words are at most `b`. -/
private structure FrameWords (x : FrameLayout) (b s : ℕ) : Prop where
  nodes : x.n ≤ s
  count : x.n ≤ b
  span : 2 ^ x.suffix ≤ b
  field : x.cursor.widthBound ≤ b
  shapes : x.shapes ≤ b
  guesses : x.cursor.guesses ≤ b
  base : x.cursor.base ≤ b
  widths : x.cursor.widths ≤ b
  colors : x.cursor.graph.colors ≤ b
  offsets : x.cursor.graph.offsets ≤ b
  targets : x.cursor.graph.targets ≤ b
  shifts : x.cursor.graph.shifts ≤ b
  raw : x.raw ≤ b
  frontier : x.frontier T ≤ b

/-- A bound on the words of every frame of the iteration from `st`: its `tableBound`, the end of
its guess words (with `E` bounding the degrees), its shape table, its base count after the last
visit and its first cursor's width tape and graph. -/
private def frameCap (E : ℕ) (st : Visit.State) : ℕ :=
  tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw +
    (st.cursor.guesses + 8 * E * T.outputBases st.remaining st.n ^ 2 *
      tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw) + st.shapes +
    T.outputBases st.remaining st.n + (st.cursor.widths + st.cursor.graph.colors +
      st.cursor.graph.offsets + st.cursor.graph.targets + st.cursor.graph.shifts)

/-- The words of every frame of the iteration from `st` are at most any bound on its `frameCap`,
and its base count is at most the one after the last visit. -/
private theorem frameWords_of_mem {E : ℕ}
    (degree : ∀ j ∈ T.degrees.headD T.port :: T.degrees.tail, 2 ^ j ≤ E) {st : Visit.State}
    {x : FrameLayout}
    (hx : x ∈ publicLayouts T st.suffix st.shapes st.remaining st.n st.cursor st.raw) {b : ℕ}
    (hb : frameCap T E st ≤ b) : FrameWords T x b (T.outputBases st.remaining st.n) := by
  obtain ⟨frame, hshapes, nodes, first, guesses⟩ := frame_of_mem T degree hx
  obtain ⟨hw, hraw, hfront⟩ := words_le_frameBound T x
  have base := (x.base_le_frontier T).trans hfront
  have span : 2 ^ x.suffix ≤ frameBound T x :=
    (Nat.pow_le_pow_right two_pos (by rw [laneBits_eq]; omega)).trans (span_le_frameBound T x)
  unfold frameCap at hb
  set O := T.outputBases st.remaining st.n with hO
  set tb := tableBound T st.suffix st.shapes st.remaining st.n st.cursor st.raw
  have visits : st.remaining * O ≤ O ^ 2 := by
    rcases Nat.eq_zero_or_pos st.n with zero | pos
    · simp [hO, zero, T.outputBases_eq_mul_pow]
    rw [sq, hO, T.outputBases_eq_mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left
      (two_le_nextBases T) _).trans (Nat.le_mul_of_pos_left _ pos)))
  have scale : st.remaining * (8 * E * O * tb) ≤ 8 * E * O ^ 2 * tb := calc
    _ = 8 * E * (st.remaining * O) * tb := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ visits)
  have ptr (p : Cursor → ℕ) (hp : ∀ c, CursorAllocated c → p c ≤ c.base)
      (hst : p st.cursor ≤ b) : p x.cursor ≤ b := by
    rcases first with a | e
    · exact (hp _ a).trans (base.trans (frame.trans (by omega)))
    · exact e ▸ hst
  exact ⟨nodes, by omega, span.trans (frame.trans (by omega)), by omega, by omega, by omega,
    by omega, ptr (·.widths) (fun _ a => a.widths) (by omega),
    ptr (·.graph.colors) (fun _ a => a.colors) (by omega),
    ptr (·.graph.offsets) (fun _ a => a.offsets) (by omega),
    ptr (·.graph.targets) (fun _ a => a.targets) (by omega),
    ptr (·.graph.shifts) (fun _ a => a.shifts) (by omega), by omega, by omega⟩

/-- The words of a family of frames whose words are bounded by `B` and whose base counts are
bounded by `S`: the base count is polynomial in `S` and the other words are linear in `B`. -/
private theorem lin_frame {α : Type*} (B S : α → ℕ) (f : α → FrameLayout)
    (h : ∀ q, FrameWords T (f q) (B q) (S q)) :
    PolyBounded S (fun q => (f q).n) ∧
    Word (linear B S) (fun q => 2 ^ (f q).suffix) ∧
    CursorData (A := linear B S) (fun q => (f q).cursor) ∧
    Word (linear B S) (fun q => (f q).shapes) ∧
    Word (linear B S) (fun q => (f q).raw) ∧ Word (linear B S) (fun q => (f q).frontier T) :=
  ⟨by growth_poly [fun q => (h q).nodes], linear.of_le_volume fun q => (h q).span,
    ⟨⟨linear.of_le_volume fun q => (h q).colors, linear.of_le_volume fun q => (h q).offsets,
        linear.of_le_volume fun q => (h q).targets, linear.of_le_volume fun q => (h q).shifts⟩,
      linear.of_le_volume fun q => (h q).base, linear.of_le_volume fun q => (h q).widths,
      linear.of_le_volume fun q => (h q).guesses, linear.of_le_volume fun q => (h q).field⟩,
    linear.of_le_volume fun q => (h q).shapes, linear.of_le_volume fun q => (h q).raw,
    linear.of_le_volume fun q => (h q).frontier⟩

/-- A row of the writer at visit `st`, with the words of its frame bounded by `b` and `s`, the
base count of the next frame bounded by `s`, the next lane span bounded by `b`, and the registers
before and after the row bounded by `b`. -/
private structure RowBoundIn (i t : Params) (link : Bool) where
  st : Visit.State
  b : ℕ
  s : ℕ
  limits : FrameWords T (Visit.layout T st (if link then st.remaining + 1 else 0)) b s
  hNextN : (if link then T.nextBases st.n else 0) ≤ s
  hInputs : Finset.univ.sup (Visit.inputs st) ≤ b
  hSucc : Finset.univ.sup (Visit.inputs (if link then advanceRow T i t st else st)) ≤ b
  hNextSpan : 2 ^ (if link then T.inputLanes st.suffix st.remaining else 0) ≤ b

/-- The `rowBound` of every row of `RowBoundIn` is at most `C * (b + 1) * (s + 1) ^ e`. -/
private theorem exists_rowBound_le (i t : Params) (link : Bool) :
    ∃ C e : ℕ, ∀ q : RowBoundIn T i t link,
      rowBound T i t link q.st ≤ C * (q.b + 1) * (q.s + 1) ^ e := by
  let B : RowBoundIn T i t link → ℕ := fun q => q.b
  let S : RowBoundIn T i t link → ℕ := fun q => q.s
  let f : RowBoundIn T i t link → FrameLayout :=
    fun q => Visit.layout T q.st (if link then q.st.remaining + 1 else 0)
  obtain ⟨hn, hr, hc, hshapes, hraw, hfront⟩ := lin_frame T B S f RowBoundIn.limits
  have hCore := initialState_forms (A := linear B S) T i t hn hr hraw hshapes hc
  have hBank : Columns (linear B S) (fun q => visitWords T i t link q.st) := by
    cases link with
    | false =>
      simp only [visitWords, f, Bool.false_eq_true, ↓reduceIte, rowState,
        Data.banks] at hCore ⊢
      exact Columns.append hCore (Columns.constant _)
    | true =>
      have hNextN : PolyBounded S (fun q => T.nextBases q.st.n) :=
        PolyBounded.self.mono fun q => q.hNextN
      have darts : Word (linear B S) fun q => T.nextBases q.st.n * 2 ^ T.degrees.headD T.port :=
        (linear.of_polynomial hNextN).mul_right (Word.literal _)
      have lanes : Word (linear B S) fun q => 2 ^ T.inputLanes q.st.suffix q.st.remaining :=
        linear.of_le_volume fun q => q.hNextSpan
      simp only [visitWords, f, ↓reduceIte, rowState, Data.banks, Visit.layout] at hCore ⊢
      exact Columns.append hCore (routeBank _ (linear.of_polynomial hNextN)
        (shrinkSpan _ (laneSpan T.port T.degrees.tail lanes))
        (linear.of_le hfront fun _ => Nat.le_add_right ..) hfront (hfront.add darts)
        ((hfront.add darts).add darts))
  have hAddr : Word (linear B S) (fun q => q.st.address) :=
    linear.of_le_volume fun q => (Finset.le_sup (f := Visit.inputs q.st)
      (Finset.mem_univ (12 : Fin 14))).trans q.hInputs
  exact mem_linear.1 (((linear.of_le_volume fun q => q.hSucc).add (linear.sup hBank)).add
    (hAddr.add (Word.literal _)))

/-- If every row of `RowBoundIn` has `rowBound` at most `bound b s`, the rows written from `st`
with `k` linked rows left have `rowPeak` at most `bound g s`, when the rows end by `g`, `k ≤ g`
and every frame of the iteration has its words bounded by `g` and `s`. -/
private theorem rowPeak_le_of_bound {i t : Params} {g s : ℕ} (bound : ℕ → ℕ → ℕ)
    (hFit : ∀ link (q : RowBoundIn T i t link), rowBound T i t link q.st ≤ bound q.b q.s)
    (st : Visit.State) (k : ℕ) (hk : k ≤ g)
    (hSpace : st.address + rowSize T i t * (k + 1) ≤ g)
    (hSmall : ∀ x ∈ publicLayouts T st.suffix st.shapes (k + 1) st.n st.cursor st.raw,
      FrameWords T x g s) :
    rowPeak T i t k st ≤ bound g s := by
  have hStateWords : ∀ (u : Visit.State) (m : ℕ),
      let x := Visit.layout T u m
      FrameWords T x g s → u.remaining ≤ g → u.address ≤ g →
      Finset.univ.sup (Visit.inputs u) ≤ g := by
    intro u m x hx hRem hAddr
    refine Finset.sup_le fun j _ => ?_
    have hSufLe : u.suffix ≤ x.suffix := by
      change u.suffix ≤ T.inputLanes u.suffix m
      rw [T.inputLanes_eq]; omega
    fin_cases j <;> first
      | exact hx.count | exact hRem | exact hx.shapes | exact hx.base
      | exact hx.guesses | exact hx.field | exact hx.raw | exact hAddr
      | exact hx.widths | exact hx.colors | exact hx.offsets | exact hx.targets
      | exact hx.shifts | exact hSufLe.trans ((Nat.lt_two_pow_self).le.trans hx.span)
  induction k generalizing st with
  | zero =>
    have hx := hSmall _ List.mem_cons_self
    have hSW := hStateWords ({ st with remaining := 0 }) 0 hx (Nat.zero_le _)
      ((Nat.le_add_right ..).trans hSpace)
    exact hFit false ⟨{ st with remaining := 0 }, g, s, hx, Nat.zero_le _,
      hSW, hSW, (Nat.two_pow_pos _).trans_le hx.span⟩
  | succ k ih =>
    let a : Visit.State := { st with remaining := k }
    let u := advanceRow T i t a
    have hx := hSmall _ List.mem_cons_self
    have hTail : ∀ y ∈ publicLayouts T u.suffix u.shapes (k + 1) u.n u.cursor u.raw,
        FrameWords T y g s := fun y hy => hSmall y (List.mem_cons_of_mem _ hy)
    have hNext := hTail _ List.mem_cons_self
    have hAfter : u.address + rowSize T i t * (k + 1) ≤ g := by
      change st.address + rowSize T i t + rowSize T i t * (k + 1) ≤ g
      rw [Nat.add_right_comm, Nat.add_assoc]
      rwa [Nat.mul_succ (rowSize T i t) (k + 1)] at hSpace
    have hk' : k ≤ g := (Nat.le_succ k).trans hk
    exact max_le (hFit true ⟨a, g, s, hx, hNext.nodes,
        hStateWords a (k + 1) hx hk' ((Nat.le_add_right ..).trans hSpace),
        hStateWords u k hNext hk' ((Nat.le_add_right ..).trans hAfter), hNext.span⟩)
      (ih u hk' hAfter hTail)

/-- **The row writer's word bound is linear in the volume.** Take a family of first visits `s x`
of the row writer. Suppose that the base count after the last visit is polynomial in the scale
`S`, and that the iteration's `tableBound`, the first cursor's graph, width and guess words, the
shape table and the first row's address are linear in the volume `B`. Then the word bound
`writerCapacity` of the row writer is linear in `B`. -/
theorem writerCapacity_mem_linear (i t : Params) {α : Type*} {B S : α → ℕ}
    {s : α → Visit.State} (bases : PolyBounded S fun x => T.outputBases (s x).remaining (s x).n)
    (table : Word (linear B S) fun x =>
      tableBound T (s x).suffix (s x).shapes (s x).remaining (s x).n (s x).cursor (s x).raw)
    (graph : GraphData (A := linear B S) fun x => (s x).cursor.graph)
    (widths : Word (linear B S) fun x => (s x).cursor.widths)
    (guesses : Word (linear B S) fun x => (s x).cursor.guesses)
    (shapes : Word (linear B S) fun x => (s x).shapes)
    (address : Word (linear B S) fun x => (s x).address) :
    Word (linear B S) fun x => writerCapacity T i t (s x) := by
  let E := ((T.degrees.headD T.port :: T.degrees.tail).map (2 ^ ·)).sum
  have degree (j : ℕ) (hj : j ∈ T.degrees.headD T.port :: T.degrees.tail) : 2 ^ j ≤ E :=
    List.le_sum_of_mem (List.mem_map_of_mem hj)
  obtain ⟨Cf, ef, hf⟩ := exists_rowBound_le T i t false
  obtain ⟨Ct, et, ht⟩ := exists_rowBound_le T i t true
  let m (x : α) := T.outputBases (s x).remaining (s x).n
  let cap (x : α) := frameCap T E (s x)
  let g (x : α) := cap x + ((s x).address + rowSize T i t * (cap x + 1))
  have hm : PolyBounded S fun x => Cf * (m x + 1) ^ ef + Ct * (m x + 1) ^ et + 1 := by growth_poly
  have hcap : Word (linear B S) cap :=
    (((table.add (guesses.add (Word.mul_left (show PolyBounded S fun x => 8 * E * m x ^ 2 by
      growth_poly) table))).add shapes).add (linear.of_polynomial bases)).add
        ((((widths.add graph.colors).add graph.offsets).add graph.targets).add graph.shifts)
  have hg : Word (linear B S) fun x => g x + 1 := (hcap.add (address.add (Word.mul_left
    (PolyBounded.const (rowSize T i t)) (hcap.add (Word.literal 1))))).add (Word.literal 1)
  refine linear.of_le (Word.mul_right hg hm) fun x => ?_
  show writerCapacity T i t (s x) ≤ (g x + 1) * (Cf * (m x + 1) ^ ef + Ct * (m x + 1) ^ et + 1)
  cases h : (s x).remaining with
  | zero => simp [writerCapacity, h]
  | succ k =>
    have hk : k ≤ cap x := (T.depth_le_inputLanes _ k).trans (Nat.lt_two_pow_self.le.trans
      (frameWords_of_mem T degree (by rw [h]; exact List.mem_cons_self) le_rfl).span)
    have hSpace : (s x).address + rowSize T i t * (k + 1) ≤ g x :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)) _).trans
        (Nat.le_add_left ..)
    have peak := rowPeak_le_of_bound T (fun b m => Cf * (b + 1) * (m + 1) ^ ef +
        Ct * (b + 1) * (m + 1) ^ et)
      (fun link q => by
        cases link
        exacts [(hf q).trans (Nat.le_add_right ..), (ht q).trans (Nat.le_add_left ..)])
      (s x) k (hk.trans (Nat.le_add_right ..)) hSpace fun _ hy =>
        frameWords_of_mem T degree (h ▸ hy) (Nat.le_add_right ..)
    calc writerCapacity T i t (s x) = max k (rowPeak T i t k (s x)) := by
          simp only [writerCapacity, h]
      _ ≤ Cf * (g x + 1) * (m x + 1) ^ ef + Ct * (g x + 1) * (m x + 1) ^ et + (g x + 1) :=
          max_le ((hk.trans (Nat.le_add_right ..)).trans ((Nat.le_succ _).trans
            (Nat.le_add_left ..))) (peak.trans (Nat.le_add_right ..))
      _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

end
