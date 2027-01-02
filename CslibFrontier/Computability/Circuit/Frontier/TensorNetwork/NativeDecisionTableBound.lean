/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionTable
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedVisits

/-!
# The table bound of an iteration is affine in its input volume

`NativeDecidingGraph.Block.schedule_of_rows` asks the word size to fit
`NativeDecidingGraph.Block.tableBound`, the largest word that the frames of an iteration ask to
fit. For `n > 0` bases, this file bounds it by the first cursor's base, plus the first raw
refresh index, plus a constant times the input volume `n * 2 ^ T.inputLanes suffix depth` times
the square of `(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`, which bounds every width bound
along the iteration. The constant depends only on the block tables.

The room of a frame is affine in its volume by `NativeBlock.exists_roomBound_le`, its frontier and
the next cursor's base are at most its cursor's base plus a constant times its volume by
`NativeBlock.linkedBase_le`, and the other words of its refresh admission are at most its refresh
maxima, plus the end of its raw refresh indices, plus its volume times the square of its terminal
width times the same words for one base, no suffix lanes and the zero cursor. An induction on the
visits sums these bounds, since the volume never grows from one visit to the next by
`BlockTables.positions_eq`.

Separately, every frame of `NativeBlock.publicLayouts` has at most the input volume, and its two
private tapes end at or below the reservations `NativeBlock.guessSize` and
`NativeBlock.indexSize`.

## Main results

* `NativeBlock.ranges_of_mem_publicLayouts`: every frame of `publicLayouts` has at most the input
  volume, its guess words and raw refresh indices end at or below the reservations, and it reads
  the given shape table.
* `NativeDecidingGraph.Block.exists_tableBound_le`: for `n > 0` bases, `tableBound` is at most
  the first cursor's base, plus the first raw refresh index, plus a constant times the input volume
  times the square of the width bound.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

namespace NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- On tables with at least one shrinking degree, every frame `x` of `depth` successive visits
from `n` bases, the cursor `c` and the raw refresh index `raw` has at most
`n * 2 ^ T.inputLanes suffix depth` input positions, `x.n * 2 ^ laneBits T.port x.suffix T.degrees`,
its guess words end at or below `c.guesses + guessSize`, its raw refresh indices end at or below
`raw + indexSize`, and it reads the shape table `shapes`. -/
theorem ranges_of_mem_publicLayouts (ne : T.degrees ≠ []) {suffix shapes depth n raw : ℕ}
    {c : Cursor} {x : FrameLayout} (hx : x ∈ publicLayouts T suffix shapes depth n c raw) :
    x.n * 2 ^ laneBits T.port x.suffix T.degrees ≤ n * 2 ^ T.inputLanes suffix depth ∧
      x.cursor.guesses + x.guessWords T ≤ c.guesses + guessSize T suffix depth n ∧
      x.raw + x.indexWords T ≤ raw + indexSize T suffix depth n ∧ x.shapes = shapes := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts] at hx
  | succ k ih =>
    let y : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    obtain ⟨gw, iw⟩ := y.words_eq ne
    have gs :
        guessSize T suffix (k + 1) n = y.guessWords T + guessSize T suffix k (T.nextBases n) :=
      congrArg (· + guessSize T suffix k (T.nextBases n)) gw.symm
    have ix :
        indexSize T suffix (k + 1) n = y.indexWords T + indexSize T suffix k (T.nextBases n) :=
      congrArg (· + indexSize T suffix k (T.nextBases n)) iw.symm
    rw [gs, ix]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨le_rfl, Nat.add_le_add_left (Nat.le_add_right ..) _,
        Nat.add_le_add_left (Nat.le_add_right ..) _, rfl⟩
    obtain ⟨vol, guesses, indices, shaped⟩ := ih hx
    change _ ≤ c.guesses + y.guessWords T + _ at guesses
    exact ⟨vol.trans ((Nat.le_mul_of_pos_right _ (divisor_pos _)).trans_eq
        (T.positions_eq n _).symm), guesses.trans_eq (Nat.add_assoc ..),
      indices.trans_eq (Nat.add_assoc ..), shaped⟩

end NativeBlock

namespace NativeDecidingGraph.Block

open NativeBlock ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The frame with one base, no suffix lanes, the zero cursor and no raw refresh indices: every
frame's refresh admission scales from it. -/
private def unitFrame : FrameLayout := ⟨1, 0, ⟨⟨0, 0, 0, 0⟩, 0, 0, 0, 0⟩, 0, 0⟩

/-- For every frame `f` with `0 < f.n`, `scanBound` is at most the start of the refresh maxima,
plus the end `f.raw + f.indexWords T` of the raw refresh indices, plus the volume
`f.n * 2 ^ f.suffix` times `(f.cursor.widthBound + 1) ^ 2` times the `scanBound` of
`unitFrame`. -/
private theorem scanBound_le_unit (f : FrameLayout) (pos : 0 < f.n) :
    scanBound T f ≤ (f.arena T).refreshArrays.maxima + (f.raw + f.indexWords T) +
      f.n * 2 ^ f.suffix * (f.cursor.widthBound + 1) ^ 2 * scanBound T unitFrame := by
  have mid : middleBound T f = middleBound T unitFrame * (f.cursor.widthBound + 1) := by
    simp [middleBound, unitFrame]
  have hr : f.nodes T * 2 ^ f.suffix =
      f.n * 2 ^ f.suffix * (unitFrame.nodes T * 2 ^ unitFrame.suffix) := by
    simp [FrameLayout.nodes, unitFrame, beforeRefresh_scale]
    ring
  have v1 : 1 ≤ f.n * 2 ^ f.suffix := Nat.mul_pos pos (Nat.two_pow_pos _)
  have W1 : 1 ≤ f.cursor.widthBound + 1 := Nat.succ_pos _
  simp only [scanBound, FrameLayout.indexWords, mid, hr, ← Nat.mul_max_mul_left, ← max_add_add_left]
  generalize f.n * 2 ^ f.suffix = v at *
  generalize f.cursor.widthBound + 1 = W at *
  generalize middleBound T unitFrame = m
  generalize unitFrame.nodes T * 2 ^ unitFrame.suffix = r
  generalize 2 * (2 ^ T.port * 2 ^ T.port) = o
  have up {a b c : ℕ} (h : a ≤ W ^ 2 * b) : a ≤ c + v * W ^ 2 * b :=
    le_add_left (h.trans (Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ v1)))
  have b4 : (m * W + 1) * T.power + (m * W + 1) * Finset.univ.sup (fun z => (T.table z).bound) ≤
      W * ((m + 1) * T.power + (m + 1) * Finset.univ.sup fun z => (T.table z).bound) := by
    nlinarith
  refine max_le_max (max_le_max ?_ ?_)
    (max_le_max (max_le_max ?_ ?_) (max_le_max ?_ (max_le_max ?_ ?_)))
  · nlinarith [Nat.mul_le_mul_right (r + r + r * o + o) (Nat.le_mul_of_pos_right v (pow_pos W1 2)),
      Nat.le_mul_of_pos_left o v1, Nat.zero_le (v * r * (2 ^ T.port * Fintype.card D)),
      Nat.zero_le (v * W ^ 2 * (unitFrame.arena T).refreshArrays.maxima)]
  · exact Nat.add_le_add (Nat.le_add_left _ _)
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos v1 (pow_pos W1 2))))
  all_goals refine up ?_
  all_goals linarith [Nat.le_mul_of_pos_left T.resolution (pow_pos W1 2),
    b4.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero W)),
    Nat.mul_le_mul_left (2 ^ T.degrees.headD T.port * T.portRate.den *
      (2 ^ T.port * Fintype.card D)) (Nat.pow_le_pow_left b4 2),
    Nat.le_mul_of_pos_left (2 ^ T.port * T.portRate.den * T.portCharge) (pow_pos W1 2)]

/-- For fixed block tables there is a constant `K` such that every frame `y` with `0 < y.n` asks
to fit at most `y.cursor.base + y.raw` plus `K` times its volume `y.n * 2 ^ y.suffix` times
`(y.cursor.widthBound + 1) ^ 2`, and the next cursor's base plus the raw refresh indices of `y`
are at most `y.cursor.base` plus `K` times its volume. -/
private theorem exists_frame_le :
    ∃ K, ∀ y : FrameLayout, 0 < y.n →
      frameBound T y ≤ y.cursor.base + y.raw +
          y.n * 2 ^ y.suffix * (y.cursor.widthBound + 1) ^ 2 * K ∧
        (y.nextCursor T).base + y.indexWords T ≤ y.cursor.base + y.n * 2 ^ y.suffix * K := by
  obtain ⟨R, hR⟩ := exists_roomBound_le T.grid T.port T.degrees.tail (T.degrees.headD T.port)
  refine ⟨linkedAdvance T 1 0 0 + unitFrame.indexWords T + R + scanBound T unitFrame +
    T.fieldGrowth, fun y pos => ?_⟩
  have nb : (y.nextCursor T).base ≤ y.cursor.base + y.n * 2 ^ y.suffix * linkedAdvance T 1 0 0 := by
    refine le_trans ?_ (linkedBase_le _ _ _ _ _ _ _ _ pos)
    have bases : T.nextBases y.n ≤ y.nodes T * 2 ^ T.port := by
      cases h : T.degrees <;> simp [BlockTables.nextBases, FrameLayout.nodes, h, beforeRefresh,
        Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)]
    have := Nat.mul_le_mul_right (2 ^ T.degrees.headD T.port) bases
    simp only [FrameLayout.nextCursor, FrameLayout.frontier, FrameLayout.work, FrameLayout.arena,
      linkedBase, entryCursor, workspace, NativeNextLabels.frontier,
      NativeNextLabels.scratchBase, NativeNextLabels.labelBase, NativeChildGraph.rawGraph,
      show beforeRefresh (T.degrees.headD T.port :: T.degrees.tail) y.n = y.nodes T from rfl]
    omega
  have words : y.indexWords T = y.n * 2 ^ y.suffix * unitFrame.indexWords T := by
    simp [FrameLayout.indexWords, FrameLayout.nodes, unitFrame, beforeRefresh_scale]
    ring
  have front := (y.frontier_le_nextCursor T).trans nb
  have maxima : (y.arena T).refreshArrays.maxima ≤ y.frontier T := y.arenaEnd_le_frontier T
  have room := hR y.suffix y.n y.cursor pos
  have scan := scanBound_le_unit T y pos
  have v1 : 1 ≤ y.n * 2 ^ y.suffix := Nat.mul_pos pos (Nat.two_pow_pos _)
  have W2 : 1 ≤ (y.cursor.widthBound + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  simp only [frameBound, max_le_iff]
  rw [words] at scan ⊢
  generalize y.n * 2 ^ y.suffix = v at *
  generalize y.cursor.widthBound + 1 = W at *
  have hv (e : ℕ) : v * e ≤ v * W ^ 2 * e := Nat.mul_le_mul_right e (Nat.le_mul_of_pos_right v W2)
  have hg := Nat.mul_le_mul_right T.fieldGrowth
    ((Nat.le_self_pow two_ne_zero W).trans (Nat.le_mul_of_pos_left _ v1))
  have := hv (linkedAdvance T 1 0 0)
  have := hv (unitFrame.indexWords T)
  simp only [Nat.mul_add, Nat.mul_comm T.fieldGrowth W]
  omega

/-- **The table bound is affine in the input volume.** For fixed block tables there is a constant
`C` such that for an iteration of `depth` visits from `n > 0` bases, the cursor `c` and the raw
refresh index `raw`, `tableBound` is at most `c.base + raw` plus `C` times the input volume
`n * 2 ^ T.inputLanes suffix depth` times the square of
`(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`. -/
theorem exists_tableBound_le :
    ∃ C, ∀ suffix shapes depth n c raw, 0 < n →
      tableBound T suffix shapes depth n c raw ≤
        c.base + raw + n * 2 ^ T.inputLanes suffix depth *
          ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2 * C := by
  obtain ⟨K, hK⟩ := exists_frame_le T
  have step (suffix shapes depth : ℕ) : ∀ n c raw, 0 < n →
      tableBound T suffix shapes depth n c raw ≤ c.base + raw + n * 2 ^ T.inputLanes suffix depth *
        (depth + ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2) * K := by
    induction depth with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ k ih =>
      intro n c raw pos
      let y : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
      obtain ⟨head, next⟩ := hK y pos
      have tail := ih _ (y.nextCursor T) (raw + y.indexWords T) (pos.trans_le (T.le_nextBases n))
      have vol : T.nextBases n * 2 ^ T.inputLanes suffix k ≤ n * 2 ^ T.inputLanes suffix (k + 1) :=
        (Nat.le_mul_of_pos_right _ (divisor_pos _)).trans_eq (T.positions_eq n _).symm
      have vol' := (Nat.mul_le_mul_right (2 ^ T.inputLanes suffix k) (T.le_nextBases n)).trans vol
      have wide := (width_step_le (n := k) (w' := (y.nextCursor T).widthBound) le_rfl).2
      have h₁ := Nat.mul_le_mul_right K (Nat.mul_le_mul vol' ((Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left (c.widthBound + 1) (pow_pos T.fieldGrowth.add_one_pos (k + 1)))
          2).trans (Nat.le_add_left _ (k + 1))))
      generalize n * 2 ^ T.inputLanes suffix (k + 1) = V at vol vol' h₁ ⊢
      generalize (T.fieldGrowth + 1) ^ (k + 1) * (c.widthBound + 1) = M at wide h₁ ⊢
      have h₂ : T.nextBases n * 2 ^ T.inputLanes suffix k *
          (k + ((T.fieldGrowth + 1) ^ k * ((y.nextCursor T).widthBound + 1)) ^ 2) * K ≤
          V * (k + M ^ 2) * K := by gcongr
      have h₃ := Nat.mul_le_mul_right K vol'
      have e : V * (k + 1 + M ^ 2) * K = V * (k + M ^ 2) * K + V * K := by ring
      simp only [tableBound, y] at head next tail h₂ ⊢
      exact max_le (head.trans (by omega)) (tail.trans (by omega))
  refine ⟨2 * K, fun suffix shapes depth n c raw pos => (step suffix shapes depth n c raw pos).trans
    (Nat.add_le_add_left ((Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show depth ≤ ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) ^ 2 from (Nat.lt_pow_self
        (Nat.succ_lt_succ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))))).le.trans
          ((Nat.le_mul_of_pos_right _ c.widthBound.succ_pos).trans (Nat.le_self_pow two_ne_zero _)))
      _))).trans_eq (by ring)) _)⟩

end NativeDecidingGraph.Block

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
