/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLinkedVisits

/-!
# Layout stages of a decided iteration

When the table driver of `NativeDecisionIteration` accepts an iteration, every shrinking level
of every block leaves its selected supply widths in the motif rows of that level's arena
(`NativeDecidingGraph.Block.IterationRetained`). The addresses of these rows depend only on the
public numbers of the iteration. This file lists them, one `(first row, motif count)` pair per
shrinking stage, and shows that the retained memory holds, at these addresses, bounded widths
whose cheaper layouts are the layout bits of the iteration. These are the row and width premises
of `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.LayoutScan.exec`, and the layouts it
returns.

The widths are at most `(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)`: one factor
`T.fieldGrowth + 1` per block over the incoming width bound. The file also bounds the stage
table: the motif counts sum to at most the number of input positions times
`Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.guessRows T.port 0 T.degrees 1`, and each
stage's rows end before the routes of its block's terminal arena, and so, for `n > 0` bases, at
most `NativeBlock.linkedAdvance T 1 0 0` words per input position past the first cursor's base.

## Main definitions

* `NativeDecidingGraph.Block.blockLayoutStages`, `NativeDecidingGraph.Block.iterationLayoutStages`:
  the stage tables of one block and of a whole iteration.
* `NativeDecidingGraph.Block.StageRows`: memory holds, at the stages of a table, widths at most
  `W` whose cheaper layouts are the expected bits.

## Main results

* `NativeDecidingGraph.Block.iteration_stageRows`: retained iteration memory satisfies
  `StageRows` for the iteration's stage table, with width bound
  `(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)` and the iteration's layout bits.
* `NativeDecidingGraph.Block.iterationLayoutStages_motifs_sum_le`: the motif counts of an
  iteration sum to at most the number of input positions times `guessRows T.port 0 T.degrees 1`.
* `NativeDecidingGraph.Block.blockLayoutStages_end_le`: every stage row of a block ends before
  the routes of the block's terminal arena.
* `NativeDecidingGraph.Block.iterationLayoutStages_end_le`: for `n > 0` bases, every stage row of
  an iteration ends at most `NativeBlock.linkedAdvance T 1 0 0` words per input position past
  the first cursor's base.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-! ### Stage tables -/

/-- The stage table of one block entered by `n` bases whose first arena starts at `base`, for
the shrinking degrees `js`: for each shrinking level, the first word of the supply rows of its
arena and the number of motifs. Each later level starts at `TerminalArena.advanceBase` of the
previous one. -/
def blockLayoutStages (port suffix : ℕ) : List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | j :: js, n, base =>
    let a := arena n j (laneBits port suffix js) (2 ^ js.headD port) base
    (a.desc + a.motifs * 4, a.motifs) ::
      blockLayoutStages port suffix js (n * 2 ^ tagBits (2 ^ j))
        (TerminalArena.advanceBase n j (js.headD port) (laneBits port suffix js.tail) base)

private theorem length_blockLayoutStages (port suffix : ℕ) :
    ∀ (js : List ℕ) (n base : ℕ), (blockLayoutStages port suffix js n base).length = js.length
  | [], _, _ => rfl
  | j :: js, n, base => by
    simp [blockLayoutStages, length_blockLayoutStages port suffix js]

variable {K D : Type} [Fintype D]

/-- The stage table of an iteration of `depth` blocks with `r` final lanes whose first block
is entered by `n` bases at cursor `c`: the stage tables of its blocks in order, each block at the
next cursor of the previous block's frame. The next cursor does not depend on the frame's refresh
index or shape table, so the frame takes zero for both. -/
@[expose] def iterationLayoutStages (T : BlockTables K D) (r : ℕ) :
    (depth n : ℕ) → Cursor → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, n, c =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    blockLayoutStages T.port f.suffix T.degrees n c.base ++
      iterationLayoutStages T r k (T.nextBases n) (f.nextCursor T)

/-- An iteration of `depth` blocks has one stage per shrinking degree of each block. -/
theorem length_iterationLayoutStages (T : BlockTables K D) (r : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor),
      (iterationLayoutStages T r depth n c).length = depth * T.degrees.length
  | 0, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c => by
    simp only [iterationLayoutStages, List.length_append, length_blockLayoutStages,
      length_iterationLayoutStages T r k]
    ring

/-! ### Retained rows at the stages -/

/-- Memory `mem` holds, at every stage `(first row, motif count)` of `stages`, one eight-word
row of supply widths per motif, in `supplyOrder`. The widths are at most `W`, and the cheaper
layouts of the stages, in order, are `expected`. -/
@[expose] def StageRows (stages : List (ℕ × ℕ)) (W : ℕ) (expected : List Bool) (mem : ℕ → ℕ) :
    Prop :=
  ∃ widths : (m : Fin stages.length) → Fin stages[m.val].2 → Supply → ℕ,
    (∀ (m : Fin stages.length) (i : Fin stages[m.val].2) (j : Fin 8),
      mem (stages[m.val].1 + 8 * i.val + j.val) = widths m i (supplyOrder j)) ∧
    (∀ m i e, widths m i e ≤ W) ∧
    List.ofFn (fun m : Fin stages.length => cheaperLayout (widths m)) = expected

private theorem stageRows_mono_W {stages : List (ℕ × ℕ)} {W₁ W₂ : ℕ} {expected : List Bool}
    {mem : ℕ → ℕ} (h : StageRows stages W₁ expected mem) (hle : W₁ ≤ W₂) :
    StageRows stages W₂ expected mem :=
  h.imp fun _ ⟨hMem, hBnd, hLay⟩ => ⟨hMem, fun m i e => (hBnd m i e).trans hle, hLay⟩

private theorem stageRows_nil (W : ℕ) (mem : ℕ → ℕ) : StageRows [] W [] mem :=
  ⟨fun m => (Nat.not_lt_zero _ m.isLt).elim, fun m => (Nat.not_lt_zero _ m.isLt).elim,
    fun m => (Nat.not_lt_zero _ m.isLt).elim, rfl⟩

private theorem stageRows_cons {wb motifs W : ℕ} {rest : List (ℕ × ℕ)} {b : Bool} {bs : List Bool}
    {mem : ℕ → ℕ} (w0 : Fin motifs → Supply → ℕ)
    (hMem0 : ∀ (i : Fin motifs) (j : Fin 8),
      mem (wb + 8 * i.val + j.val) = w0 i (supplyOrder j))
    (hBnd0 : ∀ i e, w0 i e ≤ W) (hLay0 : cheaperLayout w0 = b)
    (hRest : StageRows rest W bs mem) :
    StageRows ((wb, motifs) :: rest) W (b :: bs) mem := by
  obtain ⟨wR, hMemR, hBndR, hLayR⟩ := hRest
  refine ⟨fun | ⟨0, _⟩ => w0 | ⟨k + 1, hk⟩ => wR ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
    fun | ⟨0, _⟩ => hMem0 | ⟨k + 1, hk⟩ => hMemR ⟨k, Nat.lt_of_succ_lt_succ hk⟩,
    fun | ⟨0, _⟩ => hBnd0 | ⟨k + 1, hk⟩ => hBndR ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
  rw [List.ofFn_succ]
  exact congrArg₂ List.cons hLay0 hLayR

private theorem stageRows_append {s₁ s₂ : List (ℕ × ℕ)} {W : ℕ} {e₁ e₂ : List Bool}
    {mem : ℕ → ℕ} (h₁ : StageRows s₁ W e₁ mem) (h₂ : StageRows s₂ W e₂ mem) :
    StageRows (s₁ ++ s₂) W (e₁ ++ e₂) mem := by
  induction s₁ generalizing e₁ with
  | nil =>
    obtain ⟨_, _, _, rfl⟩ := h₁
    simpa using h₂
  | cons p s₁ ih =>
    obtain ⟨w, hMem, hBnd, rfl⟩ := h₁
    simp only [List.ofFn_succ, List.cons_append]
    exact stageRows_cons (w ⟨0, Nat.zero_lt_succ _⟩) (hMem ⟨0, Nat.zero_lt_succ _⟩)
      (hBnd ⟨0, Nat.zero_lt_succ _⟩) rfl
      (ih ⟨fun m => w m.succ, fun m => hMem m.succ, fun m => hBnd m.succ, rfl⟩)

private theorem retained_stageRows [CommSemiring K] (S : ShrinkGrid K)
    (port suffix : ℕ) :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (h : ShrinkVertexHistory port suffix js A Z) (N : A.Network K) (M : Z.Network K)
      (c : Cursor) (mem : ℕ → ℕ),
      Retained S h N M c mem →
      StageRows (blockLayoutStages port suffix js n c.base)
        ((S.fieldFactor + 1) ^ js.length * (c.widthBound + 1)) h.layouts mem
  | [], _, _, _, .nil _, _, _, _, _, _ => stageRows_nil _ _
  | j :: js, n, _, _, .cons step after, N, M, c, mem, hRet => by
    obtain ⟨term, hLay, hBnd, hRows, hAfter⟩ := hRet
    let a := arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base
    have step_le :=
      width_step_le (n := js.length) (Nat.mul_comm (c.widthBound + 1) S.fieldFactor).le
    exact stageRows_cons (fun i : Fin a.motifs => term.width (step.motifAt i))
      (fun i col => by simpa only [Nat.mul_comm 8 i.val] using hRows.supply i col)
      (fun _ e => (hBnd _ e).trans ((Nat.mul_comm ..).le.trans step_le.1))
      ((cheaperLayout_comp_equiv step.motifAt term.width).trans hLay.symm)
      (stageRows_mono_W (retained_stageRows S port suffix after
        (step.outputNumbering.network term.network) M
        (advance S.fieldFactor c n j (js.headD port) (laneBits port suffix js.tail)) mem hAfter)
        step_le.2)

/-- Memory that retains the shrinking rows of an iteration history (`IterationRetained`)
satisfies `StageRows` for the iteration's stage table, with width bound
`(T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)` and the flattened layout bits of the
history. -/
theorem iteration_stageRows [CommSemiring K] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (r : ℕ) (mem : ℕ → ℕ) :
    ∀ {depth n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r depth)}
      {F : Level (T.outputBases depth n) (2 ^ T.degrees.headD T.port) r}
      (path : BlockTables.VertexIteration T r depth L F) (N : L.Network K) (M : F.Network K)
      (c : Cursor), IterationRetained T v r mem path N M c →
      StageRows (iterationLayoutStages T r depth n c)
        ((T.fieldGrowth + 1) ^ depth * (c.widthBound + 1)) path.layouts.flatten mem
  | 0, _, _, _, .nil _, _, _, _, _ => stageRows_nil _ _
  | k + 1, n, _, _, .cons block rest, N, M, c, retained => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    obtain ⟨H, chosen, head, tail⟩ := retained
    have first :=
      retained_stageRows T.grid T.port f.suffix block.shrinking N chosen.middle c mem head
    have later := iteration_stageRows T v r mem rest H M (f.nextCursor T) tail
    have step_le := width_step_le (F := T.fieldGrowth) (n := k) (w := c.widthBound)
      (w' := (f.nextCursor T).widthBound) le_rfl
    exact stageRows_append (stageRows_mono_W first
        ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans step_le.1))
      (stageRows_mono_W later step_le.2)

/-! ### Motif counts and row ends -/

/-- The motif counts of one block's stages add up to `guessRows`. -/
private theorem blockLayoutStages_motifs_sum (port suffix : ℕ) :
    ∀ (js : List ℕ) (n base : ℕ),
      ((blockLayoutStages port suffix js n base).map Prod.snd).sum = guessRows port suffix js n
  | [], _, _ => rfl
  | j :: js, n, base => by
    simp only [blockLayoutStages, List.map_cons, List.sum_cons, guessRows,
      blockLayoutStages_motifs_sum port suffix js]
    rfl

private theorem two_le_divisor_cons (j : ℕ) (js : List ℕ) : 2 ≤ divisor (j :: js) := by
  rw [divisor]
  exact le_mul_of_le_of_one_le (le_mul_of_le_of_one_le (Nat.le_self_pow (by omega) 2)
    Nat.one_le_two_pow) (divisor_pos js)

private theorem motifs_sum_le_of_two_le (T : BlockTables K D) (r : ℕ)
    (divide : 2 ≤ divisor T.degrees) : ∀ (depth n : ℕ) (c : Cursor),
      ((iterationLayoutStages T r depth n c).map Prod.snd).sum ≤
        n * 2 ^ T.inputLanes r depth * guessRows T.port 0 T.degrees 1
  | 0, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, 0, 0⟩
    let G := guessRows T.port 0 T.degrees 1
    have head : guessRows T.port (T.inputLanes r k) T.degrees n = n * 2 ^ T.inputLanes r k * G :=
      by simpa using guessRows_scale T.port (T.inputLanes r k) n T.degrees 1
    have tail := motifs_sum_le_of_two_le T r divide k (T.nextBases n) (f.nextCursor T)
    have more : n * 2 ^ T.inputLanes r k * G ≤ T.nextBases n * 2 ^ T.inputLanes r k * G :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (T.le_nextBases n))
    have twice : T.nextBases n * 2 ^ T.inputLanes r k * 2 * G ≤
        n * 2 ^ T.inputLanes r (k + 1) * G :=
      Nat.mul_le_mul_right _ (T.twice_output_le divide n (T.inputLanes r k))
    simp only [iterationLayoutStages, List.map_append, List.sum_append,
      blockLayoutStages_motifs_sum, head]
    nlinarith only [tail, more, twice]

/-- The motif counts of the stages of an iteration of `depth` blocks sum to at most the number
of input positions, `n * 2 ^ T.inputLanes r depth`, times `guessRows T.port 0 T.degrees 1`. -/
theorem iterationLayoutStages_motifs_sum_le (T : BlockTables K D) (r depth n : ℕ) (c : Cursor) :
    ((iterationLayoutStages T r depth n c).map Prod.snd).sum ≤
      n * 2 ^ T.inputLanes r depth * guessRows T.port 0 T.degrees 1 := by
  cases degrees : T.degrees with
  | nil =>
    have empty := length_iterationLayoutStages T r depth n c
    rw [degrees, List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at empty
    simp [empty]
  | cons j js =>
    rw [← degrees]
    exact motifs_sum_le_of_two_le T r (degrees ▸ two_le_divisor_cons j js) depth n c

private theorem arena_supply_end_le_routes (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 + 8 * a.motifs ≤ a.routes := by
  have rank := rankBase_before_widths n j r out base
  dsimp only [arena] at rank ⊢
  omega

/-- Every stage row of a block with first degree `j` whose first arena starts at `base` ends at
or before the routes of the block's terminal arena. -/
theorem blockLayoutStages_end_le (port suffix : ℕ) :
    ∀ (js : List ℕ) (j n base : ℕ) (p : ℕ × ℕ),
      p ∈ blockLayoutStages port suffix (j :: js) n base →
      p.1 + 8 * p.2 ≤ (TerminalArena.finalArena port suffix js n j base).routes
  | [], j, n, base, p, hp => by
    simp only [blockLayoutStages, List.mem_singleton] at hp
    rcases hp with rfl
    exact arena_supply_end_le_routes n j (laneBits port suffix []) (2 ^ port) base
  | next :: js, j, n, base, p, hp => by
    rw [blockLayoutStages, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact (arena_supply_end_le_routes n j (laneBits port suffix (next :: js)) (2 ^ next) base)
        |>.trans ((Nat.le_add_right ..).trans
          ((TerminalArena.tapes_before_advance n j next (laneBits port suffix js) base).trans
            (by
              obtain ⟨-, sep, low⟩ := TerminalArena.final_layout port suffix js
                (n * 2 ^ tagBits (2 ^ j)) next
                (TerminalArena.advanceBase n j next (laneBits port suffix js) base)
              exact low.trans ((Nat.le_add_right _ _).trans sep.le))))
    · exact blockLayoutStages_end_le port suffix js next _ _ p hp

/-- Every stage of an iteration lies in the block of one of its frames, for any first refresh
index and shape table zero. -/
private theorem exists_frame_of_mem_iterationLayoutStages (T : BlockTables K D) (r : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ) (p : ℕ × ℕ), p ∈ iterationLayoutStages T r depth n c →
      ∃ x ∈ publicLayouts T r 0 depth n c raw,
        p ∈ blockLayoutStages T.port x.suffix T.degrees x.n x.cursor.base
  | 0, _, _, _, _, hp => by simp [iterationLayoutStages] at hp
  | k + 1, n, c, raw, p, hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact ⟨_, List.mem_cons_self, hp⟩
    obtain ⟨x, hx, hpx⟩ := exists_frame_of_mem_iterationLayoutStages T r k _ _ _ p hp
    exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- For `n > 0` bases, every stage row of an iteration of `depth` blocks from the cursor `c` ends
at most `NativeBlock.linkedAdvance T 1 0 0` words per input position, of which there are
`n * 2 ^ T.inputLanes r depth`, past `c.base`. -/
theorem iterationLayoutStages_end_le (T : BlockTables K D) {r depth n : ℕ} (c : Cursor)
    (hn : 0 < n) {p : ℕ × ℕ} (hp : p ∈ iterationLayoutStages T r depth n c) :
    p.1 + 8 * p.2 ≤ c.base + n * 2 ^ T.inputLanes r depth * linkedAdvance T 1 0 0 := by
  obtain ⟨x, hx, hpx⟩ := exists_frame_of_mem_iterationLayoutStages T r depth n c 0 p hp
  cases degrees : T.degrees with
  | nil => simp [degrees, blockLayoutStages] at hpx
  | cons j js =>
    rw [degrees] at hpx
    have arena := x.arenaEnd_le_frontier T
    simp only [FrameLayout.arena, degrees, List.headD_cons, List.tail_cons] at arena
    exact (blockLayoutStages_end_le T.port x.suffix js j x.n x.cursor.base p hpx).trans <|
      (Nat.le_add_right ..).trans <| arena.trans <| (x.frontier_le_nextCursor T).trans <|
      (Nat.le_add_right ..).trans <|
      nextCursor_base_le_of_mem_publicLayouts T (degrees ▸ two_le_divisor_cons j js) hn hx

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
