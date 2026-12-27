/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockBundles
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedBlocksPrepared
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRefreshWidths
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRefreshBank
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# Scalar coverage of selected shrinking histories and iterations

The prepared contraction of a selected shrinking history or iteration reads its scalars from
local maps. A shrinking map reads entries of the shrinking grid at its selected direction. A
refresh map reads entries of the table of its selected template, which is a port table of the
block when the selection follows the fixed port grid. So a list of scalars containing every
entry of the shrinking grid covers every map of a selected shrinking history, and a list that
also contains every entry of the port tables covers every map of a selected iteration whose
refreshes all follow the fixed port grid, at every terminal position and for every old record
family. With `PreparedContraction.ScalarBank.ofCovers`, such a list gives a scalar bank of the
contraction at every terminal position.

Coverage also moves along lane translation. Two selections of one iteration that agree under
translation by `s` (`NativeOwnerSchedule.SelectedBlocks.ShiftAgree`) read the same grid
direction at corresponding shrinking maps, and refresh templates with the same table at
corresponding refresh positions. So a list covering every map of the second selection at the
translate of a terminal position covers every map of the first selection at that position.

## Main results

* `NativeOwnerSchedule.SelectedShrinks.scalar_mem_range`: a list covering the shrinking grid
  covers every map of a selected shrinking history.
* `NativeOwnerSchedule.SelectedBlocks.scalar_mem_range`: a list covering the shrinking grid and
  the port tables covers every map of a selected iteration whose refreshes all follow the fixed
  port grid.
* `NativeOwnerSchedule.SelectedBlocks.scalar_mem_range_of_shiftAgree`: a list covering every map
  of a selection at the translate of a position covers every map there of a selection that agrees
  with it under translation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PreparedContraction NativeOwnerSchedule RefreshNumbering BlockTables

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ} {js : List ℕ} {n : ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A F} {N : A.Network K}
  {M : F.Network K} {words : PayloadTape (guessRows port suffix js n)} {k : ℕ}
  {scalar : Fin k → K}

/-- If every entry of the shrinking grid occurs in `scalar`, then so does the scalar of each
parameter of each local map of the prepared contraction of a selected shrinking history, for
every old record family. -/
theorem scalar_mem_range (sel : SelectedShrinks S port suffix hist N M words)
    (hS : ∀ z i, S.scalar z i ∈ Set.range scalar)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) :
    ∀ v m a, ((sel.prepared old).mapParameters v m).scalar a ∈ Set.range scalar := by
  induction sel with
  | nil => intro v m; exact Empty.elim m
  | cons _ _ _ _ _ _ ih =>
    rintro v (m | ⟨u, m⟩) a
    · exact ih _ v m a
    · exact hS _ a

end NativeOwnerSchedule.SelectedShrinks

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {k : ℕ} {scalar : Fin k → K}

/-- Coverage at a position passes along a heterogeneous equality of contractions with equal
output networks: `BlockSelection.prepared` is such a cast of the selection's contraction
(`prepared_heq`). -/
private theorem covers_cast {V E W F : Type} [Finite V] {src dst : E → V}
    {src' dst' : F → W} {N : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    {e : PreparedContraction N M place Address} {e' : PreparedContraction N M' place Address}
    (ho : M = M') (he : HEq e e') (v : W)
    (hc : ∀ m a, (e.mapParameters v m).scalar a ∈ Set.range scalar) :
    ∀ m a, (e'.mapParameters v m).scalar a ∈ Set.range scalar := by
  subst M'
  exact eq_of_heq he ▸ hc

private theorem block_covers {n suffix : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (hS : ∀ z i, B.grid.scalar z i ∈ Set.range scalar)
    (hR : ∀ z i u x y, (B.table z).entry i u x y ∈ Set.range scalar)
    (hg : choice.FollowsFixedGrid B) :
    ∀ v m a, ((choice.prepared shrinking old).mapParameters v m).scalar a ∈
      Set.range scalar := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    intro v
    refine covers_cast (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) v ?_
    rintro (m | ⟨u, m⟩) a
    · obtain ⟨dir, _, hg⟩ := hg
      exact ScalarBank.nonempty_iff.mp ((scalarBank_iff_of_table choice.term v _
        (hg.base _) (hg.table_eq _) scalar).mpr (hR _)) m a
    · exact shrinking.scalar_mem_range hS old u.val m a

namespace NativeOwnerSchedule.SelectedBlocks

variable {r t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n}

/-- If every entry of the shrinking grid and of the port tables occurs in `scalar`, then so
does the scalar of each parameter of each local map of the prepared contraction of a selected
iteration whose refreshes all follow the fixed port grid, for every old record family. -/
theorem scalar_mem_range (sel : SelectedBlocks valid r history input output tape)
    (hS : ∀ z i, B.grid.scalar z i ∈ Set.range scalar)
    (hR : ∀ z i u x y, (B.table z).entry i u x y ∈ Set.range scalar)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (hg : sel.AllFollowGrid) :
    ∀ v m a, ((sel.prepared old).mapParameters v m).scalar a ∈ Set.range scalar := by
  induction sel with
  | nil => intro v m; exact Empty.elim m
  | cons choice _ shrinking _ ih =>
    rintro v (m | ⟨u, m⟩) a
    · exact ih _ hg.2 v m a
    · exact block_covers choice shrinking old hS hR hg.1 u.val m a

end NativeOwnerSchedule.SelectedBlocks

/-! ### Coverage at a translate -/

omit [CommSemiring K] in
/-- A list covering the scalars of one grid direction covers those of an equal direction. -/
private theorem scalar_mem_range_congr {S : ShrinkGrid K} {z z' : _} (hz : z' = z)
    (h : ∀ a, S.scalar z' a ∈ Set.range scalar) : ∀ a, S.scalar z a ∈ Set.range scalar := by
  subst hz
  exact h

omit [CommSemiring K] [Fintype D] [DecidableEq D] in
/-- A list covering the table of a refresh template covers the table of a heterogeneously equal
template with equal widths. -/
private theorem entry_mem_range_of_heq {p : ℕ}
    {G : RotationMap (Fin p) D} {w w' : RotationMap.RefreshTie (Fin p) → ℕ} {u u' : Fin p × D → ℕ}
    {T : G.PortTemplate w u K} {T' : G.PortTemplate w' u' K} (hw : w' = w) (hu : u' = u)
    (ht : HEq T' T) (h : ∀ i x y z, T'.table.entry i x y z ∈ Set.range scalar) :
    ∀ i x y z, T.table.entry i x y z ∈ Set.range scalar := by
  subst hw hu
  exact eq_of_heq ht ▸ h

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexStep

variable {S : ShrinkGrid K} {port suffix : ℕ} (s : BitString (port + suffix))

/-- Two selections of one shrinking history agreeing under translation by `s`: a list covering
every map of the second at the translate of `v` covers every map of the first at `v`. -/
private theorem scalar_mem_range_of_shiftAgree : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (sel' : SelectedShrinks S port suffix hist N' M' words') →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    sel.ShiftAgree s sel' → (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    (∀ m a, ((sel'.prepared old).mapParameters (shiftNum s v) m).scalar a ∈ Set.range scalar) →
    ∀ m a, ((sel.prepared old).mapParameters v m).scalar a ∈ Set.range scalar
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, _ => fun m => Empty.elim m
  | _ :: _, _, _, _, _, _, _, _, _, _, _,
      .cons (step := step) (rest := rest) _ horder _ grid _ later,
      .cons _ horder' _ grid' _ later', old, hagree, v, hc => by
    rintro (m | ⟨mid, m⟩)
    · exact scalar_mem_range_of_shiftAgree later later' _ hagree.1 v (fun m => hc (.inl m)) m
    · refine scalar_mem_range_congr (grid.direction_eq_of_demand S grid' ?_)
        (hc (.inr ⟨rest.fiberShift s v mid, step.localMapShift _ mid.val m⟩))
      rw [horder', horder]
      exact demandAt_laneShift _ step.commute _ m.motif fun e _ => hagree.2.1 e

end NativeOwnerSchedule.SelectedShrinks

namespace BlockTables.BlockSelection

variable {n suffix : ℕ}
  {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
  {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
  {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
  {input input' : A.Network K} {output output' : F.Network K}

/-- Two selections of one block whose shrinking selections agree under translation by the
refresh lane of `t`, translation preserving the widths before the refresh, the expander widths
and the templates: a list covering every map of the second at the translate of `v` covers every
map of the first at `v`. -/
private theorem scalar_mem_range_of_shiftAgree
    (choice : B.BlockSelection valid history input output)
    (choice' : B.BlockSelection valid history input' output')
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking input choice.middle
      choice.tape)
    (shrinking' : SelectedShrinks B.grid B.port suffix history.shrinking input' choice'.middle
      choice'.tape) (t : BitString suffix)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (hshrink : shrinking.ShiftAgree (refreshLaneEmbed B.port suffix t) shrinking')
    (hmid : ∀ a, choice'.middle.width (shiftNum (refreshLaneEmbed B.port suffix t) a) =
      choice.middle.width a)
    (hterm : ∀ y, choice'.term.width (shiftNum t y) = choice.term.width y ∧
      HEq (choice'.term.template (shiftNum t y)) (choice.term.template y))
    (v : NumberedPosition (B.nextBases n) suffix)
    (hc : ∀ m a, ((choice'.prepared shrinking' old).mapParameters (shiftNum t v) m).scalar a ∈
      Set.range scalar) :
    ∀ m a, ((choice.prepared shrinking old).mapParameters v m).scalar a ∈ Set.range scalar := by
  rcases history with ⟨middle, shrink, rfl⟩
  have hc' := covers_cast (eq_of_heq choice'.output) (prepared_heq choice' shrinking' old).symm _ hc
  refine covers_cast (eq_of_heq choice.output).symm (prepared_heq choice shrinking old) v ?_
  have hlower (u : {z // vertices (beforeRefresh B.degrees n) B.port suffix z = v})
      (w : {z // vertices (beforeRefresh B.degrees n) B.port suffix z = shiftNum t v})
      (hw : shiftNum (refreshLaneEmbed B.port suffix t) u.val = w.val)
      (hw' : ∀ m a, ((shrinking'.prepared old).mapParameters w.val m).scalar a ∈
        Set.range scalar) :
      ∀ m a, ((shrinking.prepared old).mapParameters u.val m).scalar a ∈ Set.range scalar := by
    rw [← hw] at hw'
    exact SelectedShrinks.scalar_mem_range_of_shiftAgree _ shrinking shrinking' old hshrink _ hw'
  rintro (m | ⟨u, m⟩)
  · let y := ((RefreshNumbering.output middle B.graph valid.portOrder valid.loopless
      B.slots).nodes.symm v).1
    have h' := (scalarBank_iff_of_table choice'.term (shiftNum t v) _ rfl HEq.rfl scalar).mp
      (ScalarBank.nonempty_iff.mpr fun m => hc' (.inl m))
    exact ScalarBank.nonempty_iff.mp ((scalarBank_iff_of_table choice.term v _ rfl HEq.rfl
      scalar).mpr (entry_mem_range_of_heq (blockWidth_shift middle t hmid y)
        (hterm y).1 (hterm y).2 h')) m
  · exact hlower u _ (shiftNum_eq_refreshFiberShift t v u) (fun m => hc' (.inr ⟨_, m⟩)) m

end BlockTables.BlockSelection

namespace NativeOwnerSchedule.SelectedBlocks

variable {r : ℕ} (s : BitString r)

/-- **Coverage at a translate.** For two selections of one iteration that agree under
translation by `s`, a list covering every map of the second at the translate of `v` covers
every map of the first at `v`, for every old record family. -/
theorem scalar_mem_range_of_shiftAgree : {t n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) →
    sel.ShiftAgree s sel' → (v : NumberedPosition (B.outputBases t n) r) →
    (∀ m a, ((sel'.prepared old).mapParameters (shiftNum s v) m).scalar a ∈ Set.range scalar) →
    ∀ m a, ((sel.prepared old).mapParameters v m).scalar a ∈ Set.range scalar
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, _ => fun m => Empty.elim m
  | _ + 1, _, _, _, _, _, _, _, _, _, _, .cons (rest := rest) choice _ shrinking later,
      .cons choice' _ shrinking' later', old, hagree, v, hc => by
    rintro (m | ⟨u, m⟩)
    · exact scalar_mem_range_of_shiftAgree later later' _ hagree.1 v (fun m => hc (.inl m)) m
    · exact BlockSelection.scalar_mem_range_of_shiftAgree choice choice' shrinking shrinking' _
        old hagree.2.1 hagree.2.2.1 hagree.2.2.2 u.val
        (fun m => hc (.inr ⟨rest.fiberShift s v u, m⟩)) m

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
