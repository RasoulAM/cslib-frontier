/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedBlocksPrepared
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRefreshBank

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

## Main results

* `NativeOwnerSchedule.SelectedShrinks.scalar_mem_range`: a list covering the shrinking grid
  covers every map of a selected shrinking history.
* `NativeOwnerSchedule.SelectedBlocks.scalar_mem_range`: a list covering the shrinking grid and
  the port tables covers every map of a selected iteration whose refreshes all follow the fixed
  port grid.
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

/-- Coverage passes along a heterogeneous equality of contractions with equal output networks:
`BlockSelection.prepared` is such a cast of the selection's contraction (`prepared_heq`). -/
private theorem covers_cast {V E W F : Type} [Finite V] {src dst : E → V}
    {src' dst' : F → W} {N : WidthNetwork src dst K} {M M' : WidthNetwork src' dst' K}
    {place : V → W} {Address : W → Type}
    {e : PreparedContraction N M place Address} {e' : PreparedContraction N M' place Address}
    (ho : M = M') (he : HEq e e')
    (hc : ∀ v m a, (e.mapParameters v m).scalar a ∈ Set.range scalar) :
    ∀ v m a, (e'.mapParameters v m).scalar a ∈ Set.range scalar := by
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
    refine covers_cast (eq_of_heq choice.output).symm
      (BlockSelection.prepared_heq choice shrinking old) ?_
    rintro v (m | ⟨u, m⟩) a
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

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
