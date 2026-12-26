/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshTapePort
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedShrinks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyBlockIteration

/-!
# Prepared contractions of selected blocks and iterations

A `PreparedContraction` records, at every terminal position, the hidden choices, the original
assignments and the local maps of one summand. There is one for a single shrinking step
(`ShrinkVertexStep.preparedTerm`) and one for a single refresh
(`BlockVertexHistory.refreshEvaluator`). This file composes them along the summands that the
private words select. Each stage is appended to the later stages in right-associated order,
and the record transfer of the actual history decodes the earlier records.

The tensor identity of each contraction is a field of `PreparedContraction`, so the
constructions here need no separate correctness theorem.

`SelectedBlocks` is the data form of `VertexIteration.MatchesWords`, which only asserts that the
words select some blocks: the prepared contraction needs the selected terms themselves. This is
how `SelectedShrinks` keeps the selected shrinking terms of `MatchesGuessTape`.
`VertexIteration.MatchesGridWords` corresponds to a selection with `SelectedBlocks.AllFollowGrid`
(`SelectedBlocks.exists_of_matchesGridWords`), and `SelectedBlocks.ofMatchesGridWords` chooses
one.

## Main definitions

* `NativeOwnerSchedule.SelectedShrinks.prepared`: the prepared contraction of a selected
  shrinking history.
* `BlockVertexHistory.preparedFromSelection`: the selected shrinking history, followed by the
  selected refresh.
* `BlockTables.BlockSelection.prepared`: the same contraction, with the output network of a
  block selection.
* `NativeOwnerSchedule.SelectedBlocks`: the selected block and shrinking terms of every block of
  an iteration, read from its private words.
* `NativeOwnerSchedule.SelectedBlocks.prepared`: the prepared contraction of a whole iteration.
* `NativeOwnerSchedule.SelectedBlocks.AllFollowGrid`: every selected refresh follows the fixed
  port grid.
* `NativeOwnerSchedule.SelectedBlocks.ofMatchesGridWords`: a selection chosen from words with
  fixed-grid certificates; `ofMatchesGridWords_allFollowGrid` says its refreshes follow the grid.

## Main results

* `BlockTables.BlockSelection.prepared_heq`: a block selection's contraction is its selection
  contraction, transported to the output network.
* `NativeOwnerSchedule.SelectedBlocks.exists_of_matchesGridWords`: words with fixed-grid
  certificates carry a selection whose refreshes all follow the fixed port grid.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep

namespace SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- The prepared contraction of a selected shrinking history, in the right-associated order of
the history. Each step's records are installed under its fresh record tag. -/
@[expose] noncomputable def prepared :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    SelectedShrinks S port suffix hist N M words →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    PreparedContraction N M hist.place (hist.terminalRecords old).Address
  | [], _, _, _, _, N, _, _, .nil .., old => PreparedContraction.identity N old.Address
  | _ :: _, _, _, _, _, N, _, _, .cons (step := step) (rest := rest) term _ _ grid _ later, old =>
    let earlier := step.terminalRecords old
    let before : PreparedContraction N (step.outputNumbering.network term.network)
        step.place earlier.Address := (step.preparedTerm N term S grid).rekey
      (fun _ => Sum.inl) (fun _ => fun | .inl e => some e | .inr _ => none)
    let transfer := rest.recordTransfer earlier
    before.append (prepared later earlier) transfer.embedAt transfer.recover
termination_by structural selection => selection

end SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

open NativeOwnerSchedule RefreshNumbering PortRefresh RotationMap PartyTensor

variable {K D : Type} [CommSemiring K] {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}

/-- The prepared contraction of a block: the selected shrinking history followed by the selected
refresh, with the shrinking and refresh record transfers of the block. -/
@[expose] noncomputable def preparedFromSelection
    (history : BlockVertexHistory ports hn nl slots js A F)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
    {input : A.Network K} {middle : history.middle.Network K}
    (term : (plan history.middle middle).PortTerm (G := ports) (K := K))
    {S : ShrinkGrid K} {words : PayloadTape (guessRows port suffix js n)}
    (selected : SelectedShrinks S port suffix history.shrinking input middle words) :
    PreparedContraction input (termNetwork history.middle middle hn nl slots term)
      history.place (history.terminalRecords old).Address :=
  let transfer := history.refreshTransfer old
  (selected.prepared old).append (history.refreshEvaluator old middle term) transfer.embedAt
    transfer.recover

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.BlockSelection

open Geometry SixPartyLayout NativeOwnerSchedule PortRefresh RefreshNumbering

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {n suffix : ℕ}

/-- The prepared contraction of a block selection, with the selection's output network: the
selection contraction transported along the output equality of the selection. -/
@[expose] noncomputable def prepared
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees))) :
    PreparedContraction input output history.place (history.terminalRecords old).Address :=
  match F, history, output, choice, shrinking with
  | _, ⟨_, _, rfl⟩, _, choice, shrinking =>
    (eq_of_heq choice.output).symm ▸
      BlockVertexHistory.preparedFromSelection _ old choice.term shrinking

/-- A block selection's prepared contraction is its selection contraction, transported to the
output network. -/
theorem prepared_heq
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input : A.Network K} {output : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (shrinking : SelectedShrinks B.grid B.port suffix history.shrinking
      input choice.middle choice.tape)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees))) :
    HEq (BlockVertexHistory.preparedFromSelection history old choice.term shrinking)
      (choice.prepared shrinking old) := by
  cases history with
  | mk middle shrink restored =>
    cases restored
    dsimp only [BlockSelection.prepared]
    exact (eqRec_heq (φ := fun M => PreparedContraction input M _ _)
      (eq_of_heq choice.output).symm _).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.BlockSelection

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- The selected block and shrinking terms of every block of an iteration, read from its
private words. The network after each block is the input of the next one. -/
inductive SelectedBlocks (valid : B.Valid) (r : ℕ) :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    VertexIteration B r t A F → A.Network K → F.Network K → B.IterationTape r t n → Type
  /-- Without blocks, the input network is the output network. -/
  | nil {n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) r} (N : A.Network K)
      (tape : B.IterationTape r 0 n) :
      SelectedBlocks valid r (.nil A) N N tape
  /-- A selected first block, whose words are the first private words, followed by a selection
  of the remaining blocks. -/
  | cons {t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (t + 1))}
      {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
      {F : Level (B.outputBases t (B.nextBases n)) (2 ^ B.degrees.headD B.port) r}
      {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
      {rest : VertexIteration B r t A F}
      {input : L.Network K} {mid : A.Network K} {output : F.Network K}
      {tape : B.IterationTape r (t + 1) n}
      (choice : B.BlockSelection valid block input mid)
      (words : choice.words B = tape.1)
      (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r t)
        block.shrinking input choice.middle choice.tape)
      (later : SelectedBlocks valid r rest mid output tape.2) :
      SelectedBlocks valid r (.cons block rest) input output tape

namespace SelectedBlocks

variable {valid : B.Valid} {r : ℕ}

/-- The prepared contraction of a selected iteration, in right-associated order, on the selected
network at every block boundary. -/
@[expose] noncomputable def prepared :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input : A.Network K} → {output : F.Network K} →
    {tape : B.IterationTape r t n} → SelectedBlocks valid r history input output tape →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) →
    PreparedContraction input output history.place (history.terminalRecords old).Address
  | 0, _, _, _, _, N, _, _, .nil .., old => PreparedContraction.identity N old.Address
  | _ + 1, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _ shrinking later,
      old =>
    let prior := block.terminalRecords old
    let transfer := rest.recordTransfer prior
    (choice.prepared shrinking old).append (prepared later prior) transfer.embedAt transfer.recover
termination_by structural selection => selection

/-- Every selected refresh follows the fixed port grid. -/
@[expose] def AllFollowGrid : {t n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} →
    {input : A.Network K} → {output : F.Network K} → {tape : B.IterationTape r t n} →
    SelectedBlocks valid r history input output tape → Prop
  | 0, _, _, _, _, _, _, _, .nil .. => True
  | _ + 1, _, _, _, _, _, _, _, .cons choice _ _ later =>
    choice.FollowsFixedGrid B ∧ AllFollowGrid later
termination_by structural selection => selection

/-- Words matched with fixed-grid certificates carry a selection whose refreshes all follow the
fixed port grid. -/
theorem exists_of_matchesGridWords {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r t n} (h : history.MatchesGridWords B valid input output tape) :
    ∃ sel : SelectedBlocks valid r history input output tape, sel.AllFollowGrid := by
  induction history with
  | nil =>
    obtain rfl : input = output := h
    exact ⟨.nil input tape, trivial⟩
  | cons _ _ ih =>
    obtain ⟨middle, sel, words, grid, tail⟩ := h
    obtain ⟨shrinking⟩ := SelectedShrinks.of_match B.grid _ _ _ _ sel.matched
    obtain ⟨later, hl⟩ := ih tail
    exact ⟨.cons sel words shrinking later, grid trivial, hl⟩

section OfMatchesGridWords

variable {t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n} (h : history.MatchesGridWords B valid input output tape)

/-- A selection of the blocks of an iteration, chosen from words matched with fixed-grid
certificates. -/
noncomputable def ofMatchesGridWords : SelectedBlocks valid r history input output tape :=
  (exists_of_matchesGridWords h).choose

/-- Every refresh of the selection chosen by `ofMatchesGridWords` follows the fixed port grid. -/
theorem ofMatchesGridWords_allFollowGrid : (ofMatchesGridWords h).AllFollowGrid :=
  (exists_of_matchesGridWords h).choose_spec

end OfMatchesGridWords

end SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeOwnerSchedule
