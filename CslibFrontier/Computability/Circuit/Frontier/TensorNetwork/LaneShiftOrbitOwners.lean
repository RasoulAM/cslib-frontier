/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftChargedBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftLaneOrders
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftVisitOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockBundles
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDecision
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodePairs

/-!
# Decoded summands and their owners from the base of a lane orbit

Let `hd` be the decision tree of an iteration on an input network invariant under lane
translation. Translating a terminal position `x` by a lane `s` translates the guess tape of a
summand (`BlockTables.tapeShift`), and the decoder accepts the translated tape with a summand
of the same layout bits (`BlockTables.IterationDecision.read_tapeShift`). The bundles of the two
summands at `x` and at its translate shift-match in lane-invariant stage orders
(`NativeOwnerSchedule.SelectedBlocks.bundle_shiftMatch`), so the summand decoded from the bits of
the guess tape moved by `bitShift` has the same layout bits, and its local data at `x` are the
local data of the original summand at the translate of `x` (`BlockTables.exists_shift_summand`).

The owners of a bundle (the input positions placed at its terminal position, in owner order)
depend only on the placement history and on the owner orders of the shrinking stages. When these
are transported under lane translation (`StageOrders.ShrinkOwnersShift`, which lane-invariant
stage orders satisfy), the owners of a selection at the translate of a position are the owners
at the position of any selection of the same iteration, with translated lanes. So the owners of
every summand at `x` are the owners at the base `(x.1, 0)` of the orbit of `x` of any summand with
the same layout bits, with their lanes translated by the input lane of `x.2`. A head that knows
only the layout bits of a summand can read its owners off one row per base and value of the
layout bits (`BlockTables.orbitOwnerRow`, to be stored with `BlockTables.layoutTable`).

Owners are listed from a scalar bank of the selection; they do not depend on which bank
(`NativeOwnerSchedule.SelectedBlocks.ownerList_eq_ofFn`). Over an arbitrary scalar list, a
selection may have no bank at a position, and its list of owners there is then empty.

## Main definitions

* `StageOrders.ShrinkOwnersShift`: the shrinking stages number the translate of an owner at the
  translate of a position as they number the owner at the position.
* `NativeOwnerSchedule.SelectedBlocks.ownerList`: the owners of a selected iteration at a
  terminal position, in owner order.
* `BlockTables.orbitOwnerRow`: the owners at the base of an orbit of a summand with given layout
  bits.

## Main results

* `BlockTables.exists_shift_summand`: the translated guess bits decode to a summand with the same
  layout bits, whose local data at every position are those of the original summand at the
  translated position.
* `NativeOwnerSchedule.SelectedBlocks.ownerList_shiftNum`: in stage orders that transport the
  shrinking owner orders, the owners of a selection at a translated position are the owners at
  the position of any selection of the same iteration, translated.
* `BlockTables.ownerList_eq_of_layouts`: selections of histories with the same layout bits list
  the same owners.
* `BlockTables.orbitOwnerRow_eq`: the owner row of the layout bits of a summand is its list of
  owners at the base.
* `BlockTables.orbitOwnerRow_eq_nil`: the owner row of layout bits that no summand with a bank at
  the base has is empty.
* `BlockTables.ofFn_owners_eq_orbitOwnerRow`: the owners of a summand at a terminal position are
  the owner row of its layout bits at the base, with translated lanes.
* `BlockTables.length_orbitOwnerRow_le`: an owner row has at most `divisor B.degrees ^ t`
  entries.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PreparedContraction PlacementTable.NativeBlock

/-! ### Owner numbers at translated positions

The owner numbers of a bundle depend only on the placement and the stage orders, and of the stage
orders only on the owner orders of the shrinking stages: the refresh stages have the single
original owner. Comparing them at two positions (`Recipe.Bundle.OwnersShift`) therefore needs no
agreement of widths, templates or scalar numbers, unlike `Recipe.Bundle.ShiftMatch`. -/

/-- **The shrinking owner orders are transported under lane translation**: at the translate of a
position, every shrinking stage numbers the translate of an owner as it numbers the owner. -/
def StageOrders.ShrinkOwnersShift (orders : StageOrders) : Prop :=
  ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (u : {u // step.place u = v}),
    ((orders.shrink step (shiftNum t v)).owners (step.fiberShift t v u) : ℕ) =
      (orders.shrink step v).owners u

/-- Lane-invariant stage orders transport the shrinking owner orders. -/
theorem StageOrders.LaneInvariant.shrinkOwnersShift {orders : StageOrders}
    (hinv : orders.LaneInvariant) : orders.ShrinkOwnersShift := fun step t v u => by
  rw [hinv.shrink step t v]
  exact congrArg Fin.val (ShrinkVertexStep.ShrinkOrders.shift_owners _ u)

/-- The shrinking stages of two selections of one shrinking history number owners at `v` and at
its translate by `s` alike, in stage orders that transport the shrinking owner orders. -/
private theorem NativeOwnerSchedule.SelectedShrinks.ownersShift {K : Type} [CommSemiring K]
    {S : ShrinkGrid K} {port suffix k : ℕ} {scalar : Fin k → K} (orders : StageOrders)
    (hown : orders.ShrinkOwnersShift) (s : BitString (port + suffix)) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N N' : A.Network K} →
    {M M' : C.Network K} → {words words' : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (sel' : SelectedShrinks S port suffix hist N' M' words') →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) → (ord : AddrOrder old) →
    (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    (bank : (sel.prepared old).ScalarBank v scalar) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) scalar) →
    Bundle.OwnersShift (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (hist.fiberShift s v)
  | [], _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, _, _ => fun _ => rfl
  | _ :: js, _, _, _, _, _, _, _, _, _, _, .cons (step := step) (rest := rest) _ _ _ _ _ later,
      .cons _ _ _ _ _ later', old, ord, v, bank, bank' => by
    refine Bundle.OwnersShift.congr_fiber
      (ρ := composeFiberCongr (rest.fiberShift s v)
        fun mid => step.fiberShift (historyLaneEmbed port suffix js s) mid.val) (fun _ => rfl) ?_
    exact Bundle.OwnersShift.append bank bank' (ownersShift orders hown s later later' _ _ v _ _)
      fun mid => hown step _ mid.val

open RefreshNumbering in
/-- The bundles of two selections of one block number owners at `v` and at its translate by `t`
alike, in stage orders that transport the shrinking owner orders. -/
private theorem BlockTables.BlockSelection.ownersShift {K D : Type} [CommSemiring K] [Fintype D]
    [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {n suffix k : ℕ} {scalar : Fin k → K}
    {A : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port suffix B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) suffix}
    {history : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees A F}
    {input input' : A.Network K} {output output' : F.Network K}
    (choice : B.BlockSelection valid history input output)
    (choice' : B.BlockSelection valid history input' output')
    (shrinking : NativeOwnerSchedule.SelectedShrinks B.grid B.port suffix history.shrinking input
      choice.middle choice.tape)
    (shrinking' : NativeOwnerSchedule.SelectedShrinks B.grid B.port suffix history.shrinking
      input' choice'.middle choice'.tape)
    (t : BitString suffix) (orders : StageOrders) (hown : orders.ShrinkOwnersShift)
    (old : RecordFamily (NumberedPosition n (laneBits B.port suffix B.degrees)))
    (ord : AddrOrder old) (v : NumberedPosition (B.nextBases n) suffix)
    (bank : (choice.prepared shrinking old).ScalarBank v scalar)
    (bank' : (choice'.prepared shrinking' old).ScalarBank (shiftNum t v) scalar) :
    Bundle.OwnersShift (choice.bundle orders shrinking old ord v bank)
      (choice'.bundle orders shrinking' old ord (shiftNum t v) bank') (history.fiberShift t v) := by
  rcases history with ⟨middle, shrink, rfl⟩
  dsimp only [BlockSelection.bundle]
  apply Bundle.OwnersShift.ofHEq_left; intro bnk
  apply Bundle.OwnersShift.ofHEq_right; intro bnk'
  have hlower (mid : {z // vertices (beforeRefresh B.degrees n) B.port suffix z = v})
      (w : {z // vertices (beforeRefresh B.degrees n) B.port suffix z =
        shiftNum t v})
      (hw : shiftNum (refreshLaneEmbed B.port suffix t) mid.val = w.val) :
      Bundle.OwnersShift (shrinking.bundle orders old ord mid.val (bnk.lower mid))
        (shrinking'.bundle orders old ord w.val (bnk'.lower w))
        ((shrink.fiberShift _ mid.val).trans (Equiv.subtypeEquivRight fun _ => by rw [hw])) := by
    obtain ⟨w, -⟩ := w
    dsimp only at hw
    subst hw
    exact NativeOwnerSchedule.SelectedShrinks.ownersShift orders hown _ shrinking shrinking' old
      ord mid.val _ _
  exact Bundle.OwnersShift.congr_fiber
    (ρ := composeFiberCongr (refreshFiberShift t v) fun mid =>
      (shrink.fiberShift (refreshLaneEmbed B.port suffix t) mid.val).trans
        (Equiv.subtypeEquivRight fun _ => by
          rw [shiftNum_eq_refreshFiberShift t v mid]))
    (fun _ => rfl) <| Bundle.OwnersShift.append bnk bnk' (fun _ => rfl)
      fun mid => hlower mid _ (shiftNum_eq_refreshFiberShift t v mid)

open BlockTables in
/-- The bundles of two selections of one iteration number owners at `v` and at its translate by
`s` alike, in stage orders that transport the shrinking owner orders. -/
private theorem NativeOwnerSchedule.SelectedBlocks.ownersShift {K D : Type} [CommSemiring K]
    [Fintype D] [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r k : ℕ}
    {scalar : Fin k → K} (orders : StageOrders) (hown : orders.ShrinkOwnersShift)
    (s : BitString r) :
    {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} →
    {history : VertexIteration B r t A F} → {input input' : A.Network K} →
    {output output' : F.Network K} → {tape tape' : B.IterationTape r t n} →
    (sel : SelectedBlocks valid r history input output tape) →
    (sel' : SelectedBlocks valid r history input' output' tape') →
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) → (ord : AddrOrder old) →
    (v : NumberedPosition (B.outputBases t n) r) →
    (bank : (sel.prepared old).ScalarBank v scalar) →
    (bank' : (sel'.prepared old).ScalarBank (shiftNum s v) scalar) →
    Bundle.OwnersShift (sel.bundle orders old ord v bank)
      (sel'.bundle orders old ord (shiftNum s v) bank') (history.fiberShift s v)
  | 0, _, _, _, _, _, _, _, _, _, _, .nil .., .nil .., _, _, _, _, _ => fun _ => rfl
  | t + 1, _, _, _, _, _, _, _, _, _, _, .cons (block := block) (rest := rest) choice _
      shrinking later, .cons choice' _ shrinking' later', old, ord, v, bank, bank' =>
    Bundle.OwnersShift.congr_fiber (ρ := composeFiberCongr (rest.fiberShift s v)
        fun mid => block.fiberShift (B.iterationLaneEmbed r t s) mid.val) (fun _ => rfl) <|
      Bundle.OwnersShift.append bank bank' (ownersShift orders hown s later later' _ _ v _ _)
        fun mid => BlockTables.BlockSelection.ownersShift choice choice' shrinking shrinking' _
          orders hown old ord mid.val _ _

/-! ### The owners of a selected iteration -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r m : ℕ} (orders : StageOrders) (scalar : Fin m → K) {t n : ℕ}
  {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
  {tape : B.IterationTape r t n}

/-- **The owners of a selected iteration at a terminal position**: the input positions placed at
`x`, numbered by the owner order of the bundle in the stage orders, read in a bank into `scalar`
(any bank gives the same list, `ownerList_eq_ofFn`), or empty when the selection has no such
bank at `x`. -/
noncomputable def ownerList (sel : SelectedBlocks valid r history input output tape)
    (x : NumberedPosition (B.outputBases t n) r) :
    List (NumberedPosition n (B.inputLanes r t)) :=
  ScalarBank.withBank (fun bank : (sel.prepared (RecordFamily.original _)).ScalarBank x scalar =>
    List.ofFn fun i => ((sel.bundle orders _ (AddrOrder.original _) x bank).owners.symm i).val) []

variable {input' : A.Network K} {output' : F.Network K} {tape' : B.IterationTape r t n}

/-- Two selections of one iteration list the owners of their bundles in the same order, in any
banks. -/
private theorem ofFn_owners_eq (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x scalar)
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank x scalar) :
    (List.ofFn fun i => ((sel.bundle orders _ (AddrOrder.original _) x bank).owners.symm i).val)
      = List.ofFn fun i =>
        ((sel'.bundle orders _ (AddrOrder.original _) x bank').owners.symm i).val :=
  let h := bundle_match orders sel sel' _ (AddrOrder.original _) x bank bank'
  List.ext_getElem (by simp only [List.length_ofFn]; exact Bundle.oldOut_length_eq _ _)
    fun i hi hi' => by
      simp only [List.getElem_ofFn]
      exact congrArg Subtype.val (h.owners_symm i (by simpa using hi) (by simpa using hi'))

/-- **The owners in any bank**: in every bank into `scalar` at `x`, the owners of the selection
at `x` are the owners of its bundle, in owner order. -/
theorem ownerList_eq_ofFn (sel : SelectedBlocks valid r history input output tape)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x scalar) :
    sel.ownerList orders scalar x = List.ofFn fun i =>
      ((sel.bundle orders _ (AddrOrder.original _) x bank).owners.symm i).val := by
  rw [ownerList, ScalarBank.withBank, dite_eq_left ⟨bank⟩]
  exact ofFn_owners_eq orders scalar sel sel x _ bank

/-- A bundle of a selected iteration has one owner per input position placed at its terminal
position: `divisor B.degrees ^ t` of them. -/
private theorem length_oldOut_bundle (sel : SelectedBlocks valid r history input output tape)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x scalar) :
    (sel.bundle orders _ (AddrOrder.original _) x bank).data.recipe.oldOut.length =
      divisor B.degrees ^ t := by
  rw [← history.card_fiber x,
    Nat.card_congr (sel.bundle orders _ (AddrOrder.original _) x bank).owners, Nat.card_fin]

/-- A selection lists at most `divisor B.degrees ^ t` owners at a terminal position. -/
private theorem length_ownerList_le (sel : SelectedBlocks valid r history input output tape)
    (x : NumberedPosition (B.outputBases t n) r) :
    (sel.ownerList orders scalar x).length ≤ divisor B.degrees ^ t := by
  rw [ownerList, ScalarBank.withBank]
  split
  · exact (List.length_ofFn.trans (length_oldOut_bundle orders scalar sel x _)).le
  · exact Nat.zero_le _

/-- **The owners at a translated position.** In stage orders that transport the shrinking owner
orders, the owners of a selection at the translate of `x` by `s` are the owners of any selection of
the same iteration at `x`, in the same order, with their lanes translated by the input lane of
`s`, when the selections have banks into `scalar` there. -/
theorem ownerList_shiftNum (hown : orders.ShrinkOwnersShift) (s : BitString r)
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape')
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared (RecordFamily.original _)).ScalarBank x scalar)
    (bank' : (sel'.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x) scalar) :
    sel'.ownerList orders scalar (shiftNum s x) =
      (sel.ownerList orders scalar x).map (shiftNum (B.iterationLaneEmbed r t s)) := by
  have h := ownersShift orders hown s sel sel' _ (AddrOrder.original _) x bank bank'
  rw [ownerList_eq_ofFn orders scalar sel x bank, ownerList_eq_ofFn orders scalar sel' _ bank',
    List.map_ofFn]
  refine List.ext_getElem ?_ fun i hi hi' => ?_
  · simp only [List.length_ofFn, length_oldOut_bundle]
  · simp only [List.getElem_ofFn, Function.comp_apply]
    exact congrArg Subtype.val (h.owners_symm i (by simpa using hi') (by simpa using hi))

end NativeOwnerSchedule.SelectedBlocks

namespace BlockTables

open NativeOwnerSchedule

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r m : ℕ} (orders : StageOrders) (scalar : Fin m → K)

/-! ### Placement histories with the same layout bits -/

section Layouts

variable {t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {F₁ F₂ : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {h₁ : VertexIteration B r t L F₁} {h₂ : VertexIteration B r t L F₂} {N N' : L.Network K}
  {M₁ : F₁.Network K} {M₂ : F₂.Network K} {tape₁ tape₂ : B.IterationTape r t n}

/-- **Two selections of placement histories with the same layout bits list the same owners** at
a terminal position where both have a bank into `scalar`. -/
theorem ownerList_eq_of_layouts (hl : h₁.layouts = h₂.layouts)
    (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks valid r h₂ N' M₂ tape₂)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank₁ : Nonempty ((sel₁.prepared (RecordFamily.original _)).ScalarBank x scalar))
    (bank₂ : Nonempty ((sel₂.prepared (RecordFamily.original _)).ScalarBank x scalar)) :
    sel₁.ownerList orders scalar x = sel₂.ownerList orders scalar x := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  obtain ⟨b₁⟩ := bank₁
  obtain ⟨b₂⟩ := bank₂
  rw [SelectedBlocks.ownerList_eq_ofFn orders scalar sel₁ x b₁,
    SelectedBlocks.ownerList_eq_ofFn orders scalar sel₂ x b₂]
  exact SelectedBlocks.ofFn_owners_eq orders scalar sel₁ sel₂ x b₁ b₂

/-- `NativeOwnerSchedule.SelectedBlocks.ownerList_shiftNum` for placement histories with the same
layout bits. -/
private theorem ownerList_shift_of_layouts (hown : orders.ShrinkOwnersShift) (s : BitString r)
    (hl : h₁.layouts = h₂.layouts) (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁)
    (sel₂ : SelectedBlocks valid r h₂ N' M₂ tape₂) (x : NumberedPosition (B.outputBases t n) r)
    (bank₁ : (sel₁.prepared (RecordFamily.original _)).ScalarBank x scalar)
    (bank₂ : (sel₂.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x) scalar) :
    sel₂.ownerList orders scalar (shiftNum s x) =
      (sel₁.ownerList orders scalar x).map (shiftNum (B.iterationLaneEmbed r t s)) := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  exact SelectedBlocks.ownerList_shiftNum orders scalar hown s sel₁ sel₂ x bank₁ bank₂

/-- Two selections of placement histories with the same layout bits on translated tapes,
following the fixed grid, with input widths agreeing under translation by the input lane of `s`,
have equal local data at `x` and at its translate in lane-invariant stage orders, for banks over
a scalar list with a left inverse `label`. -/
private theorem extract_shift_of_layouts (hinv : orders.LaneInvariant) (label : K → ℕ)
    (hlabel : ∀ i, label (scalar i) = i.val) (s : BitString r) (hl : h₁.layouts = h₂.layouts)
    (sel₁ : SelectedBlocks valid r h₁ N M₁ tape₁) (sel₂ : SelectedBlocks valid r h₂ N' M₂ tape₂)
    (htape : tape₂ = B.tapeShift s t n tape₁) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid)
    (hN : ∀ a, N'.width (shiftNum (B.iterationLaneEmbed r t s) a) = N.width a)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank₁ : (sel₁.prepared (RecordFamily.original _)).ScalarBank x scalar)
    (bank₂ : (sel₂.prepared (RecordFamily.original _)).ScalarBank (shiftNum s x) scalar) :
    sel₂.extract orders (shiftNum s x) bank₂ = sel₁.extract orders x bank₁ := by
  obtain ⟨rfl, ⟨⟩⟩ := VertexIteration.eq_of_layouts h₁ h₂ hl
  have h := sel₁.shiftAgree_of_tapeShift s sel₂ htape hg₁ hg₂ hN
  exact (sel₁.bundle_shiftMatch s orders hinv label hlabel sel₂ _ (fun _ => Equiv.refl _) _
    (AddrOrder.original_shiftCompatible _) h.1 x (levelRecWidth_shiftNum _ s x _ _ fun _ => h.2 _)
    bank₁ bank₂).data

end Layouts

/-! ### A family of summands -/

section Family

variable {t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
  {N : L.Network K} {I : Type} {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
  {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration B r t L (F i)}
  {dec : SelectionDecoder (B.IterationTape r t n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords B valid N (M i) (dec.write i))

local notation "sel " i:max => SelectedBlocks.ofMatchesGridWords (fixed i)

/-- **The translated guess bits decode to a summand with the same layout bits** whose local data
at every terminal position `y`, in lane-invariant stage orders and banks over one scalar list
with a left inverse `label`, are the local data of the original summand at the translate of `y`,
when the input network is invariant under translation by the input lane of `s`. -/
theorem exists_shift_summand (hinv : orders.LaneInvariant) (label : K → ℕ)
    (hlabel : ∀ i, label (scalar i) = i.val) (e : D ≃ Fin (Fintype.card D)) {Wd : ℕ}
    (bound : ∀ i, TapeFits B e B.fieldGrowth r t n Wd (dec.write i)) (s : BitString r)
    (hd : B.IterationDecision valid r t L N I F M paths dec)
    (hN : ∀ a, N.width (shiftNum (B.iterationLaneEmbed r t s) a) = N.width a)
    {c : BitString (guessBitCharge B B.fieldGrowth r t n Wd)} {j : I}
    (hj : (chargedDecoder B e B.fieldGrowth dec bound).read c = some j) :
    ∃ j₀, (chargedDecoder B e B.fieldGrowth dec bound).read
        (c ∘ bitShift B (wordShift B) B.fieldGrowth s t n Wd) = some j₀ ∧
      (paths j₀).layouts = (paths j).layouts ∧
      ∀ (y : NumberedPosition (B.outputBases t n) r)
        (bank₀ : ((sel j₀).prepared (RecordFamily.original _)).ScalarBank y scalar)
        (bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank (shiftNum s y) scalar),
        (sel j).extract orders (shiftNum s y) bank = (sel j₀).extract orders y bank₀ := by
  have rel := chargedDecoder_read_bitShift B (wordShift B) B.fieldGrowth e
    (visitOrder_selectionShift B e) s dec bound
    (fun i i' => (paths i').layouts = (paths i).layouts)
    (fun i => IterationDecision.read_tapeShift s hd hN ((dec.correct i _).mpr rfl)) c
  dsimp only at rel
  rw [hj] at rel
  rcases h : (chargedDecoder B e B.fieldGrowth dec bound).read
      (c ∘ bitShift B (wordShift B) B.fieldGrowth s t n Wd) with _ | j₀
  · rw [h] at rel
    cases rel
  · rw [h] at rel
    obtain ⟨hlay, htape⟩ : (paths j₀).layouts = (paths j).layouts ∧
        dec.write j = B.tapeShift s t n (dec.write j₀) := by
      cases rel with | some hr => exact hr
    exact ⟨j₀, rfl, hlay, fun y bank₀ bank => extract_shift_of_layouts orders scalar hinv label
      hlabel s hlay (sel j₀) (sel j) htape (SelectedBlocks.ofMatchesGridWords_allFollowGrid _)
      (SelectedBlocks.ofMatchesGridWords_allFollowGrid _) hN y bank₀ bank⟩

open Classical in
/-- **The owner row of layout bits `lam` at the base `b` of an orbit**: the owners at `(b, 0)`,
listed in a bank into `scalar`, of a representative summand with these layout bits that has a bank
there, or empty when no summand with these layout bits has one. -/
noncomputable def orbitOwnerRow (lam : List (List Bool)) (b : Fin (B.outputBases t n)) :
    List (NumberedPosition n (B.inputLanes r t)) :=
  if h : ∃ j, (paths j).layouts = lam ∧
      Nonempty (((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar) then
    (sel h.choose).ownerList orders scalar (b, 0)
  else []

/-- **An owner row has at most `divisor B.degrees ^ t` entries**: one per owner of the base. -/
theorem length_orbitOwnerRow_le (lam : List (List Bool)) (b : Fin (B.outputBases t n)) :
    (orbitOwnerRow orders scalar fixed lam b).length ≤ divisor B.degrees ^ t := by
  rw [orbitOwnerRow]
  split
  · exact SelectedBlocks.length_ownerList_le orders scalar _ _
  · exact Nat.zero_le _

/-- **The owner row of the layout bits of a summand is its list of owners at the base**, when it
has a bank into `scalar` there. -/
theorem orbitOwnerRow_eq (j : I) (b : Fin (B.outputBases t n))
    (hb : Nonempty (((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)) :
    orbitOwnerRow orders scalar fixed (paths j).layouts b =
      (sel j).ownerList orders scalar (b, 0) := by
  have hex : ∃ i, (paths i).layouts = (paths j).layouts ∧
      Nonempty (((sel i).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar) :=
    ⟨j, rfl, hb⟩
  rw [orbitOwnerRow, dite_eq_left hex]
  exact ownerList_eq_of_layouts orders scalar hex.choose_spec.1 _ _ _ hex.choose_spec.2 hb

/-- **An owner row without a representative is empty**: when no summand with the layout bits `lam`
has a bank into `scalar` at `(b, 0)`, the owner row of `lam` at `b` is empty. -/
theorem orbitOwnerRow_eq_nil (lam : List (List Bool)) (b : Fin (B.outputBases t n))
    (hb : ¬∃ j, (paths j).layouts = lam ∧
      Nonempty (((sel j).prepared (RecordFamily.original _)).ScalarBank (b, 0) scalar)) :
    orbitOwnerRow orders scalar fixed lam b = [] := by
  rw [orbitOwnerRow, dite_eq_right hb]

/-- **The owners of a summand from the row of its orbit.** In stage orders that transport the
shrinking owner orders, the owners of the bundle of a summand `j` at a terminal position `x`, in
any bank, are the owner row of the layout bits of `j` at the base `x.1`, in the same order, with
their lanes translated by the input lane of `x.2`, when some summand with these layout bits has a
bank at `(x.1, 0)`. -/
theorem ofFn_owners_eq_orbitOwnerRow (hown : orders.ShrinkOwnersShift) (j : I)
    (x : NumberedPosition (B.outputBases t n) r)
    (hb : ∃ i, (paths i).layouts = (paths j).layouts ∧
      Nonempty (((sel i).prepared (RecordFamily.original _)).ScalarBank (x.1, 0) scalar))
    (bank : ((sel j).prepared (RecordFamily.original _)).ScalarBank x scalar) :
    (List.ofFn fun i =>
        (((sel j).bundle orders _ (AddrOrder.original _) x bank).owners.symm i).val) =
      (orbitOwnerRow orders scalar fixed (paths j).layouts x.1).map
        (shiftNum (B.iterationLaneEmbed r t x.2)) := by
  have hx : shiftNum x.2 (x.1, 0) = x := Prod.ext rfl (zero_add x.2)
  obtain ⟨hlay, ⟨b₀⟩⟩ := hb.choose_spec
  have hrow := ownerList_shift_of_layouts orders scalar hown x.2 hlay (sel hb.choose) (sel j)
    (x.1, 0) b₀
    (cast (congrArg (((sel j).prepared (RecordFamily.original _)).ScalarBank · scalar) hx.symm)
      bank)
  rw [hx] at hrow
  rw [← SelectedBlocks.ownerList_eq_ofFn orders scalar (sel j) x bank, hrow, orbitOwnerRow,
    dite_eq_left hb]

end Family

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
