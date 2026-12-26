/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifCount
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedGlobalMonomial
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectedBlocksPrepared
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalRecords
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryRegs
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshDemandOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkFieldBounds
import CslibFrontier.Foundations.Data.Nat.Card

/-!
# Copy counts of selected iterations

The prepared contraction of a selected iteration (`NativeOwnerSchedule.SelectedBlocks.prepared`)
repeats each local map of its terminal positions a number of times, its copies. Each coordinate of
the claim of that contraction in a scalar bank counts selected parameters of these copies, so it is
at most the total number of copies (`PreparedContraction.claim_le_copyCount`). This file bounds
that total by a constant that depends only on the block tables, the depth and a bound on the input
widths, not on the number of positions.

The count runs over the history. A shrinking step has at most `6 * (3 * roleCount j)` local maps at
each output position, each with at most `W + 1` copies when the widths before the step are at most
`W`. A refresh has one local map, with at most `W + 1` copies when the widths of the shrinking
history before it are at most `W`. Each later step gathers a fiber of positions into one: of size
`divisor js` for a shrinking step and `divisor B.degrees` for a block. The same per-position counts
of local sites and maps bound the sizes of the stage orders of a shrinking step
(`shrinkOrders_bounds`).

## Main definitions

* `BinaryLane.shrinksMapCountBound`, `BinaryLane.blocksMapCountBound`: counts of the local maps at
  a terminal position of a shrinking history and of an iteration.
* `BinaryLane.BlockTables.localCopyBound`: the bound on every claim coordinate of a selected
  iteration.

## Main results

* `BinaryLane.ShrinkVertexStep.shrinkOrders_bounds`: the counts of the stage orders of a shrinking
  step at one position.
* `BinaryLane.NativeOwnerSchedule.SelectedBlocks.claim_le_localCopyBound`: every claim coordinate
  of a selected iteration is at most `localCopyBound`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout NativeOwnerSchedule

/-! ### Stage orders of a shrinking step -/

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

private theorem card_localSite (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    Nat.card (step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) =
      3 * roleCount j := by
  let P := fun s m => step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm v
  have e : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v) ≃
      {p : SixPartyLayout.Site × step.geometry.Motif // P p.1 p.2} :=
    (Equiv.prodComm _ _).subtypeEquiv fun _ => Iff.rfl
  rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype P)), Nat.card_sigma]
  have hc : Fintype.card SixPartyLayout.Site = 3 := by decide
  simp only [P, step.geometry.card_roleSite, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul]

private theorem card_sigma_localSite_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {β : Type} [Finite β]
    (P : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v) → β → Prop) :
    Nat.card ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      {b : β // P a b}) ≤ Nat.card β * (3 * roleCount j) := by
  rw [← Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), ← step.card_localSite v]
  exact (Finite.card_subtype_le _).trans_eq ((Nat.card_prod _ _).trans (Nat.mul_comm _ _))

private theorem card_localMap_le (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    Nat.card (step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) ≤
      6 * (3 * roleCount j) :=
  (step.card_sigma_localSite_le v _).trans_eq (by rw [Nat.card_eq_fintype_card]; rfl)

/-- **Stage order counts.** In any stage orders `O` of a shrinking step at an output position, the
fiber has `fiberCount j` old tensors, there are at most `8 * (3 * roleCount j)` private supply
words and at most `6 * (3 * roleCount j)` local maps, each party has at most `8` incident supplies,
and there are exactly `shrinkRecordBound (2 ^ j) out` immediate records. -/
theorem shrinkOrders_bounds (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (O : step.ShrinkOrders v) :
    O.ownerCount = fiberCount j ∧
    O.privCount ≤ 8 * (3 * roleCount j) ∧
    O.mapCount ≤ 6 * (3 * roleCount j) ∧
    (∀ p, O.incCount p ≤ 8) ∧
    O.count = shrinkRecordBound (2 ^ j) out := by
  have hsup : Nat.card Supply = 8 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨(Nat.card_eq_of_equiv_fin O.owners).symm.trans (step.card_fiber v),
    (Nat.card_eq_of_equiv_fin O.privOrder).symm.trans_le
      ((step.card_sigma_localSite_le v _).trans_eq (by rw [hsup])),
    (Nat.card_eq_of_equiv_fin O.mapOrder).symm.trans_le (step.card_localMap_le v), fun p => ?_,
    (Nat.card_eq_of_equiv_fin O.order).symm.trans (step.card_records v)⟩
  rw [← Nat.card_eq_of_equiv_fin (O.inc p).symm, ← hsup]
  exact Finite.card_subtype_le _

end ShrinkVertexStep

/-! ### Copy count bounds -/

/-- A count of the local maps at a terminal position of a shrinking history with degree exponents
`js`: the step of exponent `j` contributes `6 * (3 * roleCount j)` maps at each of the
`divisor js` positions that the later steps gather into one. -/
def shrinksMapCountBound : List ℕ → ℕ
  | [] => 0
  | j :: js => shrinksMapCountBound js + divisor js * (6 * (3 * roleCount j))

/-- A count of the local maps at a terminal position of a depth-`k` iteration of blocks with degree
exponents `js`: each block contributes one refresh map and `shrinksMapCountBound js` shrinking maps
at each of the `divisor js ^ k'` positions that the `k'` later blocks gather into one. -/
@[expose] def blocksMapCountBound (js : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blocksMapCountBound js k + divisor js ^ k * (1 + shrinksMapCountBound js)

/-- The bound on every claim coordinate of a selected depth-`depth` iteration of `T` whose input
widths are at most `W` (`NativeOwnerSchedule.SelectedBlocks.claim_le_localCopyBound`):
`blocksMapCountBound T.degrees depth` local maps, each with at most
`T.fieldGrowth ^ depth * (W + 1) + 1` copies. -/
@[expose] def BlockTables.localCopyBound {K D : Type} [Fintype D] (T : BlockTables K D)
    (depth W : ℕ) : ℕ :=
  blocksMapCountBound T.degrees depth * (T.fieldGrowth ^ depth * (W + 1) + 1)

section CopyCount

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W} {A : W → Type}

/-- The total number of copies of the local maps at a terminal position. -/
private noncomputable def copyCount (eval : PreparedContraction N M place A) (v : W) : ℕ :=
  letI := eval.mapFinite v
  letI := Fintype.ofFinite (eval.Map v)
  ∑ m, (eval.mapParameters v m).copies

private theorem copyCount_rekey {B : W → Type} (eval : PreparedContraction N M place A)
    (embed : ∀ v, A v → B v) (recover : ∀ v, B v → Option (A v)) (v : W) :
    copyCount (eval.rekey embed recover) v = copyCount eval v := by
  classical
  unfold copyCount; simp only [PreparedContraction.rekey]; congr 1

private theorem copyCount_of_isEmpty (eval : PreparedContraction N M place A) (v : W)
    (h : IsEmpty (eval.Map v)) : copyCount eval v = 0 :=
  Finset.sum_eq_zero fun m _ => (h.false m).elim

private theorem copyCount_subst_network {M' : WidthNetwork src' dst' K} (h : M = M')
    (eval : PreparedContraction N M place A) (v : W) :
    copyCount (h ▸ eval : PreparedContraction N M' place A) v = copyCount eval v := by
  subst h; rfl

private theorem copyCount_eq_sum (eval : PreparedContraction N M place A) (v : W)
    (inst : Fintype (eval.Map v)) :
    copyCount eval v = @Finset.sum (eval.Map v) ℕ _ (@Finset.univ (eval.Map v) inst)
      (fun m => (eval.mapParameters v m).copies) :=
  Finset.sum_congr (congrArg (@Finset.univ (eval.Map v)) (Subsingleton.elim _ _)) fun _ _ => rfl

private theorem copyCount_of_unique (eval : PreparedContraction N M place A) (v : W)
    (h : Unique (eval.Map v)) :
    copyCount eval v = (eval.mapParameters v h.default).copies := by
  let := h; rw [copyCount_eq_sum eval v inferInstance]; simp

private theorem copyCount_append_le {U H : Type} [Finite W] {src'' dst'' : H → U}
    {T : WidthNetwork src'' dst'' K} {last : W → U} {B : U → Type}
    (a : PreparedContraction N M place A) (b : PreparedContraction M T last B)
    (earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v)
    (decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)) (v : U)
    {ub lb fib : ℕ} (hb : copyCount b v ≤ ub)
    (ha : ∀ z : {z // last z = v}, copyCount a z.val ≤ lb)
    (hfib : Nat.card {z // last z = v} = fib) :
    copyCount (a.append b earlierKey decode) v ≤ ub + fib * lb := by
  classical
  let : Fintype (b.Map v) := @Fintype.ofFinite _ (b.mapFinite v)
  let : Fintype {z // last z = v} := Fintype.ofFinite _
  let : ∀ z : {z // last z = v}, Fintype (a.Map z.val) :=
    fun z => @Fintype.ofFinite _ (a.mapFinite z.val)
  have happ : copyCount (a.append b earlierKey decode) v =
      copyCount b v + ∑ z : {z // last z = v}, copyCount a z.val := by
    rw [copyCount_eq_sum (a.append b earlierKey decode) v
      (inferInstanceAs (Fintype (b.Map v ⊕ (z : {z // last z = v}) × a.Map z.val))),
      copyCount_eq_sum b v inferInstance,
      show (∑ z : {z // last z = v}, copyCount a z.val) =
        ∑ z : {z // last z = v}, ∑ m : a.Map z.val, (a.mapParameters z.val m).copies from
          Finset.sum_congr rfl fun z _ => copyCount_eq_sum a z.val inferInstance]
    exact (Fintype.sum_sum_type _).trans (congrArg _ (Fintype.sum_sigma _))
  rw [happ]
  exact (Nat.add_le_add hb (Finset.sum_le_sum fun z _ => ha z)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hfib])

end CopyCount

namespace NativeOwnerSchedule

private theorem SelectedShrinks.copyCount_le {K : Type} [CommSemiring K] {S : ShrinkGrid K}
    {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words)
      (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
      (v : NumberedPosition (beforeRefresh js n) (port + suffix)) {W : ℕ},
      (∀ s a, sel.widthAt s a ≤ W) →
      copyCount (sel.prepared old) v ≤ shrinksMapCountBound js * (W + 1)
  | [], _, _, _, _, _, _, _, .nil .., old, v, W, _ =>
    (copyCount_of_isEmpty _ _ (inferInstanceAs (IsEmpty Empty))).le.trans (Nat.zero_le _)
  | j :: js, _, _, _, _, N, _, _, .cons (step := step) (rest := rest) term _ _ grid _ later, old,
      v, W, hW => by
    classical
    have hW_N : ∀ a, N.width a ≤ W := fun a =>
      (widthNum_arcNumber N a).symm ▸ hW 0 (ShrinkVertexStep.arcNumber _ _ _ a)
    have hstep_each : ∀ z : {z // rest.place z = v},
        copyCount (step.preparedTerm N term S grid) z.val ≤ 6 * (3 * roleCount j) * (W + 1) := by
      intro z
      let := @Fintype.ofFinite _ ((step.preparedTerm N term S grid).mapFinite z.val)
      rw [copyCount_eq_sum (step.preparedTerm N term S grid) z.val inferInstance]
      exact (Finset.sum_le_card_nsmul _ _ _ fun m _ =>
        S.copies_le term.order (step.inputNetwork N).width (fun _ => hW_N _) m.motif).trans
        (Nat.mul_le_mul_right _
          (Nat.card_eq_fintype_card.symm.trans_le (step.card_localMap_le z.val)))
    exact (copyCount_append_le _ _ _ _ v
      (copyCount_le later (step.terminalRecords old) v fun s a => hW (s + 1) a)
      (fun z => (copyCount_rekey _ _ _ _).trans_le (hstep_each z)) (rest.card_fiber v)).trans_eq
      (by rw [shrinksMapCountBound]; ring)

namespace SelectedBlocks

open BlockTables

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ}

private theorem copyCount_le :
    ∀ {t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
      {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
      {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
      {tape : B.IterationTape r t n}
      (sel : SelectedBlocks valid r history input output tape)
      (old : RecordFamily (NumberedPosition n (B.inputLanes r t)))
      (x : NumberedPosition (B.outputBases t n) r) {W : ℕ},
      (∀ a, input.width a ≤ W) →
      copyCount (sel.prepared old) x ≤ B.localCopyBound t W
  | 0, _, _, _, _, _, _, _, .nil .., old, x, W, _ =>
    (copyCount_of_isEmpty _ _ (inferInstanceAs (IsEmpty Empty))).le.trans (Nat.zero_le _)
  | t + 1, _, _, _, .cons block rest, input, _, _, .cons choice _ shrinking later, old, x, W,
      hW => by
    classical
    set W1 := B.fieldGrowth * (W + 1)
    set Wmax := B.fieldGrowth ^ (t + 1) * (W + 1)
    have hgrowth : (B.grid.fieldFactor + 1) ^ B.degrees.length ≤ B.fieldGrowth ^ (t + 1) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_self_pow (Nat.succ_ne_zero t) _)
    have hW_sh : ∀ s a, shrinking.widthAt s a ≤ Wmax := fun s a =>
      Nat.le_of_succ_le ((shrinking.widthAt_add_one_le hW s a).trans
        (Nat.mul_le_mul_right _ hgrowth))
    have hW1_pos : 0 < W1 :=
      Nat.mul_pos (by unfold BlockTables.fieldGrowth; positivity) (Nat.succ_pos W)
    have ih := copyCount_le later (block.terminalRecords old) x (W := W1 - 1)
      (fun a => by have := choice.growth W hW a; omega)
    rw [BlockTables.localCopyBound, show B.fieldGrowth ^ t * (W1 - 1 + 1) = Wmax by
      rw [Nat.sub_add_cancel hW1_pos]; dsimp only [W1, Wmax]; ring] at ih
    have hblock_each : ∀ z : {z // rest.place z = x},
        copyCount (choice.prepared shrinking old) z.val ≤
          (1 + shrinksMapCountBound B.degrees) * (Wmax + 1) := by
      intro z
      cases block with
      | mk middle shrink restored =>
        cases restored
        rw [show copyCount (choice.prepared shrinking old) z.val =
            copyCount (BlockVertexHistory.preparedFromSelection ⟨middle, shrink, rfl⟩
              old choice.term shrinking) z.val from
          copyCount_subst_network (eq_of_heq choice.output).symm _ z.val]
        have href_copy :
            copyCount (BlockVertexHistory.refreshEvaluator ⟨middle, shrink, rfl⟩
              old choice.middle choice.term) z.val ≤ Wmax + 1 := by
          rw [show copyCount (BlockVertexHistory.refreshEvaluator ⟨middle, shrink, rfl⟩
              old choice.middle choice.term) z.val =
            copyCount (RefreshNumbering.preparedTerm (L := middle) (N := choice.middle)
              (ports := B.graph) (hn := valid.portOrder) (nl := valid.loopless)
              (slots := B.slots) choice.term) z.val from copyCount_rekey ..]
          set here := (RefreshNumbering.output middle B.graph valid.portOrder valid.loopless
            B.slots).nodes.symm z.val
          have hmax : Finset.univ.sup
              ((RefreshNumbering.plan middle choice.middle).blockWidth here.1) ≤ Wmax :=
            Finset.sup_le fun a _ => by
              rw [RefreshNumbering.blockWidth_eq_planTieArc]
              exact ((SelectedShrinks.widthAt_length shrinking _).trans
                (widthNum_arcNumber choice.middle _)).symm ▸
                hW_sh B.degrees.length (ShrinkVertexStep.arcNumber _ _ _
                  (RefreshNumbering.planTieArc middle here.1 a))
          exact (copyCount_of_unique _ _ (inferInstanceAs (Unique Unit))).trans_le
            ((choice.indexed.copies_eq here.1).symm.trans_le
              (Nat.add_le_add_right ((Nat.div_le_self ..).trans hmax) 1))
        exact (copyCount_append_le _ _ _ _ z.val href_copy
          (fun y => SelectedShrinks.copyCount_le shrinking old y.val hW_sh)
          (Cslib.ForMathlib.Nat.card_fiber_equiv _ z.val)).trans_eq (by ring)
    exact (copyCount_append_le _ _ _ _ x ih hblock_each (rest.card_fiber x)).trans_eq
      (by rw [BlockTables.localCopyBound, blocksMapCountBound]; ring)

/-- **Claims of a selected iteration.** If the input widths of a selected depth-`t` iteration are
at most `W`, then for any old records, any terminal position `x` and any scalar bank, every
coordinate of the claim of its prepared contraction at `x` is at most `B.localCopyBound t W`. -/
theorem claim_le_localCopyBound {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r t A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r t n} (sel : SelectedBlocks valid r history input output tape)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) {W : ℕ}
    (hW : ∀ a, input.width a ≤ W) (x : NumberedPosition (B.outputBases t n) r) {k : ℕ}
    {scalar : Fin k → K} (bank : (sel.prepared old).ScalarBank x scalar)
    (h : (sel.prepared old).Hidden x) (bits : ∀ e, BitString (output.width e)) (c : Fin k) :
    (sel.prepared old).claim x bank h bits c ≤ B.localCopyBound t W :=
  ((sel.prepared old).claim_le_copyCount x bank h bits c).trans (copyCount_le sel old x hW)

end SelectedBlocks

end NativeOwnerSchedule

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
