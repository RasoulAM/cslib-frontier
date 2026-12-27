/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactIterationLeaf
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodePairs
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRefreshLeafSound
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryLeafSound
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftReceivedWidths

/-!
# Soundness of the compact leaf compiler of a selected iteration

`CompactIterationLeaf` compiles the leaf at a path of the bundle of a selected iteration
(`BinaryLane.NativeOwnerSchedule.SelectedBlocks.bundle`) into register instructions and a compact
operation. This file proves that the operation, materialized from the catalog
`BinaryLane.numberedCatalog` with the register values of the run of the program, yields the recipe
of that leaf.

The compiler runs on one selection `sel` and reads the widths and words of the iteration from
registers, and, without blocks, takes the input widths of `sel` as constants. The leaf is that of
any selection `sel'` of the same iteration whose halo quantities the registers hold: the two
bundles have the same shape (`SelectedBlocks.bundle_match`), so the paths name the same owners.
A refresh leaf is sound by `RefreshNumbering.compileRefreshLeafAt_sound`, a leaf of the shrinking
history of a block by `SelectedShrinks.compileLeafAt_sound`, and the identity leaf at the end of
the iteration by `Recipe.compileIdentityLeaf_sound`, on the input widths without blocks and on the
restored widths of the last refresh (`RefreshNumbering.emitRefreshRecvRegs_sound`) after the last
block.

## Main results

* `SelectedBlocks.compileLeafAt_sound`: the compiled operation at a path yields the recipe of the
  leaf of any selection of the same iteration at that path.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe PreparedContraction RefreshNumbering NativeOwnerSchedule RotationMap

/-! ### Caps -/

/-- The cap of a refresh leaf bounds the identity leaf of a shrinking history and is positive. -/
private theorem caps_of_recv {port j power Wmax WordMax bound : ℕ} (hpow : 0 < power)
    (h : (2 ^ j + 2 ^ j) * max (2 ^ port * Wmax) ((Wmax + 1) * power + WordMax) ≤ bound) :
    (2 ^ port + 2 ^ port) * Wmax ≤ bound ∧ 0 < bound := by
  have h2 : 2 ≤ 2 ^ j + 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
  have hm : 1 ≤ max (2 ^ port * Wmax) ((Wmax + 1) * power + WordMax) :=
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos _) hpow).ne').trans
      ((Nat.le_add_right ..).trans (le_max_right ..))
  refine ⟨(show (2 ^ port + 2 ^ port) * Wmax = 2 * (2 ^ port * Wmax) by ring).trans_le
    ((Nat.mul_le_mul h2 (le_max_left ..)).trans h), ?_⟩
  exact (Nat.mul_pos (by omega) hm).trans_le h

/-- A scalar bank of a contraction transported to an equal output network gives a bank of the
contraction. -/
private theorem nonempty_scalarBank_of_heq {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M M'' : WidthNetwork src' dst' K} {place : V → W} {A : W → Type} (hM : M = M'')
    {eval₀ : PreparedContraction N M place A} {eval'' : PreparedContraction N M'' place A}
    (he : HEq eval₀ eval'') {v : W} {m : ℕ} {scalar : Fin m → K}
    (b : eval''.ScalarBank v scalar) : Nonempty (eval₀.ScalarBank v scalar) := by
  subst hM
  cases he
  exact ⟨b⟩

/-! ### Refresh leaves -/

section Refresh

variable {K D : Type} [Fintype D] {B : BlockTables K D}

variable {n r : ℕ} (L : Level n (2 ^ B.port) (B.port + r)) (N : L.Network K)
  {hn : 2 ≤ 2 ^ B.port} {nl : ∀ j i, B.graph.neighbor j i ≠ j}
  (term : (plan L N).PortTerm (G := B.graph) (K := K))
  (indexed : term.IndexedPayload (2 ^ B.degrees.headD B.port) B.resolution B.power B.portRate
    B.portCharge)
  (v : Fin (n * 2 ^ B.port) × BitString r)

local notation "here" => Equiv.symm (Numbering.nodes (output L B.graph hn nl B.slots)) v

/-- The hidden width, the grid directions and the received word of the refresh leaf at `v` are at
most `bound`, when the old darts at the region of `v` have widths at most `Wmax`, the indices of
the template there are at most `WordMax`, and `(d₀ + d₀) * max (2 ^ port * Wmax)
((Wmax + 1) * power + WordMax) ≤ bound`. -/
private theorem refreshLeaf_bounded {bound Wmax WordMax : ℕ} (hpow : 0 < B.power)
    (hW : ∀ a ∈ incidentArcs L {(here).1}, N.width a ≤ Wmax)
    (hpay : ∀ k d, ((indexed.indices (here).1).val (k, d)).val ≤ WordMax)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax) ≤ bound) :
    hiddenWidth L N B.graph hn nl B.slots v ≤ bound ∧
      (∀ a, WireEnergyGrid.direction ((plan L N).blockWidth (here).1 a)
        (Finset.univ.sup ((plan L N).blockWidth (here).1)) B.resolution B.power ≤ bound) ∧
      ∑ s, levelRecWidth (L.refresh B.graph hn nl B.slots) v (fun a =>
        (plan L N).slotWidth term.width ((output L B.graph hn nl B.slots).edges.symm a)) s ≤
        bound := by
  set U := max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax)
  have hd : 1 ≤ 2 ^ B.degrees.headD B.port := Nat.one_le_two_pow
  have hU : U ≤ bound := (Nat.le_mul_of_pos_left U (by omega)).trans hrecv
  have hU2 : U + U ≤ bound := (by nlinarith : U + U ≤ _).trans hrecv
  have hbundle (vp : (Fin n × BitString r) × Fin (2 ^ B.port))
      (hv : vp = here ∨ RefreshNumbering.base L vp = here) :
      ∑ k, (plan L N).width vp k ≤ 2 ^ B.port * Wmax :=
    (Finset.sum_le_sum fun k _ => hW _ (by
      simp only [incidentArcs, Set.mem_ofPred_eq, Equiv.apply_symm_apply, Set.mem_singleton_iff]
      exact hv.imp (congrArg Prod.fst) (congrArg Prod.fst))).trans_eq (by simp)
  have htie (a) : (plan L N).blockWidth (here).1 a ≤ Wmax :=
    (blockWidth_eq_planTieArc L N _ a).trans_le (hW _ (demandOrder_symm_mem_incidentArcs L _ a))
  have hcop : WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (here).1))
      B.resolution B.power ≤ Wmax + 1 :=
    Nat.succ_le_succ ((Nat.div_le_self ..).trans (Finset.sup_le fun a _ => htie a))
  have hrest (s : Fin (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port)) :
      levelRecWidth (L.refresh B.graph hn nl B.slots) v (fun a =>
        (plan L N).slotWidth term.width ((output L B.graph hn nl B.slots).edges.symm a)) s ≤
        U := by
    have hv := halfArc_incident L B.graph hn nl B.slots v (finSumFinEquiv.symm s)
    unfold levelRecWidth
    dsimp only at hv ⊢
    cases ha : (output L B.graph hn nl B.slots).edges.symm
        ((L.refresh B.graph hn nl B.slots).halfArc v (finSumFinEquiv.symm s)) with
    | mk vp sl =>
      rw [ha] at hv
      rcases sl with ⟨⟩ | d | _
      · exact (hbundle vp hv).trans (le_max_left ..)
      · have hvp : vp.1 = (here).1 := hv.elim (congrArg Prod.fst)
          (fun h => by simpa [PortRefresh.route] using congrArg Prod.fst h)
        change term.width vp.1 (vp.2, d) ≤ U
        rw [hvp, (term.template _).width_eq, ← indexed.copies_eq, ← indexed.header_eq,
          ← indexed.payload_eq]
        exact (Nat.add_le_add (Nat.mul_le_mul_right B.power hcop) (hpay _ _)).trans
          (le_max_right ..)
      · exact Nat.zero_le _
  refine ⟨?_, fun a => ?_, ((Finset.sum_le_sum fun s _ => hrest s).trans_eq (by simp)).trans
    hrecv⟩
  · have ho : ∑ k, N.width (outHalfArc L B.graph hn nl B.slots v k) ≤ 2 ^ B.port * Wmax :=
      (Finset.sum_le_sum fun k _ => hW _ (by simp [incidentArcs, outHalfArc])).trans_eq (by simp)
    have hi : ∑ k, N.width (inHalfArc L B.graph hn nl B.slots v k) ≤ 2 ^ B.port * Wmax :=
      (Finset.sum_le_sum fun k _ => hW _ (by simp [incidentArcs, inHalfArc])).trans_eq (by simp)
    exact (Nat.add_le_add (ho.trans (le_max_left ..)) (hi.trans (le_max_left ..))).trans hU2
  · have h1 : Wmax + 1 ≤ (Wmax + 1) * B.power := Nat.le_mul_of_pos_right _ hpow
    exact (Nat.succ_le_succ ((Nat.div_le_self ..).trans (htie a))).trans
      (h1.trans ((Nat.le_add_right ..).trans ((le_max_right ..).trans hU)))

end Refresh

/-! ### Soundness -/

namespace NativeOwnerSchedule.SelectedBlocks

open BlockTables PlacementTable.NativeBlock Geometry SixPartyLayout

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] {B : BlockTables K D}
  {valid : B.Valid} {r : ℕ} (e : D ≃ Fin (Fintype.card D)) (orders : StageOrders) {m : ℕ}
  {scalar : Fin m → K} (label : K → ℕ)

section Block

variable {k n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (k + 1))}
  {A : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r k)}
  {F : Level (B.outputBases k (B.nextBases n)) (2 ^ B.degrees.headD B.port) r}
  {block : BlockVertexHistory B.graph valid.portOrder valid.loopless B.slots B.degrees L A}
  {rest : VertexIteration B r k A F} {input : L.Network K} {mid : A.Network K}
  {output : F.Network K} {tape : B.IterationTape r (k + 1) n}
  (choice : B.BlockSelection valid block input mid) (words : choice.words B = tape.1)
  (shrinking : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input
    choice.middle choice.tape)
  (later : SelectedBlocks valid r rest mid output tape.2)
  (u : NumberedPosition (B.nextBases n) (B.inputLanes r k)) (qMap : B.HaloQuantity r (k + 1) n → ℕ)
  {bound Wmax WordMax : ℕ} {halo : List Bool} {prog : List CompactReg}

local notation "selCons" => SelectedBlocks.cons choice words shrinking later
local notation "region" =>
  Prod.fst (Equiv.symm (Numbering.nodes (RefreshNumbering.output block.middle B.graph
    valid.portOrder valid.loopless B.slots)) u)

/-- The registers of the refresh keys of the first block at `u` hold the old widths and the
payload of the template of the region, and the refresh leaf at `u` is within the cap `hrecv`. -/
private theorem refreshKeys_holds
    (hreg : ∀ q ∈ refreshKeys e block u,
      RegHolds bound halo prog (qMap q) (SelectedBlocks.value e selCons q))
    (hwidth : ∀ s a, .width 0 s a ∈ refreshKeys e block u → shrinking.widthAt s a ≤ Wmax)
    (hword : ∀ w, .word w ∈ refreshKeys e block u →
      SelectedBlocks.value e selCons (.word w) ≤ WordMax)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax) ≤ bound) :
    (∀ a ∈ incidentArcs block.middle {region}, RegHolds bound halo prog
      (qMap (.width 0 B.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a)))
      (choice.middle.width a)) ∧
    (∀ p d, RegHolds bound halo prog
      (qMap (.word (.inl (refreshWord B e (B.inputLanes r k) n region p d))))
      ((choice.term.template region).payload (p, d))) ∧
    hiddenWidth block.middle choice.middle B.graph valid.portOrder valid.loopless B.slots u ≤
      bound ∧
    (∀ a, WireEnergyGrid.direction ((plan block.middle choice.middle).blockWidth region a)
      (Finset.univ.sup ((plan block.middle choice.middle).blockWidth region)) B.resolution
      B.power ≤ bound) ∧
    ∑ s, levelRecWidth (block.middle.refresh B.graph valid.portOrder valid.loopless B.slots) u
      (fun a => (plan block.middle choice.middle).slotWidth choice.term.width
        ((RefreshNumbering.output block.middle B.graph valid.portOrder valid.loopless
          B.slots).edges.symm a)) s ≤ bound := by
  obtain ⟨memW, memR⟩ := (forall_refreshKeys e (P := (· ∈ refreshKeys e block u))).mp fun _ => id
  have hval (a) := (shrinking.widthAt_length _).trans (widthNum_arcNumber choice.middle a)
  have hpay (p d) := (value_refreshWord e choice words shrinking later (region) p d).trans
    (choice.indexed.payload_eq _ _)
  exact ⟨fun a ha => ⟨(hreg _ (memW a ha)).1, (hreg _ (memW a ha)).2.trans (hval a)⟩,
    fun p d => ⟨(hreg _ (memR p d)).1, (hreg _ (memR p d)).2.trans (hpay p d)⟩,
    refreshLeaf_bounded block.middle choice.middle choice.term choice.indexed u
      (Nat.pos_of_mul_pos_left valid.resolution_mul_power_pos)
      (fun a ha => (hval a).symm.trans_le (hwidth _ _ (memW a ha)))
      (fun p d => (value_refreshWord e choice words shrinking later (region) p d).symm.trans_le
        (hword _ (memR p d))) hrecv⟩

variable {input₀ : L.Network K} {mid₀ : A.Network K}
  (choice₀ : B.BlockSelection valid block input₀ mid₀)
  (shrinking₀ : SelectedShrinks B.grid B.port (B.inputLanes r k) block.shrinking input₀
    choice₀.middle choice₀.tape)

/-- **Soundness of `compileBlockLeaf`**, compiled from `choice₀` and `shrinking₀`, for the leaf
of the bundle of `choice` and `shrinking` at `u`. -/
private theorem compileBlockLeaf_sound
    (hinc : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {C : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A C) v p i,
      (((orders.shrink step v).inc p).symm i).val = Finite.equivFin (Incident p) i)
    (hrefresh : ∀ {n r : ℕ} (u : Fin (n * 2 ^ B.port) × BitString r),
      orders.refresh B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) u =
        ⟨_, (orders.refresh B.graph _ u).order, _, (Finite.equivFin _).symm, _,
          (Finite.equivFin _).symm, _, Finite.equivFin D⟩)
    (hlabel : ∀ i, label (scalar i) = i.val) (hg : choice.FollowsFixedGrid B)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r (k + 1)))) (ord : AddrOrder old)
    (bank₀ : (choice₀.prepared shrinking₀ old).ScalarBank u scalar)
    (bank : (choice.prepared shrinking old).ScalarBank u scalar) (q : List ℕ) {ℓ : LocalData}
    {prog' : List CompactReg}
    (hleaf : (choice.bundle orders shrinking old ord u bank).data.leafAt q = some ℓ)
    (hpref : (compileBlockLeaf e orders scalar shrinking₀ old ord u qMap q prog).2 <+: prog')
    (hreg : ∀ q' ∈ blockKeys e orders scalar shrinking old ord u q,
      RegHolds bound halo prog (qMap q') (SelectedBlocks.value e selCons q'))
    (hwidth : ∀ s a, .width 0 s a ∈ blockKeys e orders scalar shrinking old ord u q →
      shrinking.widthAt s a ≤ Wmax)
    (hword : ∀ w, .word w ∈ blockKeys e orders scalar shrinking old ord u q →
      SelectedBlocks.value e selCons (.word w) ≤ WordMax)
    (hout : ∀ i ∈ (B.degrees ++ [B.port]).tail,
      (2 ^ i + 2 ^ i) * ((Wmax + 1) * B.grid.power + WordMax) ≤ bound)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax) ≤ bound) :
    ((compileBlockLeaf e orders scalar shrinking₀ old ord u qMap q prog).1.materialize
        (numberedCatalog label B) bound (runCompactRegs bound halo prog')).Yields ℓ.recipe := by
  obtain ⟨hid, hbound⟩ :=
    caps_of_recv (Nat.pos_of_mul_pos_left valid.resolution_mul_power_pos) hrecv
  cases block with | mk middle shrink restored =>
  cases restored
  unfold BlockSelection.bundle at hleaf
  dsimp only at hleaf
  obtain ⟨bk, hleaf⟩ := (Recipe.Bundle.ofHEq_spec (eq_of_heq choice.output).symm
    (BlockSelection.prepared_heq choice shrinking old) _ _).imp fun _ hd => hd.1 ▸ hleaf
  rcases q with _ | ⟨_ | j, q⟩
  · cases hleaf
  · obtain rfl := Recipe.Bundle.leafAt_rekey_leaf hleaf trivial
    obtain ⟨dir, hdir, fg⟩ := hg
    obtain ⟨hmid, hpay, hhid, hdirB, hrecvB⟩ := refreshKeys_holds e choice words shrinking later
      u qMap hreg hwidth hword hrecv
    simp only [compileBlockLeaf] at hpref ⊢
    rw [hrefresh (n := beforeRefresh B.degrees n) u] at hpref ⊢
    exact compileRefreshLeafAt_sound label B middle choice.middle valid.portOrder valid.loopless
      u choice.term B.slot₀ _ _ (fun y _ => bk.upper.unrekey.number_val_of_index label hlabel () y)
      (dir _) (hdir _) (choice.indexed.copies_eq _) (choice.indexed.header_eq _) (fg.anchor _)
      (fg.base _) (fg.table_eq _) _ _ hpref hmid hpay hhid (fun a => (hdir _ a).symm ▸ hdirB a)
      hrecvB
  · obtain ⟨y, -, hleaf⟩ := Recipe.Bundle.owner_of_leafAt_append hleaf
    obtain rfl : y = ⟨_, Equiv.apply_symm_apply _ u⟩ :=
      Subtype.ext ((Equiv.eq_symm_apply _).mpr y.property)
    obtain ⟨bk₀⟩ := nonempty_scalarBank_of_heq (eq_of_heq choice₀.output).symm
      (BlockSelection.prepared_heq choice₀ shrinking₀ old) bank₀
    have hk (q') (h : q' ∈ shrinking.keysAt orders scalar old ord _ q) :
        shrinkQuantity B q' ∈ blockKeys e orders scalar shrinking old ord u ((j + 1) :: q) :=
      List.mem_map_of_mem h
    exact SelectedShrinks.compileLeafAt_sound B orders label hinc hlabel shrinking₀ shrinking
      old ord _ (bk₀.lower _) (bk.lower _) (qMap ∘ shrinkQuantity B) q hleaf hpref
      (fun q' h => value_shrinkQuantity e choice words shrinking later q' ▸ hreg _ (hk q' h))
      (fun s a h => hwidth s a (hk (.inl (s, a)) h))
      (fun i c h => (value_shrinkQuantity e choice words shrinking later
        (.inr (i, c))).symm.trans_le (hword _ (hk (.inr (i, c)) h))) hid hout hbound

end Block

/-- **Soundness of `compileLeafAt`.** Let `sel` and `sel'` be selections of one iteration with
scalar banks `bank` and `bank'` at the terminal position `x`, every refresh of `sel'` following the
fixed grid (`hg'`), and let `ℓ` be the leaf at the path `p` of the bundle of `sel'` in `bank'`.
Suppose that the incident orders of the shrinking orders of `orders` are the orders
`Finite.equivFin` (`hinc`), that its refresh orders on the port graph of `B` have the incident, tie
and direction orders `Finite.equivFin` (`hrefresh`), that `label` numbers the scalar list
(`hlabel`), and that in the run of `prog` capped at `bound` the register `qMap q` of every quantity
`q` of the halo of `∅` and `{x}` (`VertexIteration.quantities`) holds its value in `sel'`, at most
`Wmax` for a width and at most `WordMax` for a word. Suppose that in an iteration without blocks
the half-wires of `x` have the same total width in the outputs of both selections, at most `bound`
(`hin`, `hinsum`), that `bound` is at least
`(2 ^ i + 2 ^ i) * ((Wmax + 1) * B.grid.power + WordMax)` for every `i` in
`(B.degrees ++ [B.port]).tail` (`hout`, the caps of the shrinking steps), and that it is at least
`(d + d) * max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax)` for the degree
`d = 2 ^ B.degrees.headD B.port` (`hrecv`, the cap of the refresh leaves and of the identity leaf
after the last block). Then in the run of every program `prog'` extending the compiled one, the
operation that `compileLeafAt` compiles from `sel` at `p`, materialized from
`numberedCatalog label B`, yields the recipe of `ℓ`. -/
theorem compileLeafAt_sound
    (hinc : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {C : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A C) v p i,
      (((orders.shrink step v).inc p).symm i).val = Finite.equivFin (Incident p) i)
    (hrefresh : ∀ {n r : ℕ} (u : Fin (n * 2 ^ B.port) × BitString r),
      orders.refresh B.graph (2 ^ B.degrees.headD B.port - (1 + Fintype.card D)) u =
        ⟨_, (orders.refresh B.graph _ u).order, _, (Finite.equivFin _).symm, _,
          (Finite.equivFin _).symm, _, Finite.equivFin D⟩)
    (hlabel : ∀ i, label (scalar i) = i.val) {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r t A F} {input input' : A.Network K}
    {output output' : F.Network K} {tape tape' : B.IterationTape r t n}
    (sel : SelectedBlocks valid r history input output tape)
    (sel' : SelectedBlocks valid r history input' output' tape') (hg' : sel'.AllFollowGrid)
    (old : RecordFamily (NumberedPosition n (B.inputLanes r t))) (ord : AddrOrder old)
    (x : NumberedPosition (B.outputBases t n) r)
    (bank : (sel.prepared old).ScalarBank x scalar)
    (bank' : (sel'.prepared old).ScalarBank x scalar)
    (qMap : B.HaloQuantity r t n → ℕ) (p : List ℕ) {ℓ : LocalData}
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hleaf : (sel'.bundle orders old ord x bank').data.leafAt p = some ℓ)
    (hpref : (sel.compileLeafAt e orders scalar old ord x qMap p prog).2 <+: prog')
    (hin : t = 0 →
      ∑ i, levelRecWidth F x output.width i = ∑ i, levelRecWidth F x output'.width i)
    (hinsum : t = 0 → ∑ i, levelRecWidth F x output'.width i ≤ bound)
    (hreg : ∀ q ∈ history.quantities e ∅ {x},
      RegHolds bound halo prog (qMap q) (sel'.value e q))
    (hwidth : ∀ b s a, .width b s a ∈ history.quantities e ∅ {x} → sel'.widthAt b s a ≤ Wmax)
    (hword : ∀ w, .word w ∈ history.quantities e ∅ {x} → sel'.value e (.word w) ≤ WordMax)
    (hout : ∀ i ∈ (B.degrees ++ [B.port]).tail,
      (2 ^ i + 2 ^ i) * ((Wmax + 1) * B.grid.power + WordMax) ≤ bound)
    (hrecv : (2 ^ B.degrees.headD B.port + 2 ^ B.degrees.headD B.port) *
      max (2 ^ B.port * Wmax) ((Wmax + 1) * B.power + WordMax) ≤ bound) :
    ((sel.compileLeafAt e orders scalar old ord x qMap p prog).1.materialize
        (numberedCatalog label B) bound (runCompactRegs bound halo prog')).Yields ℓ.recipe := by
  induction sel generalizing p with
  | @nil n A input tape =>
    cases sel' with | nil input' tape' =>
    rcases p with _ | ⟨_, _⟩
    · rcases Option.some.inj hleaf with rfl
      have hbd := (hin rfl).trans_le (hinsum rfl)
      exact hin rfl ▸ compileIdentityLeaf_sound _ (ord.count x) _ (levelRecWidth A x input.width)
        hpref (RegHolds.of_emitFinRegs _ _ (fun i _ _ => rfl) (fun i =>
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hbd)) hbd
    · cases hleaf
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with | @cons _ _ _ _ _ _ _ _ mid' _ _ choice' words' shrinking' later' =>
    rcases p with _ | ⟨_ | i, pq⟩
    · cases hleaf
    · cases k with
      | zero =>
        erw [compileLeafAt] at hpref ⊢
        cases later with | nil _ _ =>
        cases later' with | nil _ _ =>
        rcases pq with _ | ⟨_, _⟩
        · rcases Option.some.inj hleaf with rfl
          have hq (q) (h : q ∈ refreshKeys e block x) :
              q ∈ (VertexIteration.cons block (.nil _)).quantities e ∅ {x} :=
            VertexIteration.refreshKeys_mem_quantities h (Or.inl ⟨x, rfl, rfl⟩)
          obtain ⟨hmid, hpay, -, hdirB, hrecvB⟩ := refreshKeys_holds e choice' words' shrinking'
            (.nil _ _) x qMap (fun q h => hreg q (hq q h)) (fun s a h => hwidth 0 s a (hq _ h))
            (fun w h => hword w (hq _ h)) hrecv
          have hrcv := emitRefreshRecvRegs_sound block.middle choice'.middle B.graph
            valid.portOrder valid.loopless B.slots x choice'.term B.resolution B.power _ _ hmid
            (fun p d _ => hpay p d) (by rw [choice'.indexed.copies_eq, ← choice'.indexed.header_eq])
            hdirB hrecvB
          cases block with | mk middle shrink restored =>
          cases restored
          rw [eq_of_heq choice'.output]
          exact compileIdentityLeaf_sound _ _ _ _ hpref (fun s => hrcv.2.2.1 s) hrecvB
        · cases hleaf
      | succ k' =>
        erw [compileLeafAt] at hpref ⊢
        exact ih later' hg'.2 _ _ x bank.upper bank'.upper (qMap ∘ HaloQuantity.lift) pq hleaf
          hpref (fun h => absurd h (Nat.succ_ne_zero k')) (fun h => absurd h (Nat.succ_ne_zero k'))
          (fun q hq => by
            have h := hreg q.lift (VertexIteration.lift_mem_quantities_iff.mpr hq)
            cases q <;> exact h)
          (fun b s a h => hwidth (b + 1) s a
            ((VertexIteration.lift_mem_quantities_iff (q := .width b s a)).mpr h))
          (fun w h => hword (.inr w)
            ((VertexIteration.lift_mem_quantities_iff (q := .word w)).mpr h))
    · obtain ⟨w, rfl, hleaf'⟩ := Recipe.Bundle.owner_of_leafAt_append hleaf
      have hmatch := SelectedBlocks.bundle_match orders later later' (block.terminalRecords old)
        (block.addrOrder orders ord) x bank.upper bank'.upper
      erw [← hmatch.owners w, compileLeafAt_cons_owner e orders scalar old ord x qMap prog
        bank.upper w pq] at hpref ⊢
      have hq (q) (h : q ∈ blockKeys e orders scalar shrinking' old ord w.val pq) :=
        VertexIteration.blockKeys_mem_quantities (W := ∅)
          (show rest.place w.val ∈ ({x} : Set _) from w.property) h
      exact compileBlockLeaf_sound e orders label choice' words' shrinking' later' w.val qMap
        choice shrinking hinc hrefresh hlabel hg'.1 old ord (bank.lower w) (bank'.lower w) pq
        hleaf' hpref (fun q h => hreg q (hq q h)) (fun s a h => hwidth 0 s a (hq _ h))
        (fun w h => hword w (hq _ h)) hout hrecv

end NativeOwnerSchedule.SelectedBlocks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
