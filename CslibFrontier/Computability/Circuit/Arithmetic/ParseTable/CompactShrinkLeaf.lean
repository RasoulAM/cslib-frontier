/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkPadRegs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHistoryHalo
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStageLeaves
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryRegs

/-!
# Compact shrinking leaf compiler

The local recipe of a shrinking stage at an output position `v`
(`BinaryLane.ShrinkVertexStep.shrinkStageData`) consists of a hidden width, the pieces of every
immediate record, one party map for every local map, and the old half-wires of every owner of
the fiber of `v`. A compact shrinking leaf describes this recipe by register indices and field
indices only, so that its size does not depend on the widths. This file compiles one such leaf:
it runs the five register emitters of `CompactShrinkHiddenRegs`, `CompactShrinkMapRegs` and
`CompactShrinkPadRegs` on input-arc width registers `inReg` and motif payload registers `payReg`,
and assembles a `Recipe.CompactOp.shrink` from the emitted registers, laid out by the orders of
a `BinaryLane.ShrinkVertexStep.ShrinkOrders`.

The A and B demand slices read the old half-wires in the canonical bundle order
`relativeBundleOrder`, so the compiler needs no network.

The compiler only appends to the program, and appends a number of registers fixed by the counts
of the orders. Its instructions and operation satisfy `Recipe.CompactReg.Bounded` and
`Recipe.CompactOp.Bounded` when the registers it reads, the orders and the grid fit under the
caps. `CompactShrinkLeafSound` proves that the operation materializes to the recipe of
`shrinkStageData`.

## Main definitions

* `BinaryLane.ShrinkVertexStep.shrinkRecPieces`: the compact pieces of one immediate record.
* `BinaryLane.ShrinkVertexStep.buildShrinkOp`: the compact shrinking operation, from the emitted
  registers.
* `BinaryLane.ShrinkVertexStep.shrinkLeafRegCount`: the number of registers the compiler
  appends.
* `BinaryLane.ShrinkVertexStep.compileShrinkLeaf`: the compiler of one shrinking leaf.

## Main results

* `BinaryLane.ShrinkVertexStep.reads_of_need`: the arcs and motifs the compiler reads are read at
  `v`.
* `BinaryLane.ShrinkVertexStep.compileShrinkLeaf_bounded`: the appended instructions and the
  operation are bounded by `(M, L)`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-! ### The compact operation -/

/-- The compact pieces of one immediate record at `v`: a received output half-wire, an old
half-wire of an owner, the old demand slice and padding of a local map (an A or B map reads a
balanced interval of its canonical old halves, a C or D map one old half-wire), the private word
of an absorbed supply, or the kept slots of a retained supply. The map-operation record has no
pieces. -/
@[expose] def shrinkRecPieces (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (O : step.ShrinkOrders v)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (fib : ShrinkFiberRegs O.ownerCount (2 ^ j))
    (priv : ShrinkPrivRegs O.privCount)
    (outR : ShrinkOutRegs out)
    (dirR : ShrinkMapDirRegs O.mapCount)
    (padR : ShrinkMapPadRegs O.mapCount) : step.Records v → List CompactPiece
  | .inl s => [.recv (outR.recvOff (finSumFinEquiv s)) (outR.outHalfW (finSumFinEquiv s))]
  | .inr (.inl (u, s)) =>
    let o := O.owners u
    let i := finSumFinEquiv s
    [.hid (fib.halfOff (finProdFinEquiv (o, i))) (inReg (step.ownerHalfArc v O.owners o i))]
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => []
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    let lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let k := O.mapOrder lm
    match hp : lm.party with
    | .a =>
      [.slice (List.ofFn fun i =>
          (O.order (step.abHalfKey v lm true (relativeBundleOrder step.geometry) hp i)).val)
        (dirR.abOff k) (dirR.demAb k), .zero (padR.pad k)]
    | .b =>
      [.slice (List.ofFn fun i =>
          (O.order (step.abHalfKey v lm false (relativeBundleOrder step.geometry) hp i)).val)
        (dirR.abOff k) (dirR.demAb k), .zero (padR.pad k)]
    | .c =>
      [.slice [(O.order (step.cdHalfKey v lm true hp)).val]
        fib.zeroR (inReg (step.motifArc lm.motif)), .zero (padR.pad k)]
    | .d =>
      [.slice [(O.order (step.cdHalfKey v lm false hp)).val]
        fib.zeroR (inReg (step.motifArc lm.motif)), .zero (padR.pad k)]
    | .m | .n => [.zero (padR.pad k)]
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    let lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    if absorbed : firstGroup e.val = step.layout then
      let idx := O.privOrder ⟨lm.fst, step.absorbedArgument v lm e absorbed⟩
      [.hid (priv.privOff idx) (priv.privW idx)]
    else
      let next := cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))
      let k := O.mapOrder lm
      [.slice (List.ofFn fun i : Fin (keptCount (2 ^ j) out step.layout e.val) =>
          (O.order (step.incidentSlotKey v
            (step.geometry.mapPiece next (step.outputNumbering.nodes.symm v) lm e i))).val)
        fib.zeroR (padR.supW k e.val)]
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    let idx := O.privOrder ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩
    [.hid (priv.privOff idx) (priv.privW idx)]

section BuildShrinkOp

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ)
  (fib : ShrinkFiberRegs O.ownerCount (2 ^ j)) (priv : ShrinkPrivRegs O.privCount)
  (outR : ShrinkOutRegs out) (dirR : ShrinkMapDirRegs O.mapCount)
  (padR : ShrinkMapPadRegs O.mapCount)

/-- The compact shrinking operation at `v` from the emitted register bundles: the hidden-width
register, the pieces of every immediate record in address order, the catalog key and fields of
every local map in map order, and the old half-wires of every owner. -/
@[expose] def buildShrinkOp : CompactOp :=
  let fieldSpecs := List.ofFn fun i : Fin O.count =>
    step.shrinkRecPieces v O inReg fib priv outR dirR padR (O.order.symm i)
  let maps := List.ofFn fun k : Fin O.mapCount =>
    let m := O.mapOrder.symm k
    CompactMapSpec.mk
      m.party.ctorIdx
      (dirR.cop k)
      [dirR.dirAb k, dirR.dirCd k]
      ((O.inc m.party).symm (anchor m.party)).val
      (List.ofFn fun i => (O.order (step.partyKey v m (.inr (.inr (.inl (O.inc m.party i)))))).val)
      (List.ofFn fun i => payReg m.motif (supplyOrder i))
      (O.order (step.partyKey v m (.inr (.inl ())))).val
  let oldOut := List.ofFn fun o : Fin O.ownerCount =>
    List.ofFn fun i : Fin (2 ^ j + 2 ^ j) =>
      CompactPiece.hid (fib.halfOff (finProdFinEquiv (o, i)))
        (inReg (step.ownerHalfArc v O.owners o i))
  .shrink ⟨priv.hiddenR, fieldSpecs, maps, oldOut⟩

/-- There are `6 * roleCount j` local maps at `v`: one for every party and every motif with the
site of that party at `v`. -/
theorem mapCount_eq : O.mapCount = 6 * roleCount j := by
  let e : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃
      (p : Party) × {m : step.geometry.Motif // step.geometry.roleSite step.layout m
        (SixPartyLayout.site step.layout p) = step.outputNumbering.nodes.symm v} :=
    { toFun := fun x => ⟨x.snd.val, x.fst.val.fst, by rw [x.snd.property]; exact x.fst.property⟩
      invFun := fun y =>
        ⟨⟨(y.snd.val, SixPartyLayout.site step.layout y.fst), y.snd.property⟩, y.fst, rfl⟩
      left_inv := fun x => Sigma.subtype_ext (Subtype.ext (Prod.ext rfl x.snd.property)) rfl
      right_inv := fun _ => rfl }
  have hc : Fintype.card Party = 6 := by decide
  rw [← Nat.card_eq_of_equiv_fin O.mapOrder, Nat.card_congr e, Nat.card_sigma]
  simp only [step.geometry.card_roleSite, Finset.sum_const, Finset.card_univ, hc, smul_eq_mul]

/-- A half-wire of an owner of the fiber of `v` has an end at `v`, so its width is read at `v`. -/
private theorem needDart_ownerHalfArc {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    step.NeedDart ∅ {v} (step.inputNumbering.edges (step.ownerHalfArc v owners o i)) := by
  refine .inl ⟨v, Set.mem_singleton_self v, ?_⟩
  have hrel := (step.ownerAt v owners o).property
  rw [ownerHalfArc, Equiv.apply_symm_apply]
  cases finSumFinEquiv.symm i with
  | inl s => exact .inl (by rwa [← Geometry.relocate_oldPosition])
  | inr s => exact .inr (by rwa [Equiv.apply_symm_apply, ← Geometry.relocate_oldPosition])

/-- What holds of the darts and motifs read at `v` (`NeedDart ∅ {v}` and `NeedMotif ∅ {v}`) holds
of what the compiler reads: the AB and CD arcs and the payloads of every motif with a site at `v`,
and the half-wire arcs of every owner of the fiber of `v`. -/
theorem reads_of_need {P : Arc n (2 ^ j) (shrinkBits j r) → Prop}
    {Q : step.geometry.Motif → Supply → Prop} {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (hin : ∀ a, step.NeedDart ∅ {v} (step.inputNumbering.edges a) → P a)
    (hpay : ∀ m, step.NeedMotif ∅ {v} m → ∀ e, Q m e) :
    (∀ m, (∃ s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm v) →
      (∀ i, P (step.motifAbArc m i)) ∧ P (step.motifArc m) ∧ ∀ e, Q m e) ∧
    ∀ o i, P (step.ownerHalfArc v owners o i) := by
  refine ⟨fun m ⟨s, h⟩ => ?_, fun o i => hin _ (step.needDart_ownerHalfArc v owners o i)⟩
  have hm : step.NeedMotif ∅ {v} m := .inl ⟨v, Set.mem_singleton_self v, s, h⟩
  exact ⟨fun i => hin _ (.inr ⟨m, hm, step.demandDart_motifAbArc m i⟩),
    hin _ (.inr ⟨m, hm, step.demandDart_motifArc m⟩), hpay m hm⟩

/-- Every list length the compiler bounds is at most the number `O.count` of immediate records. -/
private theorem lengths_le_count :
    max (2 ^ j + 2 ^ j) (O.ownerCount + (2 ^ j + 2 ^ j) - 2) ≤ O.count ∧ O.privCount ≤ O.count ∧
      out + out - 1 ≤ O.count ∧ 3 * quarter (2 ^ j) ≤ O.count ∧ O.mapCount ≤ O.count ∧
      (∀ e, keptCount (2 ^ j) out step.layout e ≤ O.count) ∧ 8 ≤ O.count := by
  obtain ⟨hoc, hpc, hmc, -, hcnt⟩ := step.shrinkOrders_bounds v O
  have hq := two_le_quarter j
  have hF : 1 ≤ fiberCount j := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hqR : 3 * quarter (2 ^ j) ≤ roleCount j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hFd : fiberCount j + (2 ^ j + 2 ^ j) ≤ fiberCount j * (2 ^ j + 2 ^ j) + 1 := by
    have := Nat.one_le_two_pow (n := j)
    nlinarith
  have hD := Nat.le_mul_of_pos_left (2 ^ j + 2 ^ j) hF
  have hFF : fiberCount j * (2 * 2 ^ j) = fiberCount j * (2 ^ j + 2 ^ j) := by ring
  have hc : O.count = 2 * out + fiberCount j * (2 * 2 ^ j) + roleCount j * 32 := hcnt
  rw [hc, hoc]
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    fun e => (keptCount_le_out out step.layout e).trans (by omega), by omega⟩

/-- `buildShrinkOp` is bounded when the registers it names and its field indices are. -/
private theorem buildShrinkOp_bounded {M L : ℕ}
    (hhalf : ∀ o i, inReg (step.ownerHalfArc v O.owners o i) ≤ M)
    (hcd : ∀ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
      inReg (step.motifArc m.motif) ≤ M)
    (hpay : ∀ m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v),
      ∀ e, payReg m.motif e ≤ M)
    (hhalfOff : ∀ oi, fib.halfOff oi ≤ M) (hzero : fib.zeroR ≤ M)
    (hprivW : ∀ i, priv.privW i ≤ M) (hprivOff : ∀ i, priv.privOff i ≤ M) (hhidR : priv.hiddenR ≤ M)
    (houtHalfW : ∀ s, outR.outHalfW s ≤ M) (hrecvOff : ∀ s, outR.recvOff s ≤ M)
    (hdemAb : ∀ k, dirR.demAb k ≤ M) (hcop : ∀ k, dirR.cop k ≤ M)
    (hdirAb : ∀ k, dirR.dirAb k ≤ M) (hdirCd : ∀ k, dirR.dirCd k ≤ M)
    (habOff : ∀ k, dirR.abOff k ≤ M)
    (hpad : ∀ k, padR.pad k ≤ M) (hsupW : ∀ k e, padR.supW k e ≤ M)
    (hL_cnt : O.count ≤ L) (hL_own : O.ownerCount ≤ L) (hL_map : O.mapCount ≤ L)
    (hL_deg : 2 ^ j + 2 ^ j ≤ L) (hL_q : quarter (2 ^ j) ≤ L)
    (hL_kept : ∀ e, keptCount (2 ^ j) out step.layout e ≤ L) (hL_8 : 8 ≤ L)
    (hM_cnt : O.count ≤ M + 1) (hM_7 : 7 ≤ M) :
    (step.buildShrinkOp v O inReg payReg fib priv outR dirR padR).Bounded M L := by
  unfold buildShrinkOp
  dsimp only [CompactOp.Bounded, CompactStageSpec.Bounded, CompactMapSpec.Bounded,
    CompactPiece.Bounded]
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  have hidx (i : Fin O.count) : i.val ≤ M := Nat.le_of_lt_succ (i.isLt.trans_le hM_cnt)
  have hctor (p : Party) : p.ctorIdx ≤ 5 := by cases p <;> decide
  simp only [List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hhidR, hL_cnt, ?_, hL_map, ?_, hL_own, ?_⟩
  · intro i
    rcases O.order.symm i with s | ⟨u, s⟩ | ⟨⟨p, m, tag⟩, owner⟩
    · simp [shrinkRecPieces, h1, hrecvOff, houtHalfW]
    · simp [shrinkRecPieces, h1, hhalfOff, hhalf]
    · rcases tag with ⟨⟩ | ⟨⟩ | e | e
      · simp [shrinkRecPieces]
      · dsimp only [shrinkRecPieces, Geometry.LocalMap.party]
        cases p <;> simp [h1, h2, hidx, hL_q, habOff, hdemAb, hzero, hcd, hpad]
      · by_cases ha : firstGroup e.val = step.layout <;>
          simp [shrinkRecPieces, ha, h1, hidx, hL_kept, hprivOff, hprivW, hzero, hsupW]
      · simp [shrinkRecPieces, h1, hprivOff, hprivW]
  · intro k
    have hinc := (step.shrinkOrders_bounds v O).2.2.2.1 (O.mapOrder.symm k).party
    refine ⟨(hctor _).trans (by omega), hcop k, by simp [h2], by simp [hdirAb, hdirCd],
      Nat.le_of_lt_succ ((Fin.isLt _).trans_le (by omega)), by omega, fun _ => hidx _,
      by omega, fun _ => hpay _ _, hidx _⟩
  · exact fun _ => ⟨hL_deg, fun _ => ⟨hhalfOff _, hhalf _ _⟩⟩

end BuildShrinkOp

/-! ### The leaf compiler -/

/-- The number of registers `compileShrinkLeaf` appends, for `oc` owners, `pc` private words and
`mc` local maps. -/
@[expose] def shrinkLeafRegCount (oc pc mc j out : ℕ) : ℕ :=
  shrinkFiberRegCount oc j + shrinkPrivRegCount pc + shrinkOutRegCount out +
    shrinkMapDirRegCount mc j + shrinkMapPadRegCount mc

section CompileShrinkLeaf

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (O : step.ShrinkOrders v) (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg)

/-- `compileShrinkLeaf` appends more registers than there are immediate records. -/
private theorem count_le_regCount :
    O.count ≤ shrinkLeafRegCount O.ownerCount O.privCount O.mapCount j out := by
  obtain ⟨hoc, -, -, -, hc⟩ := step.shrinkOrders_bounds v O
  have hc' : O.count = 2 * out + fiberCount j * (2 * 2 ^ j) + roleCount j * 32 := hc
  have hFF : fiberCount j * (2 * 2 ^ j) = fiberCount j * (2 ^ j + 2 ^ j) := by ring
  unfold shrinkLeafRegCount shrinkFiberRegCount shrinkOutRegCount shrinkMapPadRegCount
  rw [hoc, step.mapCount_eq v O]
  omega

/-- Compile the shrinking leaf at `v` for a grid of resolution `res` and power `power`: append
the fiber, private, output, map-direction and map-padding registers to `prog`, reading the
input-arc widths from the registers `inReg` and the motif payloads from the registers `payReg`,
and build the compact operation from them. -/
@[expose] def compileShrinkLeaf : CompactOp × List CompactReg :=
  let fib := step.emitShrinkFiberRegs v O.owners inReg prog
  let priv := step.emitShrinkPrivRegs res power v O.privOrder inReg payReg fib.fiberW fib.prog
  let outR := step.emitShrinkOutRegs res power v inReg payReg priv.prog
  let dirR := step.emitShrinkMapDirRegs res power (fun k => (O.mapOrder.symm k).motif) inReg
    outR.prog
  let padR := step.emitShrinkMapPadRegs power (fun k => (O.mapOrder.symm k).motif)
    (fun k => (O.mapOrder.symm k).party) inReg payReg fib.zeroR dirR dirR.prog
  (step.buildShrinkOp v O inReg payReg fib priv outR dirR padR, padR.prog)

/-- `compileShrinkLeaf` only appends to the program. -/
theorem compileShrinkLeaf_prefix :
    prog <+: (step.compileShrinkLeaf res power v O inReg payReg prog).2 :=
  ((((step.emitShrinkFiberRegs_prefix ..).trans (step.emitShrinkPrivRegs_prefix ..)).trans
    (step.emitShrinkOutRegs_prefix ..)).trans (step.emitShrinkMapDirRegs_prefix ..)).trans
    (step.emitShrinkMapPadRegs_prefix ..)

/-- `compileShrinkLeaf` appends `shrinkLeafRegCount` registers. -/
theorem compileShrinkLeaf_length :
    (step.compileShrinkLeaf res power v O inReg payReg prog).2.length =
      prog.length + shrinkLeafRegCount O.ownerCount O.privCount O.mapCount j out := by
  unfold compileShrinkLeaf shrinkLeafRegCount; dsimp only
  rw [step.emitShrinkMapPadRegs_length, step.emitShrinkMapDirRegs_length,
    step.emitShrinkOutRegs_length, step.emitShrinkPrivRegs_length, step.emitShrinkFiberRegs_length]
  ring

/-- The instructions appended by `compileShrinkLeaf` satisfy `CompactReg.Bounded M L B_bits`, and
its operation satisfies `CompactOp.Bounded M L`, if the instructions of `prog` do, the registers
of the input arcs read at `v` (`NeedDart ∅ {v}`) and the payload registers of the motifs read at
`v` (`NeedMotif ∅ {v}`) are at most `M`, the final program length, `power * res` and `power` are
at most `M`, and the number `O.count` of immediate records is at most `L`. The field indices are
below `O.count`, which is at most the final program length. -/
theorem compileShrinkLeaf_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, step.NeedDart ∅ {v} (step.inputNumbering.edges a) → inReg a ≤ M)
    (hpay : ∀ m, step.NeedMotif ∅ {v} m → ∀ e, payReg m e ≤ M)
    (hL : O.count ≤ L)
    (hM_prog : prog.length + shrinkLeafRegCount O.ownerCount O.privCount O.mapCount j out ≤ M)
    (hM_pr : power * res ≤ M) (hM_p : power ≤ M) :
    (∀ g ∈ (step.compileShrinkLeaf res power v O inReg payReg prog).2, g.Bounded M L B_bits) ∧
      (step.compileShrinkLeaf res power v O inReg payReg prog).1.Bounded M L := by
  obtain ⟨hread, hhalf⟩ := step.reads_of_need v O.owners hin hpay
  obtain ⟨hL_fib, hL_priv, hL_out, hL_q, hL_map, hL_kept, hL_8⟩ := step.lengths_le_count v O
  unfold compileShrinkLeaf; extract_lets fib priv outR dirR padR
  have finalLength : padR.prog.length ≤ M :=
    (step.compileShrinkLeaf_length res power v O inReg payReg prog).trans_le hM_prog
  have padCap : dirR.prog.length + shrinkMapPadRegCount O.mapCount ≤ M :=
    (step.emitShrinkMapPadRegs_length ..).symm.trans_le finalLength
  have dirCap : outR.prog.length + shrinkMapDirRegCount O.mapCount j ≤ M :=
    (step.emitShrinkMapDirRegs_length ..).symm.trans_le (Nat.le_of_add_right_le padCap)
  have outCap : priv.prog.length + shrinkOutRegCount out ≤ M :=
    (step.emitShrinkOutRegs_length ..).symm.trans_le (Nat.le_of_add_right_le dirCap)
  have privCap : fib.prog.length + shrinkPrivRegCount O.privCount ≤ M :=
    (step.emitShrinkPrivRegs_length ..).symm.trans_le (Nat.le_of_add_right_le outCap)
  have fibCap : prog.length + shrinkFiberRegCount O.ownerCount j ≤ M :=
    (step.emitShrinkFiberRegs_length ..).symm.trans_le (Nat.le_of_add_right_le privCap)
  have quarterLen : quarter (2 ^ j) ≤ L := by omega
  have hcnt : O.count ≤ M :=
    (step.count_le_regCount v O).trans ((Nat.le_add_left _ _).trans hM_prog)
  have grid := max_le hM_pr hM_p
  have hmap (k : Fin O.mapCount) := hread _ ⟨_, (O.mapOrder.symm k).roleSite_eq⟩
  have hpriv (i : Fin O.privCount) := hread _ ⟨_, (O.privOrder.symm i).1.property⟩
  obtain ⟨fibRegs, fiberW, halfOff, zero⟩ :=
    step.emitShrinkFiberRegs_bounded v O.owners inReg prog hp hhalf (hL_fib.trans hL) fibCap
  obtain ⟨privRegs, privW, privOff, hidden⟩ :=
    step.emitShrinkPrivRegs_bounded res power v O.privOrder inReg payReg fib.fiberW
      fib.prog fibRegs (fun i => (hpriv i).1) (fun i => (hpriv i).2.1) (fun i => (hpriv i).2.2 _)
      fiberW (max_le quarterLen (hL_priv.trans hL)) (max_le privCap (max_le (by omega) grid))
  obtain ⟨outRegs, outHalfW, recvOff⟩ :=
    step.emitShrinkOutRegs_bounded res power v inReg payReg priv.prog privRegs
      (fun s _ m _ hs => (hread m (step.exists_roleSite_of_halfArc v _ hs)).1)
      (fun s _ m _ hs => (hread m (step.exists_roleSite_of_halfArc v _ hs)).2.1)
      (fun s e m _ hs => (hread m (step.exists_roleSite_of_halfArc v _ hs)).2.2 e)
      (hL_out.trans hL) (max_le outCap grid)
  obtain ⟨dirRegs, demAb, copies, dirAb, dirCd, abOff⟩ :=
    step.emitShrinkMapDirRegs_bounded res power (fun k => (O.mapOrder.symm k).motif) inReg
      outR.prog outRegs (fun k => (hmap k).1) (fun k => (hmap k).2.1)
      ((Nat.sub_le _ _).trans (hL_q.trans hL)) (max_le dirCap grid)
  obtain ⟨padRegs, pad, supW⟩ :=
    step.emitShrinkMapPadRegs_bounded power (fun k => (O.mapOrder.symm k).motif)
      (fun k => (O.mapOrder.symm k).party) inReg payReg fib.zeroR dirR dirR.prog
      dirRegs (fun k => (hmap k).2.1) (fun k => (hmap k).2.2) zero demAb copies dirAb
      dirCd (max_le padCap hM_p)
  exact ⟨padRegs, step.buildShrinkOp_bounded v O inReg payReg fib priv outR dirR padR
    hhalf (fun m => (hread _ ⟨_, m.roleSite_eq⟩).2.1) (fun m => (hread _ ⟨_, m.roleSite_eq⟩).2.2)
    halfOff zero privW privOff hidden outHalfW recvOff demAb copies dirAb dirCd abOff pad supW
    hL (by have := Nat.one_le_two_pow (n := j); omega) (hL_map.trans hL)
    ((le_of_max_le_left hL_fib).trans hL) quarterLen
    (fun e => (hL_kept e).trans hL) (hL_8.trans hL) (by omega) (by omega)⟩

end CompileShrinkLeaf

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
