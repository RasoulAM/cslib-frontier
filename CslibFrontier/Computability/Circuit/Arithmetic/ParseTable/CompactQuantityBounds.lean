/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactDepartureWidths

/-!
# Bounded instructions of the halo program

The halo program `BlockTables.VertexIteration.compileQuantities` (`CompactHaloQuantities`) is a
list of `Recipe.CompactReg` instructions. The size of an encoded instruction is controlled by
`Recipe.CompactReg.Bounded M L B`: every structural natural in it (a register index, a position
or a parameter) is at most `M`, every list has length at most `L`, and every binary constant
`.const v` has bit length at most `B`. A binary constant is capped by `B` alone, not by `M`. This
file shows that the halo program is bounded by caps that depend on the tables, the number of
blocks, the public widths, the length of the program, the number of union halo bits and the bit
lengths of the input widths, but not on the later stage widths.

A word is read from its union halo positions; an input width is a binary constant, capped by `B`;
a later stage width reads the registers of its dependencies and uses constants of the tables as
parameters, capped by `M` (`ShrinkVertexHistory.emitStepWidth_bounded`,
`RefreshNumbering.emitRestoredArcWidth_bounded`). The constants of the tables are collected in
`qtyConstBound`, and the list lengths in `qtyListBound`.

The local decoder then appends the departure widths of a terminal position `x`
(`BlockTables.VertexIteration.appendDepartureWidths`, `CompactDepartureWidths`). With no blocks a
departure width is a width of the input network, a binary constant, capped by `B`; otherwise it is
the width after the refresh of the last block, which reads only registers of halo quantities of
`x`, the refresh's constants `T.resolution * T.power` and `T.power`, and lists of at most as many
registers as a refresh region has ties.

## Main definitions

* `qtyConstBound`: the bound on the constants of the tables read by a stage width.
* `qtyListBound`: the bound on the lengths of the register lists of a stage width.

## Main results

* `BlockTables.VertexIteration.compileQuantities_snd_lt_length`: every register of the halo
  program's map is in the program.
* `BlockTables.VertexIteration.emitPosWidth_bounded`: the instructions of a stage width are
  bounded when the registers of its dependencies are.
* `BlockTables.VertexIteration.compileQuantities_bounded`: the halo program is bounded.
* `BlockTables.VertexIteration.appendDepartureWidths_bounded`: appending the departure widths
  keeps a program bounded.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout
open PortRefresh.BundlePlan.NativeRegionAdmission (tieEnum)
open PlacementTable.NativeBlock BlockTables

/-! ### Bounds depending only on the tables -/

/-- The largest number of wires kept per supply (`keptCount`) by a shrinking step of the degree
exponents `js`. Step `s` has degree `2 ^ js[s]` and lands on degree `2 ^ js[s + 1]`, or on
`2 ^ port` after the last exponent. -/
private def maxStageKept (port : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js => max (Finset.univ.sup fun p : Bool × Supply => keptCount (2 ^ j) (2 ^ js.headD port)
      p.1 p.2) (maxStageKept port js)

private theorem keptCount_le_maxStageKept {port j : ℕ} :
    ∀ {js : List ℕ} {s : ℕ}, j ∈ js[s]? → ∀ first e,
      keptCount (2 ^ j) (2 ^ (js.drop (s + 1)).headD port) first e ≤ maxStageKept port js
  | [], _, h, _, _ => by simp at h
  | _ :: js, 0, h, first, e => by
    obtain rfl : _ = j := by simpa using h
    exact (Finset.le_sup (f := fun p : Bool × Supply => keptCount (2 ^ _) (2 ^ js.headD port)
      p.1 p.2) (Finset.mem_univ (first, e))).trans (le_max_left ..)
  | _ :: js, _ + 1, h, first, e =>
    (keptCount_le_maxStageKept (js := js) (by simpa using h) first e).trans (le_max_right ..)

/-- **The constants of a stage width.** The constants that the steps of `T` read: three times
`quarter (2 ^ j)` for a degree exponent `j`, the grid's `power * resolution` and `power`, the
refresh's `resolution * power` and `power`, and the number of wires kept per supply by a
shrinking step. -/
def qtyConstBound {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max (3 * maxStageDeg T.degrees)
    (max (max (T.grid.power * T.grid.resolution) T.grid.power)
      (max (max (T.resolution * T.power) T.power) (maxStageKept T.port T.degrees)))

/-- **The register lists of a stage width.** The lengths of the register lists that the steps of
`T` read: `quarter (2 ^ j)` for a degree exponent `j`, the `2 ^ T.port` old darts of a bundle and
the ties of a refresh region. -/
def qtyListBound {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  max (maxStageDeg T.degrees) (max (2 ^ T.port) (tieEnum (2 ^ T.port)).length)

section Grid

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The grid's `power * resolution` is at most `qtyConstBound T`. -/
theorem grid_power_mul_resolution_le_qtyConstBound :
    T.grid.power * T.grid.resolution ≤ qtyConstBound T := by
  unfold qtyConstBound
  omega

/-- The grid's `power` is at most `qtyConstBound T`. -/
theorem grid_power_le_qtyConstBound : T.grid.power ≤ qtyConstBound T := by
  unfold qtyConstBound
  omega

end Grid

section Refresh

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The refresh's `resolution * power` is at most `qtyConstBound T`. -/
theorem resolution_mul_power_le_qtyConstBound : T.resolution * T.power ≤ qtyConstBound T := by
  unfold qtyConstBound
  omega

/-- The refresh's `power` is at most `qtyConstBound T`. -/
theorem power_le_qtyConstBound : T.power ≤ qtyConstBound T := by
  unfold qtyConstBound
  omega

/-- The number of ties of a refresh region is at most `qtyListBound T`. -/
theorem length_tieEnum_le_qtyListBound : (tieEnum (2 ^ T.port)).length ≤ qtyListBound T := by
  unfold qtyListBound
  omega

end Refresh

/-- There are at least `n` refresh ties of `n` ports. -/
private theorem le_length_tieEnum (n : ℕ) : n ≤ (tieEnum n).length := by
  simpa [tieEnum] using (Nat.le_mul_self n).trans (Nat.le_mul_of_pos_left _ two_pos)

/-- A word of a tape of `k` blocks with public widths from `Wd` under growth `growth` has at most
`stageBits growth Wd + k * ⌈log₂ (growth + 1)⌉` bits. -/
private theorem BlockTables.length_wordBits_le {K D : Type} [Fintype D] (T : BlockTables K D)
    (growth : ℕ) {r : ℕ} :
    ∀ {k n Wd : ℕ} (q : T.IterationWord r k n),
      (T.wordBits growth Wd q).length ≤ stageBits growth Wd + k * Nat.clog 2 (growth + 1)
  | 0, _, _, q => (q : Empty).elim
  | _ + 1, _, _, .inl _ => List.length_ofFn.trans_le (Nat.le_add_right _ _)
  | k + 1, _, Wd, .inr q => (List.length_map _).trans_le <|
    (length_wordBits_le T growth q (Wd := growth * (Wd + 1))).trans <| by
      have := stageBits_next growth Wd
      rw [Nat.add_mul, Nat.one_mul]
      omega

namespace BlockTables

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-! ### Stage widths -/

/-- The instructions of a width at stage `(b + 1, 0)`, the output of a refresh, are bounded when
the registers of its dependencies are at most `M`, `prog.length ≤ M`, `T.resolution * T.power ≤ M`,
`T.power ≤ M` and the ties of a refresh region are at most `L'`. -/
private theorem VertexIteration.emitPosWidth_bounded_zero :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r k L F) (b a : ℕ) (qMap : T.HaloQuantity r k n → ℕ)
      (prog : List CompactReg) {M L' B : ℕ},
      (∀ g ∈ prog, g.Bounded M L' B) → (∀ p ∈ history.deps e (.width (b + 1) 0 a), qMap p ≤ M) →
      prog.length ≤ M → T.resolution * T.power ≤ M → T.power ≤ M →
      (tieEnum (2 ^ T.port)).length ≤ L' →
      ∀ g ∈ (history.emitPosWidth e (b + 1) 0 a qMap prog).2, g.Bounded M L' B
  | 0, _, _, _, .nil _, _, _, _, _, _, _, _, hp, _, _, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | k + 1, n, _, _, .cons (hn := hn) (nl := nl) block rest, b, a, qMap, prog, M, L', B, hp, hq,
      hlen, hres, hpow, hties => by
    change ∀ g ∈ (if b = 0 ∧ 0 = 0 then _ else
      emitPosWidth e rest b 0 a (fun q' => qMap q'.lift) prog).2, _
    split_ifs with hbs
    · obtain ⟨rfl, -⟩ := hbs
      simp only [VertexIteration.deps, and_self, ite_true, refreshDeps] at hq
      split
      · exact emitReg_bounded hp (Nat.zero_le _)
      · rename_i arc harc
        simp only [harc] at hq
        obtain ⟨widths, payload⟩ := (forall_refreshKeys e).mp hq
        exact RefreshNumbering.emitRestoredArcWidth_bounded block.middle T.graph hn nl T.slots
          T.resolution T.power arc _ _ prog hp widths (fun dir _ => payload _ dir)
          (max_le ((le_length_tieEnum _).trans hties) hties)
          (max_le hlen (max_le hres hpow))
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun h => hbs ⟨h, rfl⟩
      exact emitPosWidth_bounded_zero rest b a _ prog hp
        (fun p hp' => hq _ (lift_mem_deps e hbs hp')) hlen hres hpow hties

/-- **The instructions of a stage width are bounded.** Appending `emitPosWidth` to a program
`prog` of bounded instructions keeps it bounded, when the registers of the dependencies of the
width are at most `M`, `prog.length + 3 ≤ M`, `qtyConstBound T ≤ M` and `qtyListBound T ≤ L'`. -/
theorem VertexIteration.emitPosWidth_bounded :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
      {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r k L F) (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ)
      (prog : List CompactReg) {M L' B : ℕ},
      (∀ g ∈ prog, g.Bounded M L' B) → (∀ p ∈ history.deps e (.width b s a), qMap p ≤ M) →
      prog.length + 3 ≤ M → qtyConstBound T ≤ M → qtyListBound T ≤ L' →
      ∀ g ∈ (history.emitPosWidth e b s a qMap prog).2, g.Bounded M L' B
  | 0, _, _, _, .nil _, _, _, _, _, _, _, _, _, hp, _, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, _, _, _, _, hp, _, _, _, _ =>
    emitReg_bounded hp (Nat.zero_le _)
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, prog, _, _, _, hp, hq, hlen, hM, hL => by
    unfold qtyConstBound at hM
    unfold qtyListBound at hL
    refine ShrinkVertexHistory.emitStepWidth_bounded _ _ block.shrinking s a _ prog hp
      (fun p hp => hq _ (List.mem_map_of_mem hp)) fun j hj => ?_
    have := quarter_le_maxStageDeg (List.mem_of_getElem? hj)
    exact ⟨by omega, by omega,
      fun first _ e => (keptCount_le_maxStageKept hj first e).trans (by omega)⟩
  | _ + 1, _, _, _, .cons block rest, b + 1, 0, a, qMap, prog, _, _, _, hp, hq, hlen, hM, hL =>
    emitPosWidth_bounded_zero e (.cons block rest) b a qMap prog hp hq
      (Nat.le_of_add_right_le hlen) ((resolution_mul_power_le_qtyConstBound T).trans hM)
      ((power_le_qtyConstBound T).trans hM) ((length_tieEnum_le_qtyListBound T).trans hL)
  | k + 1, n, _, _, .cons block rest, b + 1, s + 1, a, qMap, prog, M, L', B, hp, hq, hlen, hM,
      hL => by
    change ∀ g ∈ (if b = 0 ∧ s + 1 = 0 then _ else
      emitPosWidth e rest b (s + 1) a (fun q' => qMap q'.lift) prog).2, _
    have hbs : ¬ (b = 0 ∧ s + 1 = 0) := fun h => Nat.succ_ne_zero s h.2
    rw [ite_eq_right hbs]
    exact emitPosWidth_bounded rest b (s + 1) a _ prog hp
      (fun p hp' => hq _ (lift_mem_deps e hbs hp')) hlen hM hL

/-! ### The halo program -/

section QuantityList

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
  (x : Fin (T.outputBases k n) × BitString r)

private theorem VertexIteration.compileQuantityList_snd_lt :
    ∀ (qs : List (T.HaloQuantity r k n)) (prog : List CompactReg)
      (qMap : T.HaloQuantity r k n → ℕ), (∀ q, qMap q < prog.length) →
      ∀ q, (history.compileQuantityList e N Wd x qs prog qMap).2 q <
        (history.compileQuantityList e N Wd x qs prog qMap).1.length
  | [], _, _, h => h
  | q :: qs, prog, qMap, h => by
    have hlt := history.emitQuantity_lt e N Wd x q qMap prog
    have hpref := history.emitQuantity_prefix e N Wd x q qMap prog
    refine compileQuantityList_snd_lt qs _ _ fun p => ?_
    split
    · exact hlt
    · exact (h p).trans_le hpref.length_le

/-- **The registers of the halo program are in the program.** Every halo quantity, listed or
not, is mapped to a register of `compileQuantities`. -/
theorem VertexIteration.compileQuantities_snd_lt_length (q : T.HaloQuantity r k n) :
    (history.compileQuantities e N Wd x).2 q < (history.compileQuantities e N Wd x).1.length :=
  history.compileQuantityList_snd_lt e N Wd x _ _ _ (fun _ => Nat.zero_lt_one) q

variable {M L' B : ℕ}
  (hN : ∀ a, .width 0 0 a ∈ history.quantities e ∅ {x} → (widthNum N a).size ≤ B)
  (hunion : unionLength e T.fieldGrowth L Wd x ≤ M) (hM : qtyConstBound T ≤ M)
  (hbits : stageBits T.fieldGrowth Wd + k * Nat.clog 2 (T.fieldGrowth + 1) ≤ L')
  (hL : qtyListBound T ≤ L')

include hN hunion hM hbits hL in
/-- Emitting listed quantities `qs` after a bounded program `prog` whose registers `qMap` are in
it keeps the program bounded, when the length of the final program plus `3` is at most `M`. -/
private theorem VertexIteration.compileQuantityList_bounded :
    ∀ (qs : List (T.HaloQuantity r k n)) (prog : List CompactReg)
      (qMap : T.HaloQuantity r k n → ℕ), (∀ q ∈ qs, q ∈ history.quantities e ∅ {x}) →
      (∀ q, qMap q < prog.length) → (∀ g ∈ prog, g.Bounded M L' B) →
      (history.compileQuantityList e N Wd x qs prog qMap).1.length + 3 ≤ M →
      ∀ g ∈ (history.compileQuantityList e N Wd x qs prog qMap).1, g.Bounded M L' B
  | [], _, _, _, _, hp, _ => hp
  | q :: qs, prog, qMap, hqs, hq, hp, hlen => by
    have hlt := history.emitQuantity_lt e N Wd x q qMap prog
    have hpref := history.emitQuantity_prefix e N Wd x q qMap prog
    have hrest : (history.emitQuantity e N Wd x q qMap prog).2.length + 3 ≤ M :=
      (Nat.add_le_add_right (history.compileQuantityList_prefix e N Wd x qs _ _).length_le
        3).trans hlen
    have hprog := hpref.length_le
    have hbd : ∀ g ∈ (history.emitQuantity e N Wd x q qMap prog).2, g.Bounded M L' B := by
      cases q with
      | word w =>
        refine emitReg_bounded hp ⟨(List.length_map _).trans_le
          ((T.length_wordBits_le T.fieldGrowth w).trans hbits), ?_⟩
        exact List.forall_mem_map.mpr fun p _ =>
          (unionIndex_le e T.fieldGrowth L Wd x p).trans hunion
      | width b s a =>
        by_cases hbs : b = 0 ∧ s = 0
        · obtain ⟨rfl, rfl⟩ := hbs
          exact emitReg_bounded hp (hN a (hqs _ List.mem_cons_self))
        · rw [history.emitQuantity_width_of_ne e N Wd x a hbs]
          exact history.emitPosWidth_bounded e b s a qMap prog hp
            (fun p _ => by have := hq p; omega) (by omega) hM hL
    refine compileQuantityList_bounded qs _ _ (fun q' h => hqs q' (List.mem_cons_of_mem q h))
      (fun p => ?_) hbd hlen
    split
    · exact hlt
    · exact (hq p).trans_le hprog

include hN hunion hM hbits hL in
/-- **The halo program is bounded.** The instructions of `compileQuantities` satisfy
`CompactReg.Bounded M L' B` when the length of the program plus `3` is at most `M`, the union
halo has at most `M` bits, `qtyConstBound T ≤ M`, the words have at most `L'` bits
(`stageBits T.fieldGrowth Wd + k * ⌈log₂ (T.fieldGrowth + 1)⌉ ≤ L'`), `qtyListBound T ≤ L'`, and
every listed input width has at most `B` bits. -/
theorem VertexIteration.compileQuantities_bounded
    (hlen : (history.compileQuantities e N Wd x).1.length + 3 ≤ M) :
    ∀ g ∈ (history.compileQuantities e N Wd x).1, g.Bounded M L' B :=
  history.compileQuantityList_bounded e N Wd x hN hunion hM hbits hL _ _ _ (fun _ h => h)
    (fun _ => Nat.zero_lt_one) (List.forall_mem_singleton.mpr (Nat.zero_le _)) hlen

end QuantityList

/-! ### The departure widths -/

section Departures

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  (history : VertexIteration T r k L F) (N : L.Network K)
  (x : Fin (T.outputBases k n) × BitString r) (qMap : T.HaloQuantity r k n → ℕ) {M L' B : ℕ}
  (hN : ∀ a, (N.width a).size ≤ B) (hq : ∀ q ∈ history.quantities e ∅ {x}, qMap q ≤ M)
  (hres : T.resolution * T.power ≤ M) (hpow : T.power ≤ M)
  (hties : (tieEnum (2 ^ T.port)).length ≤ L')

include hN hq hres hpow hties in
/-- Emitting the width of one departure arc after a bounded program `p` with `p.length ≤ M` keeps
it bounded. -/
private theorem VertexIteration.emitDepartureArc_bounded (d : Fin (2 ^ T.degrees.headD T.port))
    {p : List CompactReg} (hp : ∀ g ∈ p, g.Bounded M L' B) (hlen : p.length ≤ M) :
    ∀ g ∈ (history.emitDepartureArc e N x qMap d p).2, g.Bounded M L' B := by
  cases history with
  | nil => exact emitReg_bounded hp (hN _)
  | cons block rest =>
    exact emitPosWidth_bounded_zero e (.cons block rest) _ _ qMap p hp
      (fun q hq' => hq q (deps_departure_mem_quantities e (.cons block rest) x d hq')) hlen hres
      hpow hties

include hN hq hres hpow hties in
/-- Emitting the departure widths of the ports `ds` after a bounded program `p` keeps it bounded,
and every returned register is at most `M`, when the extended program has at most `M`
instructions. -/
private theorem VertexIteration.emitDepartureArcs_bounded :
    ∀ (ds : List (Fin (2 ^ T.degrees.headD T.port))) {p : List CompactReg},
      (∀ g ∈ p, g.Bounded M L' B) →
      (history.emitDepartureArcs e N x qMap ds p).1.length ≤ M →
      (∀ g ∈ (history.emitDepartureArcs e N x qMap ds p).1, g.Bounded M L' B) ∧
        ∀ i ∈ (history.emitDepartureArcs e N x qMap ds p).2, i ≤ M
  | [], _, hp, _ => ⟨hp, fun _ h => nomatch h⟩
  | d :: ds, p, hp, hlen => by
    rw [emitDepartureArcs_cons] at hlen ⊢
    dsimp only at hlen ⊢
    have first := (history.emitDepartureArc_prefix e N x qMap d p).length_le
    have valid := history.emitDepartureArc_lt e N x qMap d p
    have tail := (history.emitDepartureArcs_prefix e N x qMap ds
      (history.emitDepartureArc e N x qMap d p).2).length_le
    obtain ⟨bounded, small⟩ := emitDepartureArcs_bounded ds
      (history.emitDepartureArc_bounded e N x qMap hN hq hres hpow hties d hp (by omega)) hlen
    exact ⟨bounded, List.forall_mem_cons.mpr ⟨by omega, small⟩⟩

include hN hq hres hpow hties in
/-- **The departure widths are bounded.** Appending the departure widths of `x` to a program `prog`
of bounded instructions keeps it bounded, when the extended program has at most
`M + 2 ^ T.degrees.headD T.port` instructions (at most `M` before the copies of the departure
registers), the register `qMap q` of every halo quantity `q` of `x` is at most `M`, the refresh
constants `T.resolution * T.power` and `T.power` are at most `M`, the ties of a refresh region are
at most `L'`, and every width of `N` has at most `B` bits. -/
theorem VertexIteration.appendDepartureWidths_bounded {prog : List CompactReg}
    (hp : ∀ g ∈ prog, g.Bounded M L' B)
    (hlen : (history.appendDepartureWidths e N x qMap prog).length ≤
      M + 2 ^ T.degrees.headD T.port) :
    ∀ g ∈ history.appendDepartureWidths e N x qMap prog, g.Bounded M L' B := by
  obtain ⟨bounded, small⟩ := history.emitDepartureArcs_bounded e N x qMap hN hq hres hpow hties
    (List.finRange _) hp (by
      simpa only [appendDepartureWidths, List.length_append, List.length_map,
        length_emitDepartureArcs_snd, List.length_finRange, Nat.add_le_add_iff_right] using hlen)
  have hone : 1 ≤ L' := (Nat.one_le_two_pow.trans (le_length_tieEnum _)).trans hties
  exact List.forall_mem_append.mpr ⟨bounded, List.forall_mem_map.mpr fun i hi =>
    ⟨hone, List.forall_mem_singleton.mpr (small i hi)⟩⟩

end Departures

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
