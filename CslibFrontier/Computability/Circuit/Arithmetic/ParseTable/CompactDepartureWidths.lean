/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactHaloQuantities

/-!
# Compact registers for the departure widths of a terminal position

A terminal position `x` of a selected iteration (`NativeOwnerSchedule.SelectedBlocks`) has one
departure arc `((x.1, d), x.2)` for each port `d` of the output level. After the program that
holds the halo quantities of `x` (`BlockTables.VertexIteration.compileQuantities`), the local
decoder appends the widths of these arcs, one port after the other, as the last registers of the
program. The width of a departure is the width of its arc at the last stage: the constant width
of the input arc for an iteration of no blocks, and otherwise
`BlockTables.VertexIteration.emitPosWidth`, which reads only the registers of halo quantities of
`x`.

## Main definitions

* `BlockTables.VertexIteration.emitDepartureArc`: the registers of one departure width.
* `BlockTables.VertexIteration.appendDepartureWidths`: append the departure widths of `x` as the
  last registers of a program.

## Main results

* `BlockTables.VertexIteration.runCompactRegs_appendDepartureWidths`: if the register of every
  halo quantity of `x` holds its value and the departure widths of `x` are at most the register
  cap, the last registers of the extended program hold them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe
open NativeOwnerSchedule PlacementTable.NativeBlock

namespace BlockTables

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-! ### Emitting the departure widths -/

/-- Emit the width of the departure arc `((x.1, d), x.2)` of a terminal position `x`: for an
iteration of no blocks, the constant width of that arc in the input network `N`; otherwise the
width at the last stage, by `emitPosWidth`, reading the register of each halo quantity from
`qMap`. -/
@[expose] noncomputable def VertexIteration.emitDepartureArc :
    {k n : ℕ} → {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} →
    (history : VertexIteration T r k L F) → (N : L.Network K) →
    (x : Fin (T.outputBases k n) × BitString r) → (qMap : T.HaloQuantity r k n → ℕ) →
    (d : Fin (2 ^ T.degrees.headD T.port)) → List CompactReg → ℕ × List CompactReg
  | 0, _, _, _, .nil _, N, x, _, d, prog => emitReg prog (.const (N.width ((x.1, d), x.2)))
  | k + 1, _, _, _, .cons block rest, _, x, qMap, d, prog =>
    (VertexIteration.cons block rest).emitPosWidth e (k + 1) 0
      (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2)) qMap prog

section Departures

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  (history : VertexIteration T r k L F) (N : L.Network K)
  (x : Fin (T.outputBases k n) × BitString r) (qMap : T.HaloQuantity r k n → ℕ)

private theorem VertexIteration.emitDepartureArc_spec (d : Fin (2 ^ T.degrees.headD T.port))
    (prog : List CompactReg) :
    let out := history.emitDepartureArc e N x qMap d prog
    prog <+: out.2 ∧ out.1 < out.2.length ∧ out.2.length ≤ prog.length + 5 := by
  cases history with
  | nil => exact ⟨emitReg_prefix .., emitReg_lt .., by simp [emitDepartureArc, emitReg]⟩
  | cons => exact ⟨emitPosWidth_prefix .., emitPosWidth_lt .., emitPosWidth_length_le ..⟩

/-- `emitDepartureArc` only appends to the program. -/
theorem VertexIteration.emitDepartureArc_prefix (d : Fin (2 ^ T.degrees.headD T.port))
    (prog : List CompactReg) : prog <+: (history.emitDepartureArc e N x qMap d prog).2 :=
  (history.emitDepartureArc_spec e N x qMap d prog).1

/-- The register returned by `emitDepartureArc` is in bounds. -/
theorem VertexIteration.emitDepartureArc_lt (d : Fin (2 ^ T.degrees.headD T.port))
    (prog : List CompactReg) :
    (history.emitDepartureArc e N x qMap d prog).1 <
      (history.emitDepartureArc e N x qMap d prog).2.length :=
  (history.emitDepartureArc_spec e N x qMap d prog).2.1

/-- Emit the departure widths of the ports `ds` in order, returning the extended program and the
register of each width. -/
@[expose] noncomputable def VertexIteration.emitDepartureArcs
    (ds : List (Fin (2 ^ T.degrees.headD T.port))) (prog : List CompactReg) :
    List CompactReg × List ℕ :=
  ds.foldl (fun acc d =>
    let out := history.emitDepartureArc e N x qMap d acc.1
    (out.2, acc.2 ++ [out.1])) (prog, [])

/-- `emitDepartureArcs` emits the first port, then the other ports from the extended
program. -/
theorem VertexIteration.emitDepartureArcs_cons (d : Fin (2 ^ T.degrees.headD T.port))
    (ds : List (Fin (2 ^ T.degrees.headD T.port))) (prog : List CompactReg) :
    history.emitDepartureArcs e N x qMap (d :: ds) prog =
      let head := history.emitDepartureArc e N x qMap d prog
      let tail := history.emitDepartureArcs e N x qMap ds head.2
      (tail.1, head.1 :: tail.2) := by
  let head := history.emitDepartureArc e N x qMap d prog
  dsimp only [emitDepartureArcs, List.foldl_cons]
  exact List.foldl_hom (fun a : List CompactReg × List ℕ => (a.1, head.1 :: a.2))
    (init := (head.2, [])) (fun _ _ => rfl)

/-- `emitDepartureArcs` returns one register per port. -/
theorem VertexIteration.length_emitDepartureArcs_snd :
    ∀ (ds : List (Fin (2 ^ T.degrees.headD T.port))) (prog : List CompactReg),
      (history.emitDepartureArcs e N x qMap ds prog).2.length = ds.length
  | [], _ => rfl
  | d :: ds, prog => by
    rw [emitDepartureArcs_cons, List.length_cons]
    exact congrArg Nat.succ (length_emitDepartureArcs_snd ds _)

private theorem VertexIteration.emitDepartureArcs_spec
    (ds : List (Fin (2 ^ T.degrees.headD T.port))) (prog : List CompactReg) :
    let out := history.emitDepartureArcs e N x qMap ds prog
    prog <+: out.1 ∧ out.1.length ≤ prog.length + 5 * ds.length ∧ out.2.length = ds.length := by
  suffices h : prog <+: (history.emitDepartureArcs e N x qMap ds prog).1 ∧
      (history.emitDepartureArcs e N x qMap ds prog).1.length ≤ prog.length + 5 * ds.length from
    ⟨h.1, h.2, history.length_emitDepartureArcs_snd e N x qMap ds prog⟩
  induction ds generalizing prog with
  | nil => exact ⟨List.prefix_refl _, le_rfl⟩
  | cons d ds ih =>
    rw [emitDepartureArcs_cons]
    obtain ⟨head, _, added⟩ := history.emitDepartureArc_spec e N x qMap d prog
    obtain ⟨tail, size⟩ := ih (history.emitDepartureArc e N x qMap d prog).2
    refine ⟨head.trans tail, size.trans ?_⟩
    rw [List.length_cons]
    omega

/-- `emitDepartureArcs` only appends to the program. -/
theorem VertexIteration.emitDepartureArcs_prefix (ds : List (Fin (2 ^ T.degrees.headD T.port)))
    (prog : List CompactReg) : prog <+: (history.emitDepartureArcs e N x qMap ds prog).1 :=
  (history.emitDepartureArcs_spec e N x qMap ds prog).1

/-- **Append the departure widths** of the terminal position `x`: emit the width of each port in
order, then copy the registers of the widths, so that the last `2 ^ T.degrees.headD T.port`
registers of the program hold them. -/
@[expose] noncomputable def VertexIteration.appendDepartureWidths (prog : List CompactReg) :
    List CompactReg :=
  let step := history.emitDepartureArcs e N x qMap (List.finRange _) prog
  step.1 ++ step.2.map fun r => CompactReg.sum [r]

/-- `appendDepartureWidths` only appends to the program. -/
theorem VertexIteration.appendDepartureWidths_prefix (prog : List CompactReg) :
    prog <+: history.appendDepartureWidths e N x qMap prog :=
  (history.emitDepartureArcs_prefix e N x qMap _ prog).trans (List.prefix_append _ _)

/-- `appendDepartureWidths` appends at most six registers per port. -/
theorem VertexIteration.appendDepartureWidths_length_le (prog : List CompactReg) :
    (history.appendDepartureWidths e N x qMap prog).length ≤
      prog.length + 6 * 2 ^ T.degrees.headD T.port := by
  obtain ⟨_, size, count⟩ := history.emitDepartureArcs_spec e N x qMap (List.finRange _) prog
  simp only [appendDepartureWidths, List.length_append, List.length_map, count,
    List.length_finRange] at size ⊢
  omega

end Departures

/-! ### Soundness of the departure widths -/

/-- The dependencies of the width of a departure arc of `x` at the last stage are halo
quantities of `x`. -/
theorem VertexIteration.deps_departure_mem_quantities :
    ∀ {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r (k + 1))}
      {F : Level (T.outputBases (k + 1) n) (2 ^ T.degrees.headD T.port) r}
      (history : VertexIteration T r (k + 1) L F)
      (x : Fin (T.outputBases (k + 1) n) × BitString r) (d : Fin (2 ^ T.degrees.headD T.port))
      {p : T.HaloQuantity r (k + 1) n},
      p ∈ history.deps e (.width (k + 1) 0 (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2))) →
      p ∈ history.quantities e ∅ {x}
  | 0, n, _, _, .cons block (.nil _), x, d, p, hp => by
    change p ∈ refreshDeps e block (ShrinkVertexStep.arcNumber (T.nextBases n)
      (2 ^ T.degrees.headD T.port) (T.inputLanes r 0) ((x.1, d), x.2)) at hp
    unfold refreshDeps at hp
    rw [decodeArc_arcNumber] at hp
    exact VertexIteration.refreshKeys_mem_quantities hp (Or.inl ⟨x, Set.mem_singleton_self x, rfl⟩)
  | k + 1, n, _, _, .cons block rest, x, d, p, hp => by
    simp only [VertexIteration.deps, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
      ite_false] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    exact VertexIteration.lift_mem_quantities_iff.mpr (deps_departure_mem_quantities rest x d hp')

section Sound

variable [CommSemiring K] [DecidableEq D] {v : T.Valid}

variable {k n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
  {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
  {history : VertexIteration T r k L F} {N : L.Network K} {M : F.Network K}
  {tape : T.IterationTape r k n} (sel : SelectedBlocks v r history N M tape)
  (x : Fin (T.outputBases k n) × BitString r) {bound : ℕ}
  (hwidth : ∀ d : Fin (2 ^ T.degrees.headD T.port), M.width ((x.1, d), x.2) ≤ bound)
  {input : List Bool} {prog : List CompactReg} {qMap : T.HaloQuantity r k n → ℕ}
  (hq : ∀ q ∈ history.quantities e ∅ {x}, RegHolds bound input prog (qMap q) (sel.value e q))

include hwidth hq in
/-- The register emitted for a departure width, in any extension of the program, holds it. -/
private theorem VertexIteration.emitDepartureArc_sound (d : Fin (2 ^ T.degrees.headD T.port))
    {p : List CompactReg} (hp : prog <+: p) :
    let out := history.emitDepartureArc e N x qMap d p
    RegHolds bound input out.2 out.1 (M.width ((x.1, d), x.2)) := by
  have hdep : M.width ((x.1, d), x.2) =
      sel.widthAt k 0 (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2)) :=
    ((sel.widthAt_terminal _).trans (widthNum_arcNumber M _)).symm
  cases sel with
  | nil => exact .emitReg_const (hwidth d)
  | @cons k' _ _ _ _ block rest _ _ _ _ choice words shrinking later =>
    rw [hdep]
    exact VertexIteration.emitPosWidth_sound_zero e (.cons choice words shrinking later) k'
      (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2)) qMap
      (fun q hq' => (hq q (deps_departure_mem_quantities e (.cons block rest) x d hq')).mono hp)
      (hdep ▸ hwidth d)

include hwidth hq in
/-- The register returned for each port by `emitDepartureArcs` holds its departure width. -/
private theorem VertexIteration.emitDepartureArcs_sound :
    ∀ (ds : List (Fin (2 ^ T.degrees.headD T.port))) (p : List CompactReg), prog <+: p →
      let out := history.emitDepartureArcs e N x qMap ds p
      ∀ i (hi : i < ds.length),
        RegHolds bound input out.1 (out.2.getD i 0) (M.width ((x.1, ds[i]), x.2))
  | [], _, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | d :: ds, p, hp => by
    dsimp only
    rw [emitDepartureArcs_cons]
    let head := history.emitDepartureArc e N x qMap d p
    have tail := history.emitDepartureArcs_prefix e N x qMap ds head.2
    rintro (_ | i) hi
    · exact (emitDepartureArc_sound e sel x hwidth hq d hp).mono tail
    · exact emitDepartureArcs_sound ds head.2
        (hp.trans (history.emitDepartureArc_prefix e N x qMap d p)) i
        (Nat.lt_of_succ_lt_succ hi)

include hwidth hq in
/-- **The departure widths of a terminal position.** Let `sel` be a selected iteration whose
departure widths `M.width ((x.1, d), x.2)` at the terminal position `x` are at most `bound`. If
the register `qMap q` of every halo quantity `q` of `x` holds its value, the program extended by
`appendDepartureWidths` has at least `2 ^ T.degrees.headD T.port` registers, and its last ones
hold the departure widths of `x`, in the order of the ports `d`. -/
theorem VertexIteration.runCompactRegs_appendDepartureWidths :
    let prog' := history.appendDepartureWidths e N x qMap prog
    2 ^ T.degrees.headD T.port ≤ prog'.length ∧
    ∀ d : Fin (2 ^ T.degrees.headD T.port),
      (runCompactRegs bound input prog').getD
          (prog'.length - 2 ^ T.degrees.headD T.port + d.val) 0 =
        M.width ((x.1, d), x.2) := by
  let step := history.emitDepartureArcs e N x qMap (List.finRange _) prog
  obtain ⟨_, _, count⟩ := history.emitDepartureArcs_spec e N x qMap (List.finRange _) prog
  simp only [appendDepartureWidths, List.length_append, List.length_map, count,
    List.length_finRange, Nat.add_sub_cancel]
  refine ⟨Nat.le_add_left .., fun d => ?_⟩
  have hd : d.val < step.2.length := d.isLt.trans_eq (count.trans List.length_finRange).symm
  have hval : RegHolds bound input step.1 (step.2.getD d.val 0) (M.width ((x.1, d), x.2)) := by
    simpa [List.getElem_finRange] using emitDepartureArcs_sound e sel x hwidth hq
      (List.finRange _) prog (List.prefix_refl prog) d.val
      (d.isLt.trans_eq List.length_finRange.symm)
  refine getD_runCompactRegs_append_at (by simpa only [List.length_map] using hd)
    (fun rs agree => ?_) hval.le_bound
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some] at hval
  simp only [List.getElem_map, CompactReg.evalRaw, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  exact (agree _ hval.1).trans hval.2

end Sound

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
