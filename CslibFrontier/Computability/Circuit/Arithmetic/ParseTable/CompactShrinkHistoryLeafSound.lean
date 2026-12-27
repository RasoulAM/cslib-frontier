/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactCatalog
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkHistoryLeaf
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkLeafSound

/-!
# Soundness of the compact leaf compiler of a selected shrinking history

`CompactShrinkHistoryLeaf` compiles the leaf at a path of the bundle of a selected shrinking
history (`BinaryLane.NativeOwnerSchedule.SelectedShrinks.bundle`) into register instructions and a
compact operation. This file proves that the operation, materialized from the catalog
`BinaryLane.numberedCatalog` with the register values of the run of the program, yields the recipe
of that leaf.

The compiler runs on one selection `sel` and reads the widths and descriptor rows from registers.
The leaf is that of any selection `sel'` of the same history whose quantities the registers hold:
the two bundles have the same shape (`SelectedShrinks.bundle_match`), so the paths name the same
owners. At a step leaf the theorem applies `ShrinkVertexStep.compileShrinkLeaf_sound`; at the end
of the history it applies `Recipe.compileIdentityLeaf_sound`. The registers need to hold their
values only for the keys of the leaf (`SelectedShrinks.keysAt`).

## Main results

* `Recipe.compileIdentityLeaf_sound`: the compiled identity operation yields the identity recipe
  on the sum of the widths its registers hold.
* `BinaryLane.NativeOwnerSchedule.SelectedShrinks.compileLeafAt_sound`: the compiled operation at
  a path yields the recipe of the leaf of any selection of the same history at that path.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-! ### Identity leaves -/

namespace Recipe

/-- **Soundness of `compileIdentityLeaf`.** If the width register `wReg i` holds `w i` in the run
of `prog` capped at `bound` for every `i`, and the sum of the `w i` is at most `bound`, then in the
run of every program `prog'` extending the compiled one, the compiled operation, materialized from
any catalog, yields the identity recipe on `fields` fields with width the sum of the `w i`. -/
theorem compileIdentityLeaf_sound {m : ℕ} (cat : CompactCatalog) (fields : ℕ)
    (wReg w : Fin m → ℕ) {bound : ℕ} {input : List Bool} {prog prog' : List CompactReg}
    (hpref : (compileIdentityLeaf fields wReg prog).2 <+: prog')
    (hw : ∀ i, RegHolds bound input prog (wReg i) (w i)) (hbd : ∑ i, w i ≤ bound) :
    ((compileIdentityLeaf fields wReg prog).1.materialize cat bound
        (runCompactRegs bound input prog')).Yields (LocalRecipe.identity fields (∑ i, w i)) := by
  have hval : regVal bound (runCompactRegs bound input prog') prog.length = ∑ i, w i :=
    RegHolds.regVal hpref (RegHolds.emitReg_sum_ofFn hw hbd)
  intro stack
  simp only [compileIdentityLeaf, emitReg, CompactOp.materialize, PostfixOp.step, hval]

end Recipe

/-! ### Leaves of a selected shrinking history -/

namespace BinaryLane.NativeOwnerSchedule.SelectedShrinks

open Recipe Geometry SixPartyLayout ShrinkVertexHistory PreparedContraction
open ShrinkVertexStep (arcNumber)

variable {K D : Type} [CommSemiring K] [Fintype D] (T : BlockTables K D) (orders : StageOrders)
  {k : ℕ} {scalar : Fin k → K} (label : K → ℕ) {port suffix : ℕ}

/-- **Soundness of `compileLeafAt`.** Let `sel` and `sel'` be selections of one shrinking history
on the grid of `T` with scalar banks `bank` and `bank'` at `v`, and let `ℓ` be the leaf at the path
`p` of the bundle of `sel'` in `bank'`. Suppose that the incident orders of `orders` are the orders
`Finite.equivFin` (`hinc`), that `label` numbers the scalar list (`hlabel`), that in the run of
`prog` capped at `bound` the register `reg q` of every key `q` of the leaf (`keysAt`) holds its
value in `sel'`, at most `Wmax` for a width and at most `WordMax` for a descriptor word, that
`bound` is positive, at least `(2 ^ port + 2 ^ port) * Wmax` (`hid`), and at least
`(2 ^ i + 2 ^ i) * ((Wmax + 1) * T.grid.power + WordMax)` for the output degree `2 ^ i` of every
step, that is for every `i` in `(js ++ [port]).tail` (`hout`). Then in the run of every program
`prog'` extending the compiled one, the operation that `compileLeafAt` compiles from `sel` at `p`,
materialized from `numberedCatalog label T`, yields the recipe of `ℓ`. -/
theorem compileLeafAt_sound
    (hinc : ∀ {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) v p e,
      (((orders.shrink step v).inc p).symm e).val = Finite.equivFin (Incident p) e)
    (hlabel : ∀ i, label (scalar i) = i.val) {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks T.grid port suffix hist N M words)
    (sel' : SelectedShrinks T.grid port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar)
    (reg : StageQuantity port suffix js n → ℕ) (p : List ℕ) {ℓ : LocalData}
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hleaf : (sel'.bundle orders old ord v bank').data.leafAt p = some ℓ)
    (hpref : (sel.compileLeafAt orders scalar old ord v reg p prog).2 <+: prog')
    (hreg : ∀ q ∈ sel'.keysAt orders scalar old ord v p,
      RegHolds bound halo prog (reg q) (sel'.stageValue q))
    (hwidth : ∀ s a, .inl (s, a) ∈ sel'.keysAt orders scalar old ord v p →
      sel'.widthAt s a ≤ Wmax)
    (hword : ∀ i c, .inr (i, c) ∈ sel'.keysAt orders scalar old ord v p → words' i c ≤ WordMax)
    (hid : (2 ^ port + 2 ^ port) * Wmax ≤ bound)
    (hout : ∀ i ∈ (js ++ [port]).tail,
      (2 ^ i + 2 ^ i) * ((Wmax + 1) * T.grid.power + WordMax) ≤ bound)
    (hbound : 0 < bound) :
    ((sel.compileLeafAt orders scalar old ord v reg p prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields ℓ.recipe := by
  induction sel generalizing p with
  | @nil n A N words =>
    cases sel' with | nil N' words' =>
    rcases p with _ | ⟨_, _⟩
    · rcases Option.some.inj hleaf with rfl
      have key (i : Fin (2 ^ port + 2 ^ port)) :
          .inl (0, arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i))) ∈
            (SelectedShrinks.nil (S := T.grid) N' words').keysAt orders scalar old ord v [] :=
        List.mem_map_of_mem (List.mem_finRange i)
      have hw (i : Fin (2 ^ port + 2 ^ port)) : levelRecWidth A v N'.width i ≤ Wmax :=
        (widthNum_arcNumber N' _).symm.trans_le (hwidth 0 _ (key i))
      exact compileIdentityLeaf_sound _ _ _ (levelRecWidth A v N'.width) hpref
        (fun i => ⟨(hreg _ (key i)).1, (hreg _ (key i)).2.trans (widthNum_arcNumber N' _)⟩)
        (((Finset.sum_le_sum fun i _ => hw i).trans_eq (by simp)).trans hid)
    · cases hleaf
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    cases sel' with | cons term' order' layout' grid' stored' later' =>
    rcases p with _ | ⟨_ | i, p⟩
    · cases hleaf
    · exact ih later' (step.terminalRecords old) _ v bank.upper bank'.upper
        (reg ∘ StageQuantity.lift) p hleaf hpref
        (fun q hq => by have h := hreg _ (List.mem_map_of_mem hq); cases q <;> exact h)
        (fun s a ha => hwidth (s + 1) a (List.mem_map_of_mem ha))
        (fun i c hc => hword _ c (List.mem_map_of_mem hc))
        (fun i hi => hout i (List.mem_of_mem_tail hi))
    · obtain ⟨mid, rfl, hlow⟩ := Bundle.owner_of_leafAt_append (bank := bank') hleaf
      obtain rfl := Bundle.leafAt_rekey_leaf hlow trivial
      have hmatch := bundle_match orders later later' (step.terminalRecords old)
        (step.addrOrder (orders.shrink step) ord) v bank.upper bank'.upper
      erw [keysAt_cons_owner (order := order') (layout := layout') (stored := stored') orders old
        ord v bank'.upper mid p] at hreg hwidth hword
      erw [← hmatch.owners mid, compileLeafAt_cons_owner (order := order) (layout := layout)
        (stored := stored) orders scalar old ord v reg prog bank.upper mid p] at hpref ⊢
      classical
      obtain ⟨memW, memR⟩ := (forall_stepInputs (P := (· ∈ stepKeys step mid.val))).mp
        fun _ => id
      refine step.compileShrinkLeaf_sound label T N' term' order' grid' mid.val _
        (hinc step mid.val) (fun m a => ((bank'.lower mid).unrekey.number m a).val)
        (fun m a _ => (bank'.lower mid).unrekey.number_val_of_index label hlabel m a) _ _ hpref
        (fun a ha => ⟨⟨(hreg _ (memW a ha)).1, (hreg _ (memW a ha)).2.trans
          (widthNum_arcNumber N' a)⟩, (widthNum_arcNumber N' a).symm.trans_le
            (hwidth 0 _ (memW a ha))⟩)
        (fun m hm e => ?_) (hout _ (by cases js <;> simp)) hbound
      have hst := stored' (step.motifAt.symm m) e
      rw [Equiv.apply_symm_apply] at hst
      have hm' : step.NeedMotif ∅ {mid.val} (step.motifAt (step.motifAt.symm m)) := by
        rwa [Equiv.apply_symm_apply]
      exact ⟨⟨(hreg _ (memR _ hm' _)).1, (hreg _ (memR _ hm' _)).2.trans hst.symm⟩,
        hst ▸ hword _ _ (memR _ hm' _)⟩

end BinaryLane.NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking
