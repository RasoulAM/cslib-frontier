/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactShrinkLeaf
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts

/-!
# Compact leaf compiler of a selected shrinking history

The bundle of a selected shrinking history at a position
(`BinaryLane.NativeOwnerSchedule.SelectedShrinks.bundle`) is a tree of local data. Its leaves are
the stage data of a step at an owner position and, at the end of the history, an identity stage.
This file compiles the leaf at a path of that tree into a compact operation
(`Recipe.CompactOp`), following the paths of
`BinaryLane.NativeOwnerSchedule.SelectedShrinks.keysAt`: child `0` is the remaining history,
child `i + 1` is the step at the owner with number `i`, and the end of the history is an identity
leaf. The compiler reads every input width and descriptor row from a register map on the stage
quantities (`ShrinkVertexHistory.StageQuantity`). It reads the owner numbers in a scalar bank,
which they do not depend on. At the root of a step, and at a lower stage with no bank or no owner
of that number, it emits the empty identity operation. Like `keysAt`, it ignores the rest of the
path below a step leaf and at the end of the history.

The compiler only appends to the program, by at most `BinaryLane.shrinksMaxRegCount` registers,
and its instructions and operation satisfy `Recipe.CompactReg.Bounded` and
`Recipe.CompactOp.Bounded` when the registers of the keys of the leaf, the number of terminal
addresses at the position, the final program length and the grid fit under the caps. This file
does not prove that the operation materializes to the recipe of the leaf.

## Main definitions

* `Recipe.compileIdentityLeaf`: the compiler of an identity leaf.
* `BinaryLane.shrinksMaxRegCount`, `BinaryLane.shrinksMaxL`: caps on the registers a leaf of a
  shrinking schedule appends and on the lists it names.
* `BinaryLane.NativeOwnerSchedule.SelectedShrinks.compileLeafAt`: the compiler of the leaf at a
  path.

## Main results

* `SelectedShrinks.compileLeafAt_cons_succ`, `SelectedShrinks.compileLeafAt_cons_owner`: a lower
  stage compiles the shrinking leaf of its owner, in any scalar bank.
* `SelectedShrinks.compileLeafAt_prefix`, `SelectedShrinks.compileLeafAt_length_le`: the compiler
  only appends, at most `shrinksMaxRegCount` registers.
* `SelectedShrinks.compileLeafAt_bounded`: the appended instructions and the operation are bounded
  by `(M, L)`.
* `SelectedShrinks.compileLeafAt_congr`: two selections of one history compile alike when both
  have scalar banks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-! ### Identity leaves -/

namespace Recipe

/-- Compile an identity leaf on `fields` fields: append the sum of the width registers `wReg` and
push the identity operation on that register. -/
@[expose] def compileIdentityLeaf {m : ℕ} (fields : ℕ) (wReg : Fin m → ℕ)
    (prog : List CompactReg) : CompactOp × List CompactReg :=
  let (rSum, p1) := emitReg prog (.sum (List.ofFn wReg))
  (.identity fields rSum, p1)

/-- `compileIdentityLeaf` only appends to the program. -/
theorem compileIdentityLeaf_prefix {m : ℕ} (fields : ℕ) (wReg : Fin m → ℕ)
    (prog : List CompactReg) : prog <+: (compileIdentityLeaf fields wReg prog).2 :=
  emitReg_prefix ..

/-- `compileIdentityLeaf` appends one register. -/
theorem compileIdentityLeaf_length {m : ℕ} (fields : ℕ) (wReg : Fin m → ℕ)
    (prog : List CompactReg) :
    (compileIdentityLeaf fields wReg prog).2.length = prog.length + 1 := by
  simp [compileIdentityLeaf, emitReg]

/-- The instruction appended by `compileIdentityLeaf` satisfies `CompactReg.Bounded M L B_bits`,
and its operation satisfies `CompactOp.Bounded M L`, if the instructions of `prog` do, the width
registers, the field count and the length of `prog` are at most `M`, and there are at most `L`
width registers. -/
theorem compileIdentityLeaf_bounded {m M L B_bits : ℕ} (fields : ℕ) (wReg : Fin m → ℕ)
    (prog : List CompactReg) (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hw : ∀ i, wReg i ≤ M) (hf : fields ≤ M) (hL : m ≤ L) (hM : prog.length ≤ M) :
    (∀ g ∈ (compileIdentityLeaf fields wReg prog).2, g.Bounded M L B_bits) ∧
      (compileIdentityLeaf fields wReg prog).1.Bounded M L :=
  ⟨emitReg_bounded hp (.sum_ofFn hL hw), hf, hM⟩

end Recipe

namespace BinaryLane

open Recipe Geometry SixPartyLayout NativeOwnerSchedule ShrinkVertexHistory PreparedContraction
open ShrinkVertexStep (arcNumber)

/-! ### Caps -/

/-- A cap on the registers a leaf of the shrinking schedule `js` appends: one for an identity leaf,
and a cap on the registers of the shrinking leaf of a step. -/
def shrinksMaxRegCount (port : ℕ) : List ℕ → ℕ
  | [] => 1
  | j :: js => max (ShrinkVertexStep.shrinkLeafRegCount (fiberCount j) (8 * (3 * roleCount j))
      (6 * roleCount j) j (2 ^ js.headD port)) (shrinksMaxRegCount port js)

/-- The longest list a leaf of the shrinking schedule `js` names: the `2 ^ port + 2 ^ port`
half-wires of an identity leaf, and the immediate records of a step. -/
def shrinksMaxL (port : ℕ) : List ℕ → ℕ
  | [] => 2 ^ port + 2 ^ port
  | j :: js => max (shrinkRecordBound (2 ^ j) (2 ^ js.headD port)) (shrinksMaxL port js)

/-! ### The compiler -/

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ} {k : ℕ}

/-- Compile the leaf at a path of the bundle of a selected shrinking history at `v` (see
`keysAt` for the paths), reading the stage quantities from the registers `reg`
and the owner numbers in a bank into `scalar`. -/
@[expose] noncomputable def compileLeafAt (orders : StageOrders) (scalar : Fin k → K) :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    {hist : ShrinkVertexHistory port suffix js A C} → {N : A.Network K} →
    {M : C.Network K} → {words : PayloadTape (guessRows port suffix js n)} →
    (sel : SelectedShrinks S port suffix hist N M words) →
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) →
    (ord : AddrOrder old) → (v : NumberedPosition (beforeRefresh js n) (port + suffix)) →
    (reg : StageQuantity port suffix js n → ℕ) →
    List ℕ → List CompactReg → CompactOp × List CompactReg
  | [], _, A, _, _, _, _, _, .nil .., _, ord, v, reg, _, prog =>
    compileIdentityLeaf (ord.count v)
      (fun i => reg (.inl (0, arcNumber _ _ _ (A.halfArc v (finSumFinEquiv.symm i))))) prog
  | _ :: _, _, _, _, _, _, _, _, .cons (step := step) _ _ _ _ _ later, old, ord, v, reg, p,
      prog =>
    match p with
    | [] => (.identity 0 0, prog)
    | 0 :: q => compileLeafAt orders scalar later (step.terminalRecords old)
        (step.addrOrder (orders.shrink step) ord) v (reg ∘ StageQuantity.lift) q prog
    | (i + 1) :: _ =>
      ScalarBank.withBank (fun b : (later.prepared (step.terminalRecords old)).ScalarBank v
          scalar =>
        let ub := later.bundle orders (step.terminalRecords old)
          (step.addrOrder (orders.shrink step) ord) v b
        if h : i < ub.data.recipe.oldOut.length then
          let u := (ub.owners.symm ⟨i, h⟩).val
          step.compileShrinkLeaf S.resolution S.power u (orders.shrink step u)
            (fun a => reg (.inl (0, arcNumber _ _ _ a)))
            (fun m e => reg (.inr (Fin.castAdd _ (step.motifAt.symm m), supplyOrder.symm e))) prog
        else (.identity 0 0, prog)) (.identity 0 0, prog)
termination_by structural sel => sel

section Cons

variable {n j : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
  {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
  {N : A.Network K} {M : C.Network K} {words : PayloadTape (guessRows port suffix (j :: js) n)}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ js.headD port)
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {order : term.order = ShrinkVertexStep.relativeBundleOrder step.geometry}
  {layout : step.layout = cheaperLayout term.width}
  {grid : S.SelectedGridTerm (step.inputNetwork N) term}
  {stored : ∀ (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j)))) e,
    ((grid.choice (step.motifAt i)).val e).val =
      words (Fin.castAdd (guessRows port suffix js _) i) (supplyOrder.symm e)}
  {later : SelectedShrinks S port suffix rest (step.outputNumbering.network term.network) M
    (words ∘ Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j))))}
  (orders : StageOrders) (scalar : Fin k → K)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix (j :: js))))
  (ord : AddrOrder old) (v : NumberedPosition (beforeRefresh (j :: js) n) (port + suffix))
  (reg : StageQuantity port suffix (j :: js) n → ℕ) (prog : List CompactReg)

local notation "earlierOrd" => step.addrOrder (orders.shrink step) ord
local notation "selCons" => SelectedShrinks.cons term order layout grid stored later
local notation "laterBun " b:max => later.bundle orders (step.terminalRecords old) earlierOrd v b
local notation "stepLeaf " u:max => step.compileShrinkLeaf S.resolution S.power u
  (orders.shrink step u) (fun a => reg (Sum.inl (0, arcNumber _ _ _ a)))
  (fun m e => reg (Sum.inr (Fin.castAdd _ (step.motifAt.symm m), supplyOrder.symm e))) prog

-- The compiler at a lower stage, as defined.
private theorem compileLeafAt_cons_succ_eq (i : ℕ) (q : List ℕ) :
    compileLeafAt orders scalar selCons old ord v reg ((i + 1) :: q) prog =
      ScalarBank.withBank
        (fun b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar =>
          if h : i < (laterBun b).data.recipe.oldOut.length then
            stepLeaf ((laterBun b).owners.symm ⟨i, h⟩).val
          else (CompactOp.identity 0 0, prog)) (CompactOp.identity 0 0, prog) :=
  rfl

/-- A lower stage of a step compiles the shrinking leaf of the owner with that number, in the
bundle of the remaining steps in any bank, or the empty identity operation when there is no such
owner. -/
theorem compileLeafAt_cons_succ
    (b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar) (i : ℕ) (q : List ℕ) :
    compileLeafAt orders scalar selCons old ord v reg ((i + 1) :: q) prog =
      if h : i < (laterBun b).data.recipe.oldOut.length then
        stepLeaf ((laterBun b).owners.symm ⟨i, h⟩).val
      else (CompactOp.identity 0 0, prog) := by
  rw [compileLeafAt_cons_succ_eq]
  unfold ScalarBank.withBank
  rw [dite_eq_left ⟨b⟩]
  exact (SelectedShrinks.bundle_match orders later later _ _ v _ b).dite_owners_eq
    (fun u => stepLeaf u.val) _ i

/-- A lower stage of a step compiles the shrinking leaf of its owner. -/
theorem compileLeafAt_cons_owner
    (b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar)
    (mid : {z // rest.place z = v}) (q : List ℕ) :
    compileLeafAt orders scalar selCons old ord v reg
      ((((laterBun b).owners mid : ℕ) + 1) :: q) prog = stepLeaf mid.val := by
  rw [compileLeafAt_cons_succ orders scalar old ord v reg prog b,
    dite_eq_left ((laterBun b).owners mid).isLt]
  simp only [Fin.eta]
  rw [Equiv.symm_apply_apply]

/-- A lower stage of a step either compiles the empty identity operation or the shrinking leaf of
an owner, with its keys. -/
private theorem compileLeafAt_cons_succ_cases (i : ℕ) (q : List ℕ) :
    compileLeafAt orders scalar selCons old ord v reg ((i + 1) :: q) prog =
        (CompactOp.identity 0 0, prog) ∨
      ∃ mid : {z // rest.place z = v},
        compileLeafAt orders scalar selCons old ord v reg ((i + 1) :: q) prog =
          stepLeaf mid.val ∧
        SelectedShrinks.keysAt orders scalar selCons old ord v ((i + 1) :: q) =
          stepKeys step mid.val := by
  by_cases hb : Nonempty ((later.prepared (step.terminalRecords old)).ScalarBank v scalar)
  · obtain ⟨b⟩ := hb
    by_cases hi : i < (laterBun b).data.recipe.oldOut.length
    · obtain ⟨mid, rfl⟩ : ∃ mid, ((laterBun b).owners mid : ℕ) = i :=
        ⟨(laterBun b).owners.symm ⟨i, hi⟩, by simp⟩
      exact .inr ⟨mid, compileLeafAt_cons_owner orders scalar old ord v reg prog b mid q,
        SelectedShrinks.keysAt_cons_owner orders old ord v b mid q⟩
    · exact .inl ((compileLeafAt_cons_succ orders scalar old ord v reg prog b i q).trans
        (dite_eq_right hi))
  · rw [compileLeafAt_cons_succ_eq]
    unfold ScalarBank.withBank
    exact .inl (dite_eq_right hb)

end Cons

section Leaf

variable (orders : StageOrders) (scalar : Fin k → K) {js : List ℕ} {n : ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix js n)}
  (sel : SelectedShrinks S port suffix hist N M words)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
  (v : NumberedPosition (beforeRefresh js n) (port + suffix))
  (reg : StageQuantity port suffix js n → ℕ) (p : List ℕ) (prog : List CompactReg)

/-- `compileLeafAt` only appends to the program. -/
theorem compileLeafAt_prefix :
    prog <+: (compileLeafAt orders scalar sel old ord v reg p prog).2 := by
  induction sel generalizing p with
  | nil => exact compileIdentityLeaf_prefix ..
  | @cons _ _ _ _ _ _ step _ _ _ _ _ order layout _ stored later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · exact List.prefix_refl prog
    · exact ih ..
    · rcases compileLeafAt_cons_succ_cases (order := order) (layout := layout)
        (stored := stored) (later := later) orders scalar old ord v reg prog i q with
        h | ⟨mid, h, -⟩
      · rw [h]
      · rw [h]
        exact ShrinkVertexStep.compileShrinkLeaf_prefix ..

/-- `compileLeafAt` appends at most `shrinksMaxRegCount port js` registers. -/
theorem compileLeafAt_length_le :
    (compileLeafAt orders scalar sel old ord v reg p prog).2.length ≤
      prog.length + shrinksMaxRegCount port js := by
  induction sel generalizing p with
  | nil => exact (compileIdentityLeaf_length ..).le
  | @cons _ _ _ _ _ _ step _ _ _ _ _ order layout _ stored later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · exact Nat.le_add_right ..
    · exact (ih ..).trans (Nat.add_le_add_left (le_max_right ..) _)
    · rcases compileLeafAt_cons_succ_cases (order := order) (layout := layout)
        (stored := stored) (later := later) orders scalar old ord v reg prog i q with
        h | ⟨mid, h, -⟩ <;> rw [h]
      · exact Nat.le_add_right ..
      · rw [ShrinkVertexStep.compileShrinkLeaf_length]
        refine Nat.add_le_add_left (le_trans ?_ (le_max_left ..)) _
        obtain ⟨owners, priv, -⟩ := step.shrinkOrders_bounds mid.val (orders.shrink step mid.val)
        rw [owners, step.mapCount_eq]
        unfold ShrinkVertexStep.shrinkLeafRegCount ShrinkVertexStep.shrinkPrivRegCount
        omega

/-- The instructions appended by `compileLeafAt` satisfy `CompactReg.Bounded M L B_bits`,
and its operation satisfies `CompactOp.Bounded M L`, if the instructions of `prog` do, the
registers of the keys of the leaf at `p` (`keysAt`), the number of addresses at
`v` at the end of the history, the final program length, `power * resolution` and `power` are at
most `M`, and `shrinksMaxL port js` is at most `L`. -/
theorem compileLeafAt_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hreg : ∀ q ∈ sel.keysAt orders scalar old ord v p, reg q ≤ M)
    (hcnt : (hist.addrOrder orders ord).count v ≤ M)
    (hL : shrinksMaxL port js ≤ L)
    (hM_prog : (compileLeafAt orders scalar sel old ord v reg p prog).2.length ≤ M)
    (hM_pr : S.power * S.resolution ≤ M) (hM_p : S.power ≤ M) :
    (∀ g ∈ (compileLeafAt orders scalar sel old ord v reg p prog).2,
      g.Bounded M L B_bits) ∧
      (compileLeafAt orders scalar sel old ord v reg p prog).1.Bounded M L := by
  induction sel generalizing p with
  | nil =>
    have hlen : prog.length + 1 ≤ M := (compileIdentityLeaf_length _ _ prog).symm.trans_le hM_prog
    exact compileIdentityLeaf_bounded _ _ prog hp
      (fun i => hreg _ (List.mem_map_of_mem (List.mem_finRange i))) hcnt hL (by omega)
  | @cons _ _ _ _ _ _ step _ _ _ _ _ order layout _ stored later ih =>
    rcases p with _ | ⟨_ | i, q⟩
    · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
    · exact ih (hreg := fun _ h => hreg _ (List.mem_map_of_mem h)) (hcnt := hcnt)
        (hL := (le_max_right ..).trans hL) (hM_prog := hM_prog)
    · rcases compileLeafAt_cons_succ_cases (order := order) (layout := layout)
        (stored := stored) (later := later) orders scalar old ord v reg prog i q with
        h | ⟨mid, h, keys⟩ <;> rw [h] at hM_prog ⊢
      · exact ⟨hp, Nat.zero_le _, Nat.zero_le _⟩
      rw [keys] at hreg
      classical
      simp only [stepKeys] at hreg
      obtain ⟨widths, rows⟩ := forall_stepInputs.mp hreg
      obtain ⟨-, -, -, -, count⟩ := step.shrinkOrders_bounds mid.val (orders.shrink step mid.val)
      exact step.compileShrinkLeaf_bounded _ _ _ _ _ _ prog hp widths
        (fun m hm e => rows _ (by rwa [Equiv.apply_symm_apply]) _)
        (count.trans_le ((le_max_left ..).trans hL))
        ((ShrinkVertexStep.compileShrinkLeaf_length ..).symm.trans_le hM_prog) hM_pr hM_p

end Leaf

/-- **Two selections of one shrinking history compile every leaf alike**, on any networks and
tapes, when both have scalar banks at `v`. -/
theorem compileLeafAt_congr (orders : StageOrders) (scalar : Fin k → K) {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    (sel : SelectedShrinks S port suffix hist N M words)
    (sel' : SelectedShrinks S port suffix hist N' M' words')
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    (v : NumberedPosition (beforeRefresh js n) (port + suffix))
    (bank : (sel.prepared old).ScalarBank v scalar)
    (bank' : (sel'.prepared old).ScalarBank v scalar)
    (reg : StageQuantity port suffix js n → ℕ) (p : List ℕ) (prog : List CompactReg) :
    compileLeafAt orders scalar sel old ord v reg p prog =
      compileLeafAt orders scalar sel' old ord v reg p prog := by
  induction sel generalizing p with
  | nil => cases sel' with | nil => rfl
  | @cons _ _ _ _ _ _ step _ _ _ _ _ _ _ _ _ later ih =>
    cases sel' with | cons _ _ _ _ _ later' =>
    rcases p with _ | ⟨_ | i, q⟩
    · rfl
    · exact ih later' _ _ v bank.upper bank'.upper ..
    · rw [compileLeafAt_cons_succ orders scalar old ord v reg prog bank.upper,
        compileLeafAt_cons_succ orders scalar old ord v reg prog bank'.upper]
      exact (bundle_match orders later later' _ _ v _ _).dite_owners_eq
        (fun u => step.compileShrinkLeaf S.resolution S.power u.val (orders.shrink step u.val)
          (fun a => reg (.inl (0, arcNumber _ _ _ a)))
          (fun m e => reg (.inr (Fin.castAdd _ (step.motifAt.symm m), supplyOrder.symm e))) prog)
        _ i

end NativeOwnerSchedule.SelectedShrinks

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
