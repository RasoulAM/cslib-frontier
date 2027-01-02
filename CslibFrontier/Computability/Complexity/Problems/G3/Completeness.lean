/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.G3
public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Classes.Alternation.TimeInSpace
import CslibFrontier.Computability.Complexity.Problems.G3.Framing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.FinCases

/-!
# Logspace completeness of the Boolean formula game for E

A deterministic exponential-time decider gives an alternating linear-space decider. The logspace
writer turns its bounded-space configurations into a Boolean formula game. This is a native result
for `encG3Binary`, not a claim about malformed binary strings or the sharper decision-time bound
in the paper.

## Main results

`G3.reduces_with_length` bounds the length of the reduction, and `G3.logSpaceComplete` proves
completeness for the framed binary encoding.

## References

* [Stockmeyer and Chandra, *Provably Difficult Combinatorial Games*][StockmeyerChandra1979]
-/

/-!
## Counter addresses for the successor formula

For a fixed alternating machine, the row count is constant. The input length
and bounded tape radius determine the core length, row stride and bank length.
Once the selector clause has been skipped, quotient and remainder address a
row and a slot without constructing any of their clauses.
-/

namespace Turing.MultiTapeATM.G3NativeIndex

open Cslib.Complexity.G3SuccessorCompiler (BankLength RawCount RawWidth Table rawFormula)
open Cslib.Complexity.G3BankLayout (BankSize FormulaBit compactName bankNumbering_core
  bankNumbering_selector bankNumbering_split)
open Cslib.Complexity.G3IndexedRow (Stride guardedGridClause)
open Cslib.Complexity Cslib.Logic.PL
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount)
open MultiTapeTM ComputableInLogSpace

variable {k : ℕ} {State : Type} [Fintype State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private def radius (c d : ℕ) (word : List Bool) : ℕ := 4 * (c * word.length + d)

private theorem radius_logSpace : ComputableInLogSpace (radius c d) encBits encUnary :=
  (const 4).unaryMul (((const c).unaryMul bitsLength).unaryAdd (.const d))

private theorem cellCount_logSpace :
    ComputableInLogSpace (fun word => 2 * radius c d word + 1) encBits encUnary :=
  ((const 2).unaryMul (radius_logSpace c d)).unaryAdd (.const 1)

private theorem coreLength_logSpace :
    ComputableInLogSpace (fun word => CoreLength k (radius c d word) word.length State)
      encBits encUnary :=
  let inputPositions := bitsLength.unaryAdd (.const 2)
  let tapeBits := (const k).unaryMul ((cellCount_logSpace c d).unaryMul (.const 2))
  (const 1).unaryAdd ((const (Fintype.card (Option State))).unaryAdd
    ((const (Fintype.card OutputSummary)).unaryAdd (inputPositions.unaryAdd tapeBits)))

private theorem stride_logSpace :
    ComputableInLogSpace (fun word => ChecksPerRow k (radius c d word) word.length State)
      encBits encUnary :=
  let header := G3NativeCompiler.HeaderSize State
  let inputPositions := bitsLength.unaryAdd (.const 2)
  let tapeWrites := (const k).unaryMul ((cellCount_logSpace c d).unaryMul (.const (2 * 2)))
  (const header).unaryAdd ((const (header * 2)).unaryAdd (inputPositions.unaryAdd
    ((inputPositions.unaryMul (.const 4)).unaryAdd ((const (k * 2)).unaryAdd tapeWrites))))

private theorem rawCount_logSpace :
    ComputableInLogSpace (fun word =>
      RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State))
      encBits encUnary :=
  (const 1).unaryAdd
    ((const (RowCount atm)).unaryMul (stride_logSpace (k := k) (State := State) c d))

private theorem budget_logSpace :
    ComputableInLogSpace (fun word => Budget atm word (radius c d word)) encBits encUnary :=
  (coreLength_logSpace (k := k) (State := State) c d).unaryAdd
    ((const (RowCount atm)).unaryAdd ((rawCount_logSpace atm c d).unaryMul
      (.const (RawWidth (RowCount atm)))))

private theorem playerBitCount_logSpace :
    ComputableInLogSpace (fun word => 4 * (Budget atm word (radius c d word) + 1))
      encBits encUnary :=
  (const 4).unaryMul ((budget_logSpace atm c d).unaryAdd (.const 1))

private def tableRow (stride index : ℕ) : ℕ := (index - 1) / stride

private def tableSlot (stride index : ℕ) : ℕ := (index - 1) % stride

private theorem tableRow_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      tableRow (ChecksPerRow k (radius c d p.1) p.1.length State) p.2)
      (encProd encBits encUnary) encUnary :=
  ((snd encBits encUnary).unarySub (.const 1)).unaryDiv
    ((stride_logSpace (k := k) (State := State) c d).comp' (fst encBits encUnary))

private theorem tableSlot_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      tableSlot (ChecksPerRow k (radius c d p.1) p.1.length State) p.2)
      (encProd encBits encUnary) encUnary :=
  ((snd encBits encUnary).unarySub (.const 1)).unaryMod
    ((stride_logSpace (k := k) (State := State) c d).comp' (fst encBits encUnary))

private theorem address_guardedGrid {rows stride : ℕ} (i : Fin (rows * stride)) :
    (finProdFinEquiv.symm i).1.val = tableRow stride (i.val + 1) ∧
      (finProdFinEquiv.symm i).2.val = tableSlot stride (i.val + 1) := by
  change i.val / stride = (i.val + 1 - 1) / stride ∧ i.val % stride = (i.val + 1 - 1) % stride
  rw [Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

private theorem rawFormula_getElem?_zero {core rows stride : ℕ} (table : Table core rows stride) :
    (rawFormula table)[0]? = some (List.ofFn fun i : Fin rows => (Sum.inr i, true)) := by
  simp only [rawFormula, CNF.atLeastOne, List.singleton_append, List.getElem?_cons_zero,
    List.map_ofFn]
  rfl

private theorem rawFormula_getElem?_grid {core rows stride : ℕ} (table : Table core rows stride)
    (i : Fin (rows * stride)) :
    (rawFormula table)[i.val + 1]? =
      some ((Sum.inr (finProdFinEquiv.symm i).1, false) ::
        (table (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).relabel Sum.inl) := by
  simp only [rawFormula, CNF.atLeastOne, List.singleton_append, List.getElem?_cons_succ,
    List.getElem?_ofFn, dite_eq_left i.isLt, guardedGridClause,
    Cslib.BitString.blocksEquiv_symm_apply]

private def splitIndex (core rows width q i : ℕ) : ℕ :=
  core + (rows + (i + width * q))

private theorem splitIndex_logSpace {α : Type} {enc : α ↪ List Bool}
    {core q i : α → ℕ} (rows width : ℕ)
    (hcore : ComputableInLogSpace core enc encUnary)
    (hq : ComputableInLogSpace q enc encUnary)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => splitIndex (core x) rows width (q x) (i x)) enc encUnary :=
  hcore.unaryAdd ((const rows).unaryAdd (hi.unaryAdd ((const width).unaryMul hq)))

private def bankName (size : ℕ) (owner : Bool) (i : ℕ) : ℕ :=
  (if owner then 6 * (size + 1) else 0) + 2 * i

private theorem guardVar_name {r : ℕ} (second : Bool) (v : Fin (r + 1) ⊕ Fin (r + 1)) :
    Cslib.Complexity.G3ClockPosition.varIndex (Cslib.Complexity.G3WriteBlock.guardVar second v) =
      v.elim (fun i => bankName (r + 1) (!second) i.val)
        (fun i => bankName (r + 1) second i.val) := by
  rw [Cslib.Complexity.G3ClockPosition.varIndex_eq]
  cases second <;> cases v <;>
    simp only [Cslib.Complexity.G3WriteBlock.guardVar, Cslib.Complexity.G3WriteBlock.bankIndex,
      bankName, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
      Sum.elim_inl, Sum.elim_inr, Bool.cond_false, Bool.cond_true,
      Nat.add_zero, Nat.zero_add] <;> omega

private theorem bankName_logSpace {α : Type} {enc : α ↪ List Bool}
    {size index : α → ℕ} {owner : α → Bool}
    (hsize : ComputableInLogSpace size enc encUnary)
    (howner : ComputableInLogSpace owner enc encBool)
    (hindex : ComputableInLogSpace index enc encUnary) :
    ComputableInLogSpace (fun x => bankName (size x) (owner x) (index x)) enc encUnary :=
  (howner.ite ((const 6).unaryMul (hsize.unaryAdd (.const 1))) (.const 0)).unaryAdd
    ((const 2).unaryMul hindex)

private def shiftedIndex (d : SignType) (j : ℕ) : ℕ :=
  match d with
  | .neg => j - 1
  | .zero => j
  | .pos => j + 1

private theorem shiftedIndex_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {j : α → ℕ} (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => shiftedIndex d (j x)) enc encUnary := by
  cases d
  · exact hj
  · exact hj.unarySub (.const 1)
  · exact hj.unaryAdd (.const 1)

private def inWorkWindow (d : SignType) (r j : ℕ) : Prop :=
  (d ≠ .neg ∨ 0 < j) ∧ shiftedIndex d j < 2 * r + 1

private instance (d : SignType) (r j : ℕ) : Decidable (inWorkWindow d r j) :=
  inferInstanceAs (Decidable ((d ≠ .neg ∨ 0 < j) ∧ shiftedIndex d j < 2 * r + 1))

private theorem inWorkWindow_iff (d : SignType) (r j : ℕ) :
    inWorkWindow d r j ↔ -(r : ℤ) ≤ (j : ℤ) - r + (d : ℤ) ∧
      (j : ℤ) - r + (d : ℤ) ≤ (r : ℤ) := by
  cases d <;> simp [inWorkWindow, shiftedIndex] <;> omega

private theorem shiftedIndex_cast (d : SignType) (r j : ℕ) (h : inWorkWindow d r j) :
    (((r : ℤ) + ((j : ℤ) - r + (d : ℤ))).toNat) = shiftedIndex d j := by
  have hl := ((inWorkWindow_iff d r j).mp h).1
  cases d <;>
    simp only [shiftedIndex, SignType.coe_zero, SignType.coe_neg_one, SignType.coe_one] <;> omega

private theorem offsetSlot_map_val (d : SignType) (r j : ℕ) :
    (G3TapeWindow.offsetSlot r ((j : ℤ) - r + (d : ℤ))).map Fin.val =
      if inWorkWindow d r j then some (shiftedIndex d j) else none := by
  by_cases h : inWorkWindow d r j
  · rw [G3TapeWindow.offsetSlot, dite_eq_left ((inWorkWindow_iff d r j).mp h), ite_eq_left h,
      Option.map_some]
    exact congrArg some (shiftedIndex_cast d r j h)
  · have hn := mt ((inWorkWindow_iff d r j).mpr) h
    rw [G3TapeWindow.offsetSlot, dite_eq_right hn, ite_eq_right h, Option.map_none]

private theorem inWorkWindow_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {r j : α → ℕ} (hr : ComputableInLogSpace r enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (inWorkWindow d (r x) (j x))) enc encBool := by
  have hcells := ((const 2).unaryMul hr).unaryAdd (.const 1)
  have hlt := (shiftedIndex_logSpace d hj).unaryLt hcells
  have hpositive := (const (encIn := enc) (encMid := encUnary) 0).unaryLt hj
  have hstart := (const (encIn := enc) (encMid := encBool) (decide (d ≠ .neg))).bool_or hpositive
  refine (hstart.bool_and hlt).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [inWorkWindow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

private def writesHere (d : SignType) (r j : ℕ) : Prop :=
  inWorkWindow d r j ∧ shiftedIndex d j = r

private instance (d : SignType) (r j : ℕ) : Decidable (writesHere d r j) :=
  inferInstanceAs (Decidable (inWorkWindow d r j ∧ shiftedIndex d j = r))

private theorem writesHere_iff (d : SignType) (r j : ℕ) :
    writesHere d r j ↔ (j : ℤ) - r + (d : ℤ) = 0 := by
  constructor
  · intro ⟨hb, he⟩
    have hl := ((inWorkWindow_iff d r j).mp hb).1
    have hv := (shiftedIndex_cast d r j hb).trans he
    omega
  · intro hz
    have hb := (inWorkWindow_iff d r j).mpr (by rw [hz]; omega)
    refine ⟨hb, (shiftedIndex_cast d r j hb).symm.trans ?_⟩
    have hs : (r : ℤ) + ((j : ℤ) - r + (d : ℤ)) = r := by omega
    rw [hs, Int.toNat_natCast]

private theorem writesHere_logSpace {α : Type} {enc : α ↪ List Bool}
    (d : SignType) {r j : α → ℕ} (hr : ComputableInLogSpace r enc encUnary)
    (hj : ComputableInLogSpace j enc encUnary) :
    ComputableInLogSpace (fun x => decide (writesHere d (r x) (j x))) enc encBool := by
  have he := (shiftedIndex_logSpace d hj).unaryEq hr
  refine ((inWorkWindow_logSpace d hr hj).bool_and he).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [writesHere, Bool.and_eq_true, decide_eq_true_eq]

open Cslib.Complexity.G3IndexedRow (candidate markerSourceAt)

private theorem candidate_logSpace {α : Type} {enc : α ↪ List Bool}
    {j : α → ℕ} (hj : ComputableInLogSpace j enc encUnary) (i : Fin 3) :
    ComputableInLogSpace (fun x => candidate (j x) i) enc encUnary := by
  by_cases h0 : i.val = 0
  · simpa only [candidate, ite_eq_left h0] using hj.unarySub (.const 1)
  · by_cases h1 : i.val = 1
    · simpa only [candidate, ite_eq_right h0, ite_eq_left h1] using hj
    · simpa only [candidate, ite_eq_right h0, ite_eq_right h1] using hj.unaryAdd (.const 1)

private def markerSourceExists (d : SignType) (n j : ℕ) (i : Fin 3) : Prop :=
  candidate j i < n + 2 ∧ moveInputPosNat n (candidate j i) d = j

private instance (d : SignType) (n j : ℕ) (i : Fin 3) : Decidable (markerSourceExists d n j i) :=
  inferInstanceAs (Decidable (candidate j i < n + 2 ∧ moveInputPosNat n (candidate j i) d = j))

private theorem markerSourceAt_map_val {n : ℕ} (d : SignType) (j : Fin (n + 2)) (i : Fin 3) :
    (markerSourceAt d j i).map Fin.val =
      if markerSourceExists d n j.val i then some (candidate j.val i) else none := by
  by_cases hb : markerSourceExists d n j.val i
  · have hc : candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val := hb
    rw [markerSourceAt, dite_eq_left hc, ite_eq_left hb, Option.map_some]
  · have hc : ¬ (candidate j.val i < n + 2 ∧ moveInputPosNat n (candidate j.val i) d = j.val) := hb
    rw [markerSourceAt, dite_eq_right hc, ite_eq_right hb, Option.map_none]

private theorem markerSourceExists_logSpace (d : SignType) (i : Fin 3) :
    ComputableInLogSpace (fun p : List Bool × ℕ => decide (markerSourceExists d p.1.length p.2 i))
      (encProd encBits encUnary) encBool := by
  have hw := fst encBits encUnary
  have hj := snd encBits encUnary
  have hcandidate := candidate_logSpace hj i
  have hbounded := hcandidate.unaryLt ((bitsLength.comp' hw).unaryAdd (.const 2))
  have hmoved := (G3SuccessorClause.moveInputPosNat_logSpace d).comp' (hw.pair hcandidate)
  refine (hbounded.bool_and (hmoved.unaryEq hj)).congr_fun fun p => Bool.eq_iff_iff.mpr ?_
  rw [decide_eq_true_eq]
  simp only [markerSourceExists, Bool.and_eq_true, decide_eq_true_eq]

private theorem differentInput_logSpace (expected : Option Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => decide (inputAt p.1 p.2 ≠ expected))
      (encProd encBits encUnary) encBool :=
  (of_finite (encIn := encSilentOption encBool) (fun symbol => decide (symbol ≠ expected))).comp'
    G3SuccessorClause.inputAt_logSpace

open G3TapeWindow (CoreBit coreVal snapshot capture workBit)

/-- Exactly the state, output-summary, and input-head bits start set in the active bank. -/
private def initialCoreBit (atm : MultiTapeATM k Bool State) {r n : ℕ} :
    Fin 3 → CoreBit k r n State :=
  Fin.cases (.state (some atm.toPTM.toNTM.q₀))
    (Fin.cases (.output .empty) fun _ => .input 1)

private noncomputable def initialName (i : Fin 3) : ℕ :=
  (CoreBit.numbering k 0 0 State (initialCoreBit atm i)).val

private theorem initialName_eq (r n : ℕ) (i : Fin 3) :
    initialName atm i = (CoreBit.numbering k r n State (initialCoreBit atm i)).val := by
  fin_cases i <;> simp only [initialName, CoreBit.numbering_apply_val] <;> rfl

private theorem initialName_lt (r n : ℕ) (i : Fin 3) :
    initialName atm i < CoreLength k r n State := by
  rw [initialName_eq atm r n i]
  exact (CoreBit.numbering k r n State (initialCoreBit atm i)).isLt

omit [Fintype State] in
private theorem coreVal_start_iff [DecidableEq State] (word : List Bool) (r : ℕ)
    (b : CoreBit k r word.length State) :
    coreVal false (snapshot r (G3PacedViews.start atm word).view) b = true ↔
      ∃ i, b = initialCoreBit atm i := by
  have hbits : (∃ i : Fin 3, b = initialCoreBit atm i) ↔
      b = .state (some atm.toPTM.toNTM.q₀) ∨ b = .output .empty ∨ b = .input 1 := by
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
    rfl
  rw [hbits]
  cases b <;> simp [coreVal, snapshot, G3PacedViews.start, MultiTapeNTM.initView,
    FiniteCfg.init, capture, Cslib.Turing.BiTape.read_nil, workBit, OutputSummary.ofList, eq_comm,
    Fin.ext_iff]

private theorem initialBit_logSpace {α : Type} {enc : α ↪ List Bool}
    {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => decide (∃ j, i x = initialName atm j)) enc encBool := by
  have h₀ := hi.unaryEq (.const (initialName atm 0))
  have h₁ := hi.unaryEq (.const (initialName atm 1))
  have h₂ := hi.unaryEq (.const (initialName atm 2))
  refine (h₀.bool_or (h₁.bool_or h₂)).congr_fun fun x => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  rfl

open G3NativeGame (initialBank core)
open Cslib.Complexity.G3BankLayout (bankNumbering bankNumbering_core bankNumbering_selector
  bankNumbering_split)

private theorem initialBank_iff [DecidableEq State] (word : List Bool) (r : ℕ)
    (i : Fin (Budget atm word r)) :
    initialBank atm word r i = true ↔ ∃ j, i.val = initialName atm j := by
  let e := bankNumbering (core := CoreLength k r word.length State) (selectors := RowCount atm)
    (count := RawCount (RowCount atm) (ChecksPerRow k r word.length State))
    (width := RawWidth (RowCount atm))
  obtain ⟨slot, rfl⟩ := e.surjective i
  change (match e.symm (e slot) with
    | .inl j => core word r (G3PacedViews.start atm word) j
    | .inr _ => false) = true ↔ ∃ j, (e slot).val = initialName atm j
  rw [Equiv.symm_apply_apply]
  rcases slot with a | b | ⟨q, j⟩
  · let number := CoreBit.numbering k r word.length State
    change coreVal false (snapshot r (G3PacedViews.start atm word).view) (number.symm a) =
      true ↔ ∃ j, a.val = initialName atm j
    rw [coreVal_start_iff]
    exact exists_congr fun j => by
      rw [Equiv.symm_apply_eq, Fin.ext_iff, initialName_eq atm r word.length]
  · change false = true ↔ ∃ j, (e (.inr (.inl b))).val = initialName atm j
    simp only [e, bankNumbering_selector, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj⟩
    have := initialName_lt atm r word.length j
    omega
  · change false = true ↔ ∃ z, (e (.inr (.inr (q, j)))).val = initialName atm z
    simp only [e, bankNumbering_split, Bool.false_eq_true, false_iff]
    rintro ⟨z, hz⟩
    have := initialName_lt atm r word.length z
    omega

private noncomputable def initialPhysicalBit (size i : ℕ) : Bool :=
  if size + 1 ≤ i / 2 then decide (∃ j, i / 2 - (size + 1) = initialName atm j) else false

private theorem initialPhysicalBit_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ =>
      initialPhysicalBit atm (Budget atm p.1 (radius c d p.1)) p.2)
      (encProd encBits encUnary) encBool := by
  have hstart := ((budget_logSpace atm c d).comp' (fst encBits encUnary)).unaryAdd (.const 1)
  have hpair := (snd encBits encUnary).unaryDiv (.const 2)
  exact ite_decide (hstart.unaryLe hpair)
    (initialBit_logSpace atm (hpair.unarySub hstart)) (.const false)

private theorem initialSecondBits_logSpace :
    ComputableInLogSpace (fun word =>
      (List.range (4 * (Budget atm word (radius c d word) + 1))).map
        (initialPhysicalBit atm (Budget atm word (radius c d word)))) encBits encBits :=
  (playerBitCount_logSpace atm c d).mapToBits_range (initialPhysicalBit_logSpace atm c d)

private theorem initialData_iff [DecidableEq State] (word : List Bool) (r m : ℕ)
    (hm : Budget atm word r = m + 1) (j : Cslib.Complexity.G3Clock.Index (2 * m + 1)) :
    G3WriteBlock.initialData (initialBank atm word r ∘ Fin.cast hm.symm) j =
      if m + 2 ≤ j.val then decide (∃ i, j.val - (m + 2) = initialName atm i) else false := by
  by_cases hlo : m + 2 ≤ j.val
  · rw [ite_eq_left hlo, G3WriteBlock.initialData]
    by_cases hhi : j.val < 2 * m + 3
    · rw [dite_eq_left ⟨hlo, hhi⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, initialBank_iff, Fin.val_cast, decide_eq_true_eq]
    · rw [dite_eq_right (fun h => hhi h.2)]
      symm
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨i, hi⟩ := of_decide_eq_true h
      have hcore : CoreLength k r word.length State ≤ Budget atm word r := Nat.le_add_right _ _
      have hb := (initialName_lt atm r word.length i).trans_le hcore
      rw [hm] at hb
      omega
  · rw [ite_eq_right hlo, G3WriteBlock.initialData, dite_eq_right (fun h => hlo h.1)]

open Cslib.Complexity.G3ClockPosition (tabulate tabulate_eq_div_mod)

private theorem tabulate_initialSecondBits [DecidableEq State] (word : List Bool) (r m : ℕ)
    (hm : Budget atm word r = m + 1) :
    tabulate (fun p =>
      G3WriteBlock.initialData (initialBank atm word r ∘ Fin.cast hm.symm) p.1) =
      (List.range (4 * (Budget atm word r + 1))).map
        (initialPhysicalBit atm (Budget atm word r)) := by
  rw [tabulate_eq_div_mod]
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_range, hm]
    omega
  · intro j hj hk
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, initialData_iff atm word r m hm]
    exact congrArg (fun size => initialPhysicalBit atm size j) hm.symm

open G3ClockPosition (Guards clockPosition varIndex)
open G3LossGuard (guardedClock guardedClock_length_le)
open G3WriteBlock (guardEndpoint guardVar initialPosition initialPosition_valid nextGuards)

private theorem initialPosition_length_le {m : ℕ} (step : CNF (Fin (m + 1) ⊕ Fin (m + 1)))
    (bank : Cslib.BitString (m + 1)) (hwidth : ∀ c ∈ step, c.length ≤ 8) :
    let bits := 8 * (m + 2)
    let terms := (2 * m + 4) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
    (encG3Binary (initialPosition step bank)).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  let p := initialPosition step bank
  let bits := 8 * (m + 2)
  let terms := (2 * m + 4) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
  have hbits : p.firstBits.length + p.secondBits.length = bits := by
    simp only [p, bits, initialPosition, Guards.position, clockPosition, tabulate, List.length_ofFn]
    omega
  have hterms (second : Bool) :
      (guardedClock second (guardEndpoint m second) (step.relabel (guardVar second))).length ≤
        terms := by
    calc
      _ ≤ (2 * m + 1 + 3) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (step.relabel (guardVar second)).length :=
        guardedClock_length_le _ _ _
      _ = terms := by
        simp only [terms, CNF.relabel, List.length_map]
  have hfirst : p.firstLoses.length ≤ terms := by
    simpa only [p, initialPosition, Guards.position, nextGuards, clockPosition, CNF.relabel,
      List.length_map] using hterms false
  have hsecond : p.secondLoses.length ≤ terms := by
    simpa only [p, initialPosition, Guards.position, nextGuards, clockPosition, CNF.relabel,
      List.length_map] using hterms true
  have hsize := G3Framing.length_valid_position_le p (initialPosition_valid step bank hwidth)
  dsimp only at hsize
  rw [hbits] at hsize
  have hsum : 2 * p.firstLoses.length + p.secondLoses.length ≤ 3 * terms := by omega
  exact hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsum) _)

end Turing.MultiTapeATM.G3NativeIndex

/-!
## Read a native row slot from its unary address

The six consecutive regions use only additions and comparisons. Within a region,
the existing finite product numbering packs the coordinate fields by quotient
and remainder, so this address does not construct any row or formula.
-/

namespace Cslib.Complexity.G3RowSlot

open G3IndexedRow (Slot Stride slotNumbering)
open Turing.MultiTapeTM ComputableInLogSpace

/-- Region number and offset of a slot in the native clause layout. -/
private structure Address where
  region : ℕ
  offset : ℕ

/-- Both coordinates of a row address are unary counters. -/
private def encAddress : Address ↪ List Bool :=
  ⟨fun a => encProd encUnary encUnary (a.region, a.offset), fun a b hab => by
    have h := (encProd encUnary encUnary).injective hab
    cases a
    cases b
    cases h
    rfl⟩

private def decode (header inputs tapes slot : ℕ) : Address :=
  let headerWrite := header
  let inputRead := headerWrite + header * 2
  let inputWrite := inputRead + inputs
  let workRead := inputWrite + inputs * 4
  let workWrite := workRead + tapes * 2
  if slot < headerWrite then ⟨0, slot⟩
  else if slot < inputRead then ⟨1, slot - headerWrite⟩
  else if slot < inputWrite then ⟨2, slot - inputRead⟩
  else if slot < workRead then ⟨3, slot - inputWrite⟩
  else if slot < workWrite then ⟨4, slot - workRead⟩
  else ⟨5, slot - workWrite⟩

private theorem address_logSpace {α : Type} {enc : α ↪ List Bool} {region offset : α → ℕ}
    (hregion : ComputableInLogSpace region enc encUnary)
    (hoffset : ComputableInLogSpace offset enc encUnary) :
    ComputableInLogSpace (fun x => ⟨region x, offset x⟩) enc encAddress :=
  (hregion.pair hoffset).congr fun _ => rfl

private theorem decode_logSpace {α : Type} {enc : α ↪ List Bool} {header inputs tapes slot : α → ℕ}
    (hh : ComputableInLogSpace header enc encUnary)
    (hi : ComputableInLogSpace inputs enc encUnary)
    (ht : ComputableInLogSpace tapes enc encUnary)
    (hs : ComputableInLogSpace slot enc encUnary) :
    ComputableInLogSpace (fun x => decode (header x) (inputs x) (tapes x) (slot x))
      enc encAddress := by
  have hInputRead := hh.unaryAdd (hh.unaryMul (.const 2))
  let hInputWrite := hInputRead.unaryAdd hi
  let hWorkRead := hInputWrite.unaryAdd (hi.unaryMul (.const 4))
  let hWorkWrite := hWorkRead.unaryAdd (ht.unaryMul (.const 2))
  have h4 := (hs.unaryLt hWorkWrite).ite_decide
    (address_logSpace (.const 4) (hs.unarySub hWorkRead))
    (address_logSpace (.const 5) (hs.unarySub hWorkWrite))
  have h3 := (hs.unaryLt hWorkRead).ite_decide
    (address_logSpace (.const 3) (hs.unarySub hInputWrite)) h4
  have h2 := (hs.unaryLt hInputWrite).ite_decide
    (address_logSpace (.const 2) (hs.unarySub hInputRead)) h3
  have h1 := (hs.unaryLt hInputRead).ite_decide (address_logSpace (.const 1) (hs.unarySub hh)) h2
  exact (hs.unaryLt hh).ite_decide (address_logSpace (.const 0) hs) h1

private abbrev bitIndex (b : Bool) : ℕ := (finTwoEquiv.symm b).val

private theorem bitIndex_lt (b : Bool) : bitIndex b < 2 := (finTwoEquiv.symm b).isLt

private theorem bitIndex_eq_one (b : Bool) : decide (bitIndex b = 1) = b := by
  cases b <;> rfl

private def addressOf {header inputs tapes cells : ℕ} :
    Slot header inputs tapes cells → Address
  | .inl j => ⟨0, j.val⟩
  | .inr (.inl (j, b)) => ⟨1, bitIndex b + 2 * j.val⟩
  | .inr (.inr (.inl j)) => ⟨2, j.val⟩
  | .inr (.inr (.inr (.inl (j, d)))) => ⟨3, d.val + 4 * j.val⟩
  | .inr (.inr (.inr (.inr (.inl (t, b))))) => ⟨4, bitIndex b + 2 * t.val⟩
  | .inr (.inr (.inr (.inr (.inr (t, j, b, d))))) =>
    ⟨5, ((bitIndex d + 2 * bitIndex b) + 4 * j.val) + (cells * 4) * t.val⟩

private theorem decode_slotNumbering {h p k c : ℕ} (s : Slot h p k c) :
    decode h p k (slotNumbering s).val = addressOf s := by
  rcases s with j | ⟨j, b⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, d⟩
  · change decode h p k j.val = ⟨0, j.val⟩
    simp only [decode, ite_eq_left j.isLt]
  · have hj := j.isLt
    have hb : bitIndex b < 2 := (finTwoEquiv.symm b).isLt
    change decode h p k (h + (bitIndex b + 2 * j.val)) = ⟨1, bitIndex b + 2 * j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have hj := j.isLt
    change decode h p k (h + (h * 2 + j.val)) = ⟨2, j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have hj := j.isLt
    have hd := d.isLt
    change decode h p k (h + (h * 2 + (p + (d.val + 4 * j.val)))) = ⟨3, d.val + 4 * j.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · have ht := t.isLt
    have hb : bitIndex b < 2 := (finTwoEquiv.symm b).isLt
    change decode h p k (h + (h * 2 + (p + (p * 4 + (bitIndex b + 2 * t.val))))) =
      ⟨4, bitIndex b + 2 * t.val⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)
  · let offset := ((bitIndex d + 2 * bitIndex b) + 4 * j.val) + (c * 4) * t.val
    change decode h p k (h + (h * 2 + (p + (p * 4 + (k * 2 + offset))))) = ⟨5, offset⟩
    dsimp only [decode]
    split_ifs <;> first | omega | (congr 1; omega)

private theorem unpackWork {k c : ℕ} (t : Fin k) (j : Fin c) (tag direction : Bool) :
    let offset := bitIndex direction + 2 * bitIndex tag + 4 * j.val + (c * 4) * t.val
    offset / 4 / c = t.val ∧ offset / 4 % c = j.val ∧
      offset / 2 % 2 = bitIndex tag ∧ offset % 2 = bitIndex direction := by
  let base := j.val + c * t.val
  let low := bitIndex direction + 2 * bitIndex tag
  let offset := low + 4 * j.val + (c * 4) * t.val
  have hb := bitIndex_lt tag
  have hd := bitIndex_lt direction
  have hl : low < 4 := by dsimp only [low]; omega
  have hshape : offset = low + 4 * base := by dsimp only [offset, base]; ring
  have hquot : offset / 4 = base := by
    rw [hshape, Nat.add_mul_div_left_of_lt _ hl]
  have hbit : offset = bitIndex direction + 2 * (bitIndex tag + 2 * base) := by
    rw [hshape]
    dsimp only [low]
    omega
  change offset / 4 / c = _ ∧ offset / 4 % c = _ ∧ offset / 2 % 2 = _ ∧ offset % 2 = _
  rw [hquot]
  refine ⟨Nat.add_mul_div_left_of_lt t.val j.isLt, Nat.add_mul_mod_of_lt t.val j.isLt, ?_, ?_⟩
  · rw [hbit, Nat.add_mul_div_left_of_lt _ hd, Nat.add_mul_mod_of_lt _ hb]
  · rw [hbit, Nat.add_mul_mod_of_lt _ hd]

end Cslib.Complexity.G3RowSlot

/-!
## Counter sources for the moving marker and bounded work tapes

The input head clamps to the two end markers. In contrast, a work-cell copy
outside the stored window reads blank. An explicit write, including a write
of blank, overrides the old cell only at the old head.
-/

namespace Turing.MultiTapeATM.G3RowFieldsEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (candidate markerSourceAt writeClause)
open G3NativeCompiler (Header HeaderSize headerCoreBit headerNumbering inputSource headSlot
  cellSource)
open G3NativeIndex (candidate_logSpace inWorkWindow inWorkWindow_logSpace
  markerSourceAt_map_val markerSourceExists markerSourceExists_logSpace offsetSlot_map_val
  shiftedIndex shiftedIndex_logSpace writesHere writesHere_iff writesHere_logSpace)
open G3RowSlot (bitIndex)
open G3TapeWindow (CoreBit offsetSlot workBit workCellSource)
open G3ClauseEmitter (write_logSpace)

variable {α : Type} {enc : α ↪ List Bool}

private def markerIndex (move : Option SignType) (n j : ℕ) (i : Fin 3) : Option ℕ :=
  match move with
  | none => if i = 0 then some j else none
  | some d => if markerSourceExists d n j i then some (candidate j i) else none

private theorem markerIndex_eq {k n : ℕ} {State : Type}
    (row : G3NativeRows.Row k State) (j : Fin (n + 2)) (i : Fin 3) :
    (inputSource row j i).map Fin.val = markerIndex
      (row.instruction.map fun entry => entry.action.inputTape) n j.val i := by
  cases h : row.instruction with
  | none =>
    by_cases h0 : i = 0 <;> simp [inputSource, h, markerIndex, h0]
  | some entry =>
    simpa only [inputSource, h, Option.elim_some, Option.map_some, markerIndex] using
      markerSourceAt_map_val entry.action.inputTape j i

private theorem markerIndex_logSpace (move : Option SignType) (i : Fin 3) :
    ComputableInLogSpace (fun x : List Bool × ℕ => markerIndex move x.1.length x.2 i)
      (encProd encBits encUnary) (encSilentOption encUnary) := by
  have hj := snd encBits encUnary
  cases move with
  | none =>
    by_cases h : i = 0
    · simpa only [markerIndex, ite_eq_left h] using optionSome.comp' hj
    · simpa only [markerIndex, ite_eq_right h] using
        (const (encIn := encProd encBits encUnary) (encMid := encSilentOption encUnary) none)
  | some d =>
    exact (markerSourceExists_logSpace d i).ite_decide
      (optionSome.comp' (candidate_logSpace hj i)) (.const none)

private def workSourceIndex (write : Option (Option Bool)) (move : SignType)
    (r j : ℕ) (tag : Bool) : Bool ⊕ ℕ :=
  if writesHere move r j ∧ write.isSome then .inl (workBit (write.getD none) tag)
  else if inWorkWindow move r j then .inr (shiftedIndex move j)
  else .inl false

private theorem workSourceIndex_eq {k r : ℕ} {State : Type}
    (row : G3NativeRows.Row k State) (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
    (cellSource row t j tag).map id Fin.val =
      row.instruction.elim (.inr j.val) fun entry =>
        workSourceIndex (entry.action.workTapes t).1 (entry.action.workTapes t).2 r j.val tag := by
  cases h : row.instruction with
  | none => simp only [cellSource, h, Option.elim_none, Sum.map_inr]
  | some entry =>
    let update := entry.action.workTapes t
    let z := (j.val : ℤ) - r + (update.2 : ℤ)
    have hslot := offsetSlot_map_val update.2 r j.val
    change (offsetSlot r z).map Fin.val = _ at hslot
    simp only [cellSource, h, Option.elim]
    change (match workCellSource r update.1 z with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).map id Fin.val =
        workSourceIndex update.1 update.2 r j.val tag
    let blank : G3TapeWindow.WorkCellSource Bool r := .constant none
    have hcopy : (match (offsetSlot r z).elim blank G3TapeWindow.WorkCellSource.copy with
      | .constant symbol => Sum.inl (workBit symbol tag)
      | .copy i => Sum.inr i).map id (Fin.val : Fin (2 * r + 1) → ℕ) =
        if inWorkWindow update.2 r j.val then .inr (shiftedIndex update.2 j.val)
        else .inl false := by
      by_cases hw : inWorkWindow update.2 r j.val
      · rw [ite_eq_left hw] at hslot ⊢
        cases hs : offsetSlot r z with
        | none =>
          simp only [hs, Option.map_none] at hslot
          cases hslot
        | some i =>
          have hi := Option.some.inj (by simpa only [hs, Option.map_some] using hslot)
          simp only [Option.elim_some, Sum.map_inr, hi]
      · rw [ite_eq_right hw] at hslot ⊢
        cases hs : offsetSlot r z with
        | none => cases tag <;> rfl
        | some i =>
          simp only [hs, Option.map_some] at hslot
          cases hslot
    by_cases hz : writesHere update.2 r j.val
    · have hzero : z = 0 := (writesHere_iff _ _ _).mp hz
      cases hw : update.1 with
      | none =>
        simpa [workCellSource, workSourceIndex, hw] using hcopy
      | some symbol =>
        simp [workCellSource, hzero, workSourceIndex, hz]
    · have hzero : z ≠ 0 := mt (writesHere_iff _ _ _).mpr hz
      cases hw : update.1 <;> simpa [workCellSource, workSourceIndex, hw, hz, hzero] using hcopy

private theorem workWrite_logSpace (write : Option (Option Bool)) (move : SignType) (tag : Bool)
    {r j dst old : α → ℕ} {direction : α → Bool}
    (hr : ComputableInLogSpace r enc encUnary) (hj : ComputableInLogSpace j enc encUnary)
    (hd : ComputableInLogSpace dst enc encUnary) (ho : ComputableInLogSpace old enc encUnary)
    (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace (fun x =>
      writeClause (dst x) (if writesHere move (r x) (j x) ∧ write.isSome then
        .inl (workBit (write.getD none) tag)
      else if inWorkWindow move (r x) (j x) then .inr (old x) else .inl false) (direction x))
      enc (encClause encUnary) := by
  have hcopy := write_logSpace hd ho (.const true) (.const false) hb
  have hblank := write_logSpace hd ho (.const false) (.const false) hb
  have hread := (inWorkWindow_logSpace move hr hj).ite_decide hcopy hblank
  have hwrite := write_logSpace hd ho (.const false) (.const (workBit (write.getD none) tag)) hb
  cases write with
  | none =>
    refine hread.congr_fun fun x => ?_
    by_cases hw : inWorkWindow move (r x) (j x) <;> simp [hw]
  | some symbol =>
    refine ((writesHere_logSpace move hr hj).ite_decide hwrite hread).congr_fun fun x => ?_
    by_cases hz : writesHere move (r x) (j x) <;>
      by_cases hw : inWorkWindow move (r x) (j x) <;> simp [hz, hw]

private theorem headerIndex_eq {k r n : ℕ} {State : Type} [Fintype State]
    (j : Fin (HeaderSize State)) :
    (CoreBit.numbering k r n State (headerCoreBit (headerNumbering.symm j))).val = j.val := by
  generalize he : (headerNumbering (State := State)).symm j = h
  have hj : headerNumbering h = j := by rw [← he, Equiv.apply_symm_apply]
  rw [← hj]
  rcases h with ⟨⟩ | q | s <;> rw [CoreBit.numbering_apply_val] <;> rfl

private def markerName (header j : ℕ) : ℕ := header + j

private theorem markerName_eq {k r n : ℕ} {State : Type} [Fintype State]
    (j : Fin (n + 2)) :
    markerName (HeaderSize State) j.val = (CoreBit.numbering k r n State (.input j)).val := by
  rw [CoreBit.numbering_apply_val]
  change (1 + (Fintype.card (Option State) + Fintype.card OutputSummary)) + j.val =
    1 + (Fintype.card (Option State) + (Fintype.card OutputSummary + j.val))
  omega

private def workName (header inputs cells tape index tag : ℕ) : ℕ :=
  header + (inputs + (tag + 2 * index + (cells * 2) * tape))

private theorem workName_eq {k r n : ℕ} {State : Type} [Fintype State]
    (t : Fin k) (j : Fin (2 * r + 1)) (tag : Bool) :
    workName (HeaderSize State) (n + 2) (2 * r + 1) t.val j.val (bitIndex tag) =
      (CoreBit.numbering k r n State (.work t j tag)).val := by
  rw [CoreBit.numbering_apply_val]
  change (1 + (Fintype.card (Option State) + Fintype.card OutputSummary)) +
      ((n + 2) + (bitIndex tag + 2 * j.val + (2 * r + 1) * 2 * t.val)) =
    1 + (Fintype.card (Option State) + (Fintype.card OutputSummary +
      ((n + 2) + (bitIndex tag + 2 * j.val + (2 * r + 1) * 2 * t.val))))
  omega

private theorem workName_logSpace (header : ℕ) {inputs cells tape index tag : α → ℕ}
    (hp : ComputableInLogSpace inputs enc encUnary) (hc : ComputableInLogSpace cells enc encUnary)
    (ht : ComputableInLogSpace tape enc encUnary) (hj : ComputableInLogSpace index enc encUnary)
    (hb : ComputableInLogSpace tag enc encUnary) :
    ComputableInLogSpace (fun x => workName header (inputs x) (cells x) (tape x) (index x) (tag x))
      enc encUnary :=
  (const header).unaryAdd (hp.unaryAdd ((hb.unaryAdd ((const 2).unaryMul hj)).unaryAdd
    ((hc.unaryMul (.const 2)).unaryMul ht)))

end Turing.MultiTapeATM.G3RowFieldsEmitter

/-!
## Exact guard and write callbacks for a transition row

Header and work-symbol lookups have fixed finite domains once the machine
is fixed. The input guards and marker sources read the original word using
unary positions. Defaults outside a callback's addressed domain do not
become clauses of the game.
-/

namespace Turing.MultiTapeATM.G3RowCallbacks

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (writeClause)
open G3NativeCompiler (HeaderSize headerNumbering requiredHeader requiredInput requiredInput_eq
  writtenHeader)
open G3NativeIndex (differentInput_logSpace)
open G3TapeWindow (workBit)
open G3ClauseEmitter (absent_logSpace select_logSpace write_logSpace)
open G3RowFieldsEmitter (markerIndex markerIndex_logSpace)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable {α : Type} {enc : α ↪ List Bool}

private noncomputable def headerGuardAt (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (i : ℕ) : Option Bool :=
  if h : i < HeaderSize State then requiredHeader atm row (headerNumbering.symm ⟨i, h⟩) else none

private theorem headerGuardAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => headerGuardAt atm row (i x)) enc (encSilentOption encBool) :=
  select_logSpace (fun j _ => requiredHeader atm row (headerNumbering.symm j)) (fun _ => none)
    hi (fun _ => .const _) (.const none)

private noncomputable def headerSourceAt (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) (i : ℕ) : Option Bool :=
  if h : i < HeaderSize State then writtenHeader atm row (headerNumbering.symm ⟨i, h⟩) else none

private theorem headerSourceAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i : α → ℕ} (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => headerSourceAt atm row (i x)) enc (encSilentOption encBool) :=
  select_logSpace (fun j _ => writtenHeader atm row (headerNumbering.symm j)) (fun _ => none)
    hi (fun _ => .const _) (.const none)

private theorem headerWriteAt_logSpace (atm : MultiTapeATM k Bool State)
    (row : G3NativeRows.Row k State) {i src dst : α → ℕ} {direction : α → Bool}
    (hi : ComputableInLogSpace i enc encUnary) (hs : ComputableInLogSpace src enc encUnary)
    (hd : ComputableInLogSpace dst enc encUnary) (hb : ComputableInLogSpace direction enc encBool) :
    ComputableInLogSpace (fun x => writeClause (dst x)
      ((headerSourceAt atm row (i x)).elim (.inr (src x)) Sum.inl) (direction x))
      enc (encClause encUnary) := by
  have ho := headerSourceAt_logSpace atm row hi
  refine (write_logSpace hd hs (absent_logSpace ho) ((optionGetD false).comp' ho) hb).congr_fun
    fun x => ?_
  cases headerSourceAt atm row (i x) <;> rfl

omit [Fintype State] [DecidableEq State] in
private theorem requiredInput_logSpace (row : G3NativeRows.Row k State) :
    ComputableInLogSpace (fun p : List Bool × ℕ => requiredInput p.1 row p.2)
      (encProd encBits encUnary) (encSilentOption encBool) := by
  cases h : row.instruction with
  | none =>
    refine (const none).congr_fun fun _ => ?_
    simp only [requiredInput_eq, h, Option.bind_none]
  | some entry =>
    refine ((differentInput_logSpace entry.input).ite_decide (.const (some false))
      (.const none)).congr_fun fun p => ?_
    by_cases he : inputAt p.1 p.2 = entry.input <;> simp [requiredInput_eq, h, he]

private theorem markerNameAt_logSpace (move : Option SignType) (i : Fin 3)
    {word : α → List Bool} {dst : α → ℕ} {name : α → ℕ → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hd : ComputableInLogSpace dst enc encUnary)
    (hn : ComputableInLogSpace (fun p : α × ℕ => name p.1 p.2) (encProd enc encUnary) encUnary) :
    ComputableInLogSpace (fun x => (markerIndex move (word x).length (dst x) i).map (name x))
      enc (encSilentOption encUnary) := by
  have ho := (markerIndex_logSpace move i).comp' (hw.pair hd)
  have hs := hn.comp' ((ComputableInLogSpace.id (encIn := enc)).pair ((optionGetD 0).comp' ho))
  refine ((absent_logSpace ho).ite (.const none) (optionSome.comp' hs)).congr_fun fun x => ?_
  cases markerIndex move (word x).length (dst x) i <;> rfl

omit [Fintype State] [DecidableEq State] in
private theorem headGuard_logSpace (row : G3NativeRows.Row k State) (t : Fin k)
    {tag : α → Bool} (hb : ComputableInLogSpace tag enc encBool) :
    ComputableInLogSpace
      (fun x => row.instruction.map fun entry => workBit (entry.workTapes t) (tag x))
      enc (encSilentOption encBool) :=
  (of_finite (encIn := encBool) (fun b => row.instruction.map fun entry =>
    workBit (entry.workTapes t) b)).comp' hb

end Turing.MultiTapeATM.G3RowCallbacks

/-!
## Emit the six regions of one native transition-table row

A slot address identifies the field and the relevant literal order.
The physical names are in the old or the new player's bank, independently
of which native instruction the row represents.
-/

namespace Turing.MultiTapeATM.G3RowEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (pin writeClause markerClause)
open G3NativeCompiler (HeaderSize requiredInput)
open G3NativeGame (Budget)
open G3NativeIndex (bankName bankName_logSpace budget_logSpace cellCount_logSpace
  inWorkWindow radius radius_logSpace shiftedIndex shiftedIndex_logSpace writesHere)
open G3ClauseEmitter (marker_logSpace pin_logSpace select_logSpace write_logSpace)
open G3RowCallbacks (headerGuardAt headerGuardAt_logSpace headerSourceAt headerWriteAt_logSpace
  headGuard_logSpace requiredInput_logSpace markerNameAt_logSpace)
open G3RowFieldsEmitter (markerIndex markerName workName workName_logSpace workSourceIndex
  workWrite_logSpace)
open G3RowSlot (Address encAddress bitIndex decode decode_logSpace)
open G3TapeWindow (workBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private abbrev encOffset := encProd encBits encUnary

private noncomputable def nameIn (word : List Bool) (i : ℕ) : ℕ :=
  bankName (Budget atm word (radius c d word)) second i

omit [DecidableEq State] in
private theorem nameIn_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => nameIn atm c d second (word x) (i x)) enc encUnary :=
  bankName_logSpace ((budget_logSpace atm c d).comp' hw) (.const second) hi

private def direction (offset : ℕ) : Bool := decide (offset % 2 = 1)

private theorem direction_logSpace {α : Type} {enc : α ↪ List Bool} {i : α → ℕ}
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => direction (i x)) enc encBool :=
  (hi.unaryMod (.const 2)).unaryEq (.const 1)

private def cells (c d : ℕ) (word : List Bool) : ℕ := 2 * radius c d word + 1

private noncomputable def markerIn (word : List Bool) (j : ℕ) : ℕ :=
  nameIn atm c d second word (markerName (HeaderSize State) j)

omit [DecidableEq State] in
private theorem markerIn_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool}
    {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => markerIn atm c d second (word x) (i x)) enc encUnary :=
  nameIn_logSpace atm c d second hw ((const (HeaderSize State)).unaryAdd hi)

private noncomputable def workIn (word : List Bool) (t j : ℕ) (tag : Bool) : ℕ :=
  nameIn atm c d second word
    (workName (HeaderSize State) (word.length + 2) (cells c d word) t j (bitIndex tag))

omit [DecidableEq State] in
private theorem workIn_logSpace (t : Fin k) (tag : Bool)
    {α : Type} {enc : α ↪ List Bool} {word : α → List Bool} {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => workIn atm c d second (word x) t.val (i x) tag) enc encUnary :=
  nameIn_logSpace atm c d second hw
    (workName_logSpace (HeaderSize State) ((bitsLength.comp' hw).unaryAdd (.const 2))
      ((cellCount_logSpace c d).comp' hw) (.const t.val) hi (.const (bitIndex tag)))

private noncomputable def readWork (row : G3NativeRows.Row k State)
    (word : List Bool) (t : Fin k) (tag : Bool) : Clause ℕ :=
  pin (workIn atm c d (!second) word t.val (radius c d word) tag)
    (row.instruction.map fun entry => workBit (entry.workTapes t) tag)

omit [DecidableEq State] in
private theorem readWork_logSpace (row : G3NativeRows.Row k State) (t : Fin k) (tag : Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => readWork atm c d second row p.1 t tag)
      encOffset (encClause encUnary) :=
  let hw := fst encBits encUnary
  pin_logSpace (workIn_logSpace atm c d (!second) t tag hw ((radius_logSpace c d).comp' hw))
    (headGuard_logSpace row t (.const tag))

private noncomputable def writeWork (row : G3NativeRows.Row k State)
    (word : List Bool) (offset : ℕ) (t : Fin k) (tag : Bool) : Clause ℕ :=
  let j := offset / 4 % cells c d word
  let old := fun i => workIn atm c d (!second) word t.val i tag
  let src := row.instruction.elim (.inr j) fun entry =>
    workSourceIndex (entry.action.workTapes t).1 (entry.action.workTapes t).2
      (radius c d word) j tag
  writeClause (workIn atm c d second word t.val j tag) (src.map id old) (direction offset)

private theorem map_workSourceIndex (name : ℕ → ℕ) (write : Option (Option Bool)) (move : SignType)
    (r j : ℕ) (tag : Bool) :
    (workSourceIndex write move r j tag).map id name =
      if writesHere move r j ∧ write.isSome then .inl (workBit (write.getD none) tag)
      else if inWorkWindow move r j then .inr (name (shiftedIndex move j)) else .inl false := by
  unfold workSourceIndex
  by_cases hw : writesHere move r j ∧ write.isSome
  · simp only [ite_eq_left hw, Sum.map_inl, id_eq]
  · simp only [ite_eq_right hw]
    by_cases hr : inWorkWindow move r j
    · simp only [ite_eq_left hr, Sum.map_inr]
    · simp only [ite_eq_right hr, Sum.map_inl, id_eq]

omit [DecidableEq State] in
private theorem writeWork_logSpace (row : G3NativeRows.Row k State) (t : Fin k) (tag : Bool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => writeWork atm c d second row p.1 p.2 t tag)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hs := snd encBits encUnary
  have hc := (cellCount_logSpace c d).comp' hw
  have hr := (radius_logSpace c d).comp' hw
  have hj := (hs.unaryDiv (.const 4)).unaryMod hc
  have hb := direction_logSpace hs
  have hd := workIn_logSpace atm c d second t tag hw hj
  cases h : row.instruction with
  | none =>
    have ho := workIn_logSpace atm c d (!second) t tag hw hj
    refine (write_logSpace hd ho (.const true) (.const false) hb).congr_fun fun _ => ?_
    simp only [writeWork, h, Option.elim_none, Sum.map_inr, ite_true, cells]
  | some entry =>
    let update := entry.action.workTapes t
    have ho := workIn_logSpace atm c d (!second) t tag hw (shiftedIndex_logSpace update.2 hj)
    refine (workWrite_logSpace update.1 update.2 tag hr hj hd ho hb).congr_fun fun _ => ?_
    simp only [writeWork, h, Option.elim_some, map_workSourceIndex, update, cells]

private noncomputable def rowRegion (row : G3NativeRows.Row k State) (region : Fin 6)
    (p : List Bool × ℕ) : Clause ℕ :=
  let word := p.1
  let off := p.2
  match region.val with
  | 0 => pin (nameIn atm c d (!second) word off) (headerGuardAt atm row off)
  | 1 =>
    let j := off / 2
    writeClause (nameIn atm c d second word j)
      ((headerSourceAt atm row j).elim (.inr (nameIn atm c d (!second) word j)) Sum.inl)
      (direction off)
  | 2 => pin (markerIn atm c d (!second) word off) (requiredInput word row off)
  | 3 =>
    let j := off / 4
    let incoming := fun i =>
      (markerIndex (row.instruction.map fun entry => entry.action.inputTape) word.length j i).map
        (markerIn atm c d (!second) word)
    markerClause (markerIn atm c d second word j) incoming ⟨off % 4, Nat.mod_lt _ (by decide)⟩
  | 4 =>
    if h : off / 2 < k then readWork atm c d second row word ⟨off / 2, h⟩ (direction off) else []
  | _ =>
    if h : off / 4 / cells c d word < k then
      writeWork atm c d second row word off ⟨off / 4 / cells c d word, h⟩ (direction (off / 2))
    else []

private theorem applyBool {V : Type} (f : Bool → V) (b : Bool) :
    f b = if b then f true else f false := by
  cases b <;> rfl

private theorem rowRegion_logSpace (row : G3NativeRows.Row k State) (i : Fin 6) :
    ComputableInLogSpace (rowRegion atm c d second row i) encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hs := snd encBits encUnary
  have h2 := hs.unaryDiv (.const 2)
  have h4 := hs.unaryDiv (.const 4)
  have hb := direction_logSpace hs
  fin_cases i
  · exact pin_logSpace (nameIn_logSpace atm c d (!second) hw hs) (headerGuardAt_logSpace atm row hs)
  · exact headerWriteAt_logSpace atm row h2 (nameIn_logSpace atm c d (!second) hw h2)
      (nameIn_logSpace atm c d second hw h2) hb
  · exact pin_logSpace (markerIn_logSpace atm c d (!second) hw hs) (requiredInput_logSpace row)
  · have hd := markerIn_logSpace atm c d second hw h4
    have ho := markerIn_logSpace atm c d (!second) (hw.comp' (fst encOffset encUnary))
      (snd encOffset encUnary)
    have hincoming j := markerNameAt_logSpace
      (name := fun (p : List Bool × ℕ) j => markerIn atm c d (!second) p.1 j)
      (row.instruction.map fun entry => entry.action.inputTape) j hw h4 ho
    refine (select_logSpace _ (fun _ => []) (hs.unaryMod (.const 4))
      (fun j => marker_logSpace hd hincoming j) (.const [])).congr_fun fun x => ?_
    exact (dite_eq_left (Nat.mod_lt x.2 (by decide : 0 < 4))).symm
  · exact select_logSpace _ (fun _ => []) h2 (fun t =>
      (hb.ite (readWork_logSpace atm c d second row t true)
        (readWork_logSpace atm c d second row t false)).congr_fun
        fun x => applyBool (readWork atm c d second row x.1 t) (direction x.2)) (.const [])
  · have ht := h4.unaryDiv ((cellCount_logSpace c d).comp' hw)
    exact select_logSpace _ (fun _ => []) ht (fun t =>
      ((direction_logSpace h2).ite (writeWork_logSpace atm c d second row t true)
        (writeWork_logSpace atm c d second row t false)).congr_fun
        fun x => applyBool (writeWork atm c d second row x.1 x.2 t)
          (direction (x.2 / 2))) (.const [])

private noncomputable def rowAt (row : G3NativeRows.Row k State) (word : List Bool) (slot : ℕ) :
    Clause ℕ :=
  let address := decode (HeaderSize State) (word.length + 2) k slot
  if h : address.region < 6 then
    rowRegion atm c d second row ⟨address.region, h⟩ (word, address.offset)
  else []

private theorem rowAt_logSpace (row : G3NativeRows.Row k State) :
    ComputableInLogSpace (fun p : List Bool × ℕ => rowAt atm c d second row p.1 p.2)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hj := snd encBits encUnary
  have hp := (bitsLength.comp' hw).unaryAdd (.const 2)
  let addr := fun p : List Bool × ℕ => decode (HeaderSize State) (p.1.length + 2) k p.2
  have ha := decode_logSpace (.const (HeaderSize State)) hp (.const k) hj
  have hpair : ComputableInLogSpace (fun p => ((addr p).region, (addr p).offset)) encOffset
      (encProd encUnary encUnary) := ha.congr fun _ => rfl
  exact select_logSpace _ (fun _ => []) hpair.fst'
    (fun i => (rowRegion_logSpace atm c d second row i).comp' (hw.pair hpair.snd')) (.const [])

end Turing.MultiTapeATM.G3RowEmitter

/-!
## Exactness of the addressed row writer

Each numeric slot has the same clause, in the same occurrence order, as
the corresponding slot in the finite transition table used by the game proof.
-/

namespace Turing.MultiTapeATM.G3RowEmitterCorrect

open MultiTapeTM
open Cslib.Complexity Cslib.Logic.PL
open G3IndexedRow (Fields Slot clauseAt markerClause pin slotNumbering tautology writeClause)
open G3NativeCompiler (HeaderSize compileRow coreFields headSlot)
open G3NativeIndex (radius)
open G3RowCallbacks (headerGuardAt headerSourceAt)
open G3RowEmitter (cells direction markerIn nameIn readWork rowAt rowRegion workIn writeWork)
open G3RowFieldsEmitter (headerIndex_eq markerIndex_eq markerName markerName_eq workName
  workName_eq workSourceIndex_eq)
open G3RowSlot (addressOf bitIndex bitIndex_eq_one bitIndex_lt decode_slotNumbering unpackWork)
open G3TapeWindow (CoreBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private noncomputable def physicalFields (word : List Bool) :
    Fields ℕ (HeaderSize State) (word.length + 2) k (cells c d word) where
  headerBit i := nameIn atm c d second word i.val
  markerBit i := markerIn atm c d second word i.val
  workBit t j b := workIn atm c d second word t.val j.val b

omit [DecidableEq State] in
private theorem physicalFields_eq (word : List Bool) :
    physicalFields atm c d second word =
      coreFields (k := k) (r := radius c d word) (n := word.length)
        (fun v : CoreBit k (radius c d word) word.length State =>
          nameIn atm c d second word
            (CoreBit.numbering k (radius c d word) word.length State v).val) := by
  unfold physicalFields coreFields
  congr 1
  · funext i
    exact congrArg (nameIn atm c d second word)
      (headerIndex_eq (k := k) (r := radius c d word) (n := word.length) (State := State) i).symm
  · funext j
    rw [markerIn, markerName_eq]
  · funext t j b
    change Fin (2 * radius c d word + 1) at j
    exact congrArg (nameIn atm c d second word)
      (workName_eq (r := radius c d word) (n := word.length) (State := State) t j b)

private theorem unpackDirection (i : ℕ) (b : Bool) :
    (bitIndex b + 2 * i) / 2 = i ∧ direction (bitIndex b + 2 * i) = b := by
  refine ⟨Nat.add_mul_div_left_of_lt _ (bitIndex_lt b), ?_⟩
  rw [direction, Nat.add_mul_mod_of_lt _ (bitIndex_lt b), bitIndex_eq_one]

private theorem rowAt_eq (row : G3NativeRows.Row k State) (word : List Bool)
    (s : Slot (HeaderSize State) (word.length + 2) k (cells c d word)) :
    rowAt atm c d second row word (slotNumbering s).val =
      clauseAt (physicalFields atm c d (!second) word) (physicalFields atm c d second word)
        (headSlot (radius c d word)) (compileRow atm word (radius c d word) row) s := by
  rw [rowAt, decode_slotNumbering]
  rcases s with j | ⟨j, b⟩ | j | ⟨j, b⟩ | ⟨t, b⟩ | ⟨t, j, b, e⟩
  · simp [addressOf, rowRegion, physicalFields, clauseAt, compileRow, headerGuardAt, j.isLt]
  · have ⟨hj, hb⟩ := unpackDirection j.val b
    simp only [addressOf, show 1 < 6 by decide, dite_eq_left, rowRegion, hj, hb, clauseAt,
      physicalFields, compileRow, headerSourceAt, j.isLt]
    cases G3NativeCompiler.writtenHeader atm row
      (G3NativeCompiler.headerNumbering.symm j) <;> rfl
  · rfl
  · have hj := Nat.add_mul_div_left_of_lt j.val b.isLt
    have hb := Nat.add_mul_mod_of_lt j.val b.isLt
    simp only [addressOf, show 3 < 6 by decide, dite_eq_left, rowRegion, hj, hb, clauseAt,
      physicalFields, compileRow]
    congr 1
    funext i
    rw [← markerIndex_eq row j i, Option.map_map]
    rfl
  · have ⟨ht, hb⟩ := unpackDirection t.val b
    simp only [addressOf, show 4 < 6 by decide, dite_eq_left, rowRegion, ht, hb, t.isLt,
      clauseAt, physicalFields, compileRow, readWork]
  · have h := unpackWork t j b e
    let off := bitIndex e + 2 * bitIndex b + 4 * j.val + (cells c d word * 4) * t.val
    have hoff : bitIndex e + 2 * bitIndex b + 4 * j.val + (cells c d word * 4) * t.val = off := rfl
    have ht : off / 4 / cells c d word = t.val := h.1
    have hj : off / 4 % cells c d word = j.val := h.2.1
    have hb : direction (off / 2) = b := by rw [direction, h.2.2.1, bitIndex_eq_one]
    have he : direction off = e := by rw [direction, h.2.2.2, bitIndex_eq_one]
    simp only [addressOf, show 5 < 6 by decide, dite_eq_left, rowRegion, hoff,
      ht, hj, hb, he, t.isLt, writeWork, clauseAt, physicalFields, compileRow]
    rw [← workSourceIndex_eq row t j b]
    cases G3NativeCompiler.cellSource row t j b <;> rfl

omit [Fintype State] [DecidableEq State] in
private theorem clauseAt_relabel {V W : Type} {h p k' m : ℕ}
    (old new : Fields V h p k' m) (name : V → W)
    (mapped : Fields V h p k' m → Fields W h p k' m)
    (hm : ∀ a, mapped a =
      ⟨name ∘ a.headerBit, name ∘ a.markerBit, fun t j b => name (a.workBit t j b)⟩)
    (head : Fin m) (row : G3IndexedRow.Row h p k' m) (s : Slot h p k' m) :
    (clauseAt old new head row s).relabel name = clauseAt (mapped old) (mapped new) head row s := by
  rw [hm old, hm new]
  rcases s with j | ⟨j, b⟩ | j | ⟨j, d⟩ | ⟨t, b⟩ | ⟨t, j, b, e⟩ <;> simp only [clauseAt]
  · cases row.headerGuard j <;> rfl
  · cases row.headerSource j <;> cases b <;> rfl
  · cases row.inputGuard j <;> rfl
  · refine Fin.cases ?_ (fun i => ?_) d
    · simp only [markerClause, Fin.cases_zero, Clause.relabel, List.map_cons, List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp only [Function.comp_apply]
      cases row.markerSource j i <;> rfl
    · simp only [markerClause, Fin.cases_succ]
      cases row.markerSource j i <;> rfl
  · cases row.headGuard t b <;> rfl
  · cases row.cellSource t j b <;> cases e <;> rfl

end Turing.MultiTapeATM.G3RowEmitterCorrect

/-!
## Numeric addresses for the selector clause and guarded row checks

Clause zero activates at least one selector. Each subsequent address
selects one row and one of its fixed-stride slots. The selector added
to that clause refers to the same row for every slot.
-/

namespace Turing.MultiTapeATM.G3RawEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3ClauseEmitter (select_logSpace)
open G3IndexedRow (Fields Slot slotNumbering)
open G3NativeCompiler (HeaderSize compileRow coreFields headSlot)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount table)
open G3NativeIndex (address_guardedGrid coreLength_logSpace radius rawCount_logSpace
  rawFormula_getElem?_grid rawFormula_getElem?_zero tableRow tableRow_logSpace tableSlot
  tableSlot_logSpace)
open G3OrderedEmitter (rawAt)
open G3RowEmitter (encOffset nameIn nameIn_logSpace rowAt rowAt_logSpace)
open G3RowEmitterCorrect (clauseAt_relabel physicalFields_eq rowAt_eq)
open G3SuccessorCompiler (RawCount rawFormula)
open G3TapeWindow (CoreBit)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ) (second : Bool)

private noncomputable def selectorName (word : List Bool) (i : ℕ) : ℕ :=
  nameIn atm c d second word (CoreLength k (radius c d word) word.length State + i)

omit [DecidableEq State] in
private theorem selectorName_logSpace {α : Type} {enc : α ↪ List Bool} {word : α → List Bool}
    {i : α → ℕ}
    (hw : ComputableInLogSpace word enc encBits) (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => selectorName atm c d second (word x) (i x)) enc encUnary :=
  nameIn_logSpace atm c d second hw
    (((coreLength_logSpace (k := k) (State := State) c d).comp' hw).unaryAdd hi)

private noncomputable def rawName (word : List Bool) :
    (Fin (CoreLength k (radius c d word) word.length State) ⊕
      Fin (CoreLength k (radius c d word) word.length State)) ⊕ Fin (RowCount atm) → ℕ
  | .inl (.inl i) => nameIn atm c d (!second) word i.val
  | .inl (.inr i) => nameIn atm c d second word i.val
  | .inr i => selectorName atm c d second word i.val

private noncomputable def numericRawAt (word : List Bool) (q : ℕ) : Clause ℕ :=
  if q = 0 then (List.range (RowCount atm)).map fun i => (selectorName atm c d second word i, true)
  else
    let stride := ChecksPerRow k (radius c d word) word.length State
    let i := tableRow stride q
    if h : i < RowCount atm then
      (selectorName atm c d second word i, false) ::
        rowAt atm c d second ((G3NativeRows.rows atm)[i]) word (tableSlot stride q)
    else []

private theorem numericRawAt_logSpace :
    ComputableInLogSpace (fun p : List Bool × ℕ => numericRawAt atm c d second p.1 p.2)
      encOffset (encClause encUnary) := by
  have hw := fst encBits encUnary
  have hq := snd encBits encUnary
  have hi := tableRow_logSpace (k := k) (State := State) c d
  have hs := tableSlot_logSpace (k := k) (State := State) c d
  let e := encProd encOffset encUnary
  have hsel := selectorName_logSpace atm c d second
    (hw.comp' (fst encOffset encUnary)) (snd encOffset encUnary)
  have h0 := map_range_const (RowCount atm)
    (hsel.pair (const (encIn := e) (encMid := encBool) true))
  have hbranch : ∀ i : Fin (RowCount atm), ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        (selectorName atm c d second p.1
          (tableRow (ChecksPerRow k (radius c d p.1) p.1.length State) p.2), false) ::
          rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) p.1
            (tableSlot (ChecksPerRow k (radius c d p.1) p.1.length State) p.2))
      encOffset (encClause encUnary) := fun i =>
    ((selectorName_logSpace atm c d second hw hi).pair (.const false)).listCons
      ((rowAt_logSpace atm c d second ((G3NativeRows.rows atm)[i.val])).comp' (hw.pair hs))
  have hgrid := select_logSpace _ (fun _ => []) hi hbranch (.const [])
  exact (hq.unaryEq (.const 0)).ite_decide h0 hgrid

private theorem table_relabel_eq (word : List Bool) (i : Fin (RowCount atm))
    (s : Fin (ChecksPerRow k (radius c d word) word.length State)) :
    ((table atm word (radius c d word) i s).relabel (rawName atm c d second word ∘ Sum.inl)) =
      rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word s.val := by
  let r := radius c d word
  let n := word.length
  let V := Fin (CoreLength k r n State) ⊕ Fin (CoreLength k r n State)
  let number := CoreBit.numbering k r n State
  let label := rawName atm c d second word ∘ Sum.inl
  let lhs := coreFields (V := V) (Sum.inl ∘ number)
  let rhs := coreFields (V := V) (Sum.inr ∘ number)
  let mapFields (a : Fields V (HeaderSize State) (n + 2) k (2 * r + 1)) :
      Fields ℕ (HeaderSize State) (n + 2) k (2 * r + 1) :=
    ⟨label ∘ a.headerBit, label ∘ a.markerBit, fun t j b => label (a.workBit t j b)⟩
  let row := compileRow atm word r ((G3NativeRows.rows atm)[i.val])
  let addresses : Slot (HeaderSize State) (n + 2) k (2 * r + 1) ≃
      Fin (ChecksPerRow k r n State) := slotNumbering
  let slot := addresses.symm s
  change ((G3IndexedRow.clauseAt lhs rhs (headSlot r) row slot).relabel label) = _
  rw [clauseAt_relabel lhs rhs label mapFields (fun _ => rfl)]
  have ho : mapFields lhs = G3RowEmitterCorrect.physicalFields atm c d (!second) word :=
    (physicalFields_eq atm c d (!second) word).symm
  have hn : mapFields rhs = G3RowEmitterCorrect.physicalFields atm c d second word :=
    (physicalFields_eq atm c d second word).symm
  rw [ho, hn]
  calc
    _ = rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word (addresses slot).val :=
      (rowAt_eq atm c d second ((G3NativeRows.rows atm)[i.val]) word slot).symm
    _ = _ := congrArg (fun t => rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word t.val)
      (addresses.apply_symm_apply s)

private theorem numericRawAt_eq (word : List Bool) (q : ℕ)
    (hq : q < RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State)) :
    numericRawAt atm c d second word q =
      (rawAt (rawFormula (table atm word (radius c d word))) q).relabel
        (rawName atm c d second word) := by
  cases q with
  | zero =>
    rw [numericRawAt, ite_eq_left (rfl : (0 : ℕ) = 0), rawAt, List.getD_eq_getElem?_getD,
      rawFormula_getElem?_zero, Option.getD_some, Clause.relabel, List.map_ofFn]
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  | succ q =>
    let stride := ChecksPerRow k (radius c d word) word.length State
    have hq' : q < RowCount atm * stride := by change q + 1 < 1 + RowCount atm * stride at hq; omega
    let grid : Fin (RowCount atm * stride) := ⟨q, hq'⟩
    let ij : Fin (RowCount atm) × Fin stride := finProdFinEquiv.symm grid
    have ha := address_guardedGrid grid
    have hr : tableRow stride (q + 1) < RowCount atm := ha.1 ▸ ij.1.isLt
    have hrow : (⟨tableRow stride (q + 1), hr⟩ : Fin (RowCount atm)) = ij.1 := Fin.ext ha.1.symm
    have hslot : ij.2.val = tableSlot stride (q + 1) := ha.2
    have hget : (rawFormula (table atm word (radius c d word)))[q + 1]? =
        some ((Sum.inr ij.1, false) ::
          (table atm word (radius c d word) ij.1 ij.2).relabel Sum.inl) :=
      rawFormula_getElem?_grid (table atm word (radius c d word)) grid
    rw [numericRawAt, ite_eq_right (Nat.succ_ne_zero q), dite_eq_left hr,
      rawAt, List.getD_eq_getElem?_getD, hget, Option.getD_some, Clause.relabel, List.map_cons]
    change _ = (selectorName atm c d second word ij.1.val, false) ::
      (((table atm word (radius c d word) ij.1 ij.2).relabel Sum.inl).relabel
        (rawName atm c d second word))
    rw [Clause.relabel_comp, table_relabel_eq]
    let guarded (i : Fin (RowCount atm)) (s : ℕ) :=
      (selectorName atm c d second word i.val, false) ::
        rowAt atm c d second ((G3NativeRows.rows atm)[i.val]) word s
    change guarded ⟨tableRow stride (q + 1), hr⟩ (tableSlot stride (q + 1)) = guarded ij.1 ij.2.val
    rw [hrow, hslot]

end Turing.MultiTapeATM.G3RawEmitter

/-!
## Binary output of the constructed G₃ game

A word determines the two initial banks, the clock constraints for each
player, and the guarded successor constraints. The indices inside the
writer are unary counters; the resulting instance uses binary names and
the public record framing.
-/

namespace Turing.MultiTapeATM.G3GameEmitter

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3ClockEmitter (emitClock emitClock_eq_illDNF illDNF_logSpace)
open G3Framing (position_logSpace)
open G3GuardEmitter (guardTerms guardTerms_logSpace)
open G3LossEmitter (formulaNegate_logSpace guardPrepend_logSpace splitFormula_logSpace)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount)
open G3NativeIndex (budget_logSpace coreLength_logSpace initialPhysicalBit
  initialSecondBits_logSpace playerBitCount_logSpace radius rawCount_logSpace splitIndex
  splitIndex_logSpace)
open G3RawEmitter (numericRawAt numericRawAt_logSpace)
open G3RowEmitter (encOffset nameIn nameIn_logSpace)
open G3SuccessorCompiler (RawCount RawWidth bankLength_positive)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private noncomputable abbrev RawSize (word : List Bool) :=
  RawCount (RowCount atm) (ChecksPerRow k (radius c d word) word.length State)

private noncomputable def lastPair (word : List Bool) : ℕ :=
  Budget atm word (radius c d word) - 1

omit [DecidableEq State] in
private theorem lastPair_succ (word : List Bool) :
    lastPair atm c d word + 1 = Budget atm word (radius c d word) :=
  Nat.sub_add_cancel (show 0 < Budget atm word (radius c d word) from bankLength_positive)

omit [DecidableEq State] in
private theorem lastPair_logSpace :
    ComputableInLogSpace (lastPair atm c d) encBits encUnary :=
  (budget_logSpace atm c d).unarySub (.const 1)

private noncomputable def freshAt (second : Bool) (word : List Bool) (q i : ℕ) : ℕ :=
  nameIn atm c d second word
    (if q < RawSize atm c d word ∧ i < RawWidth (RowCount atm) then
      splitIndex (CoreLength k (radius c d word) word.length State)
        (RowCount atm) (RawWidth (RowCount atm)) q i
    else 0)

omit [DecidableEq State] in
private theorem freshAt_logSpace (second : Bool) :
    ComputableInLogSpace (fun p : (List Bool × ℕ) × ℕ => freshAt atm c d second p.1.1 p.1.2 p.2)
      (encProd encOffset encUnary) encUnary := by
  have hp := fst encOffset encUnary
  have hw := hp.fst'
  have hq := hp.snd'
  have hi := snd encOffset encUnary
  have hc := (coreLength_logSpace (k := k) (State := State) c d).comp' hw
  have hb := (rawCount_logSpace atm c d).comp' hw
  have hf := splitIndex_logSpace (RowCount atm) (RawWidth (RowCount atm)) hc hq hi
  have ht := (hq.unaryLt hb).bool_and (hi.unaryLt (.const (RawWidth (RowCount atm))))
  refine nameIn_logSpace atm c d second hw ((ht.ite hf (.const 0)).congr_fun fun x => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private noncomputable def numericStep (second : Bool) (word : List Bool) : CNF ℕ :=
  (List.range (RawSize atm c d word)).flatMap fun q =>
    Clause.split3 (freshAt atm c d second word q) 0 (numericRawAt atm c d second word q)

private theorem numericStep_logSpace (second : Bool) :
    ComputableInLogSpace (numericStep atm c d second) encBits (encCNFOver encUnary) := by
  unfold numericStep
  exact splitFormula_logSpace (count := RawSize atm c d)
    (raw := fun p => numericRawAt atm c d second p.1 p.2)
    (fresh := fun p => freshAt atm c d second p.1.1 p.1.2 p.2)
    (rawCount_logSpace atm c d) (numericRawAt_logSpace atm c d second)
    (freshAt_logSpace atm c d second)

private noncomputable def numericLoss (second : Bool) (word : List Bool) : DNF ℕ :=
  emitClock second (2 * lastPair atm c d word + 1) ++
    (guardTerms second (lastPair atm c d word)).flatMap fun t =>
      (CNF.negate (numericStep atm c d second word)).map (t ++ ·)

private theorem numericLoss_logSpace (second : Bool) :
    ComputableInLogSpace (numericLoss atm c d second) encBits (encDNFOver encNat) := by
  have hm := lastPair_logSpace atm c d
  have hr := ((const 2).unaryMul hm).unaryAdd (.const 1)
  have hclock := ((illDNF_logSpace second).comp' hr).congr_fun fun word =>
    emitClock_eq_illDNF second (2 * lastPair atm c d word + 1)
  have hguard := (guardTerms_logSpace second).comp' hm
  exact hclock.listAppend (guardPrepend_logSpace hguard
    (formulaNegate_logSpace (numericStep_logSpace atm c d second)))

private noncomputable def emitGame (word : List Bool) : G3Instance where
  secondToMove := false
  firstBits := List.replicate (4 * (Budget atm word (radius c d word) + 1)) false
  secondBits := (List.range (4 * (Budget atm word (radius c d word) + 1))).map
    (initialPhysicalBit atm (Budget atm word (radius c d word)))
  firstLoses := numericLoss atm c d false word
  secondLoses := numericLoss atm c d true word

private theorem emitGame_logSpace : ComputableInLogSpace (emitGame atm c d) encBits encG3Binary :=
  position_logSpace (.const false) ((playerBitCount_logSpace atm c d).bitsReplicate (.const false))
    (initialSecondBits_logSpace atm c d) (numericLoss_logSpace atm c d false)
    (numericLoss_logSpace atm c d true)

end Turing.MultiTapeATM.G3GameEmitter

/-!
## Exact binary compiler for the semantic G₃ construction

The numeric writer agrees with the game constructor on every field,
including the order of the clauses, split links, and literal occurrences.
Thus the logspace machine outputs the actual game used by the winning
position proof, not another encoding of an evaluation-equivalent formula.
-/

namespace Turing.MultiTapeATM.G3GameEmitterCorrect

open MultiTapeTM ComputableInLogSpace
open Cslib.Complexity Cslib.Logic.PL
open G3BankLayout (FormulaBit compactName bankNumbering_core bankNumbering_selector
  bankNumbering_split)
open G3ClockEmitter (emitClock_eq_illDNF)
open G3ClockPosition (Guards clockPosition tabulate varIndex)
open G3GameEmitter (RawSize emitGame emitGame_logSpace freshAt lastPair lastPair_succ numericLoss
  numericStep)
open G3GuardEmitter (guardTerms_eq)
open G3LossEmitter (relabelLoss_eq splitAt_relabel_eq)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount initialBank
  initialPositionOfPositive instanceFromView instanceFromView_mem_iff table)
open G3NativeIndex (guardVar_name radius tabulate_initialSecondBits)
open G3OrderedEmitter (to3CNF_eq_flatMap_splitAt)
open G3RawEmitter (numericRawAt_eq rawName selectorName)
open G3RowEmitter (nameIn)
open G3SuccessorCompiler (RawWidth bankLength_positive length_rawFormula nextFormula rawFormula)
open G3WriteBlock (guardEndpoint guardVar initialPosition nextGuards)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private noncomputable abbrev core (word : List Bool) :=
  CoreLength k (radius c d word) word.length State

private noncomputable def place (word : List Bool) (second : Bool) :
    FormulaBit (core (k := k) (State := State) c d word) (RowCount atm) → ℕ :=
  let cast := Fin.cast (lastPair_succ atm c d word).symm
  fun v => varIndex (guardVar second
    (Sum.map cast cast (compactName (count := RawSize atm c d word)
      (width := RawWidth (RowCount atm)) bankLength_positive v)))

omit [DecidableEq State] in
private theorem place_raw (word : List Bool) (second : Bool)
    (v : (Fin (core (k := k) (State := State) c d word) ⊕
      Fin (core (k := k) (State := State) c d word)) ⊕ Fin (RowCount atm)) :
    place atm c d word second (.inl v) = rawName atm c d second word v := by
  rcases v with (i | i) | i <;>
    simp only [place, compactName, Sum.map_inl, Sum.map_inr, guardVar_name, Sum.elim_inl,
      Sum.elim_inr, lastPair_succ, Fin.val_cast, bankNumbering_core, bankNumbering_selector,
      rawName, selectorName, nameIn]

omit [DecidableEq State] in
private theorem place_fresh (word : List Bool) (second : Bool) (q i : ℕ) :
    place atm c d word second (.inr (q, i)) = freshAt atm c d second word q i := by
  by_cases h : q < RawSize atm c d word ∧ i < RawWidth (RowCount atm)
  · simp only [place, compactName, dite_eq_left h, Sum.map_inr, guardVar_name, Sum.elim_inr,
      lastPair_succ, Fin.val_cast, bankNumbering_split, freshAt, ite_eq_left h, nameIn,
      G3NativeIndex.splitIndex]
  · simp only [place, compactName, dite_eq_right h, Sum.map_inr, guardVar_name, Sum.elim_inr,
      lastPair_succ, Fin.val_cast, freshAt, ite_eq_right h, nameIn]

private theorem numericStep_eq (word : List Bool) (second : Bool) :
    numericStep atm c d second word =
      (rawFormula (table atm word (radius c d word))).to3CNF.relabel
        (place atm c d word second) := by
  let φ := rawFormula (table atm word (radius c d word))
  have hlen : φ.length = RawSize atm c d word := length_rawFormula _
  change _ = φ.to3CNF.relabel _
  rw [numericStep, ← hlen, to3CNF_eq_flatMap_splitAt, CNF.relabel, List.map_flatMap]
  apply List.flatMap_congr
  intro q hq
  have hb : q < RawSize atm c d word := hlen ▸ List.mem_range.mp hq
  have hname : place atm c d word second ∘ Sum.inl = rawName atm c d second word :=
    funext (place_raw atm c d word second)
  have hfresh :
      (fun i => place atm c d word second (.inr (q, i))) = freshAt atm c d second word q :=
    funext (place_fresh atm c d word second q)
  rw [splitAt_relabel_eq, hname, hfresh, numericRawAt_eq atm c d second word q hb]

private noncomputable def castNext (word : List Bool) :
    CNF (Fin (lastPair atm c d word + 1) ⊕ Fin (lastPair atm c d word + 1)) :=
  let cast := Fin.cast (lastPair_succ atm c d word).symm
  (G3NativeGame.next atm word (radius c d word)).relabel (Sum.map cast cast)

private theorem numericStep_eq_castNext (word : List Bool) (second : Bool) :
    numericStep atm c d second word =
      ((castNext atm c d word).relabel (guardVar second)).relabel varIndex := by
  rw [numericStep_eq, castNext, G3NativeGame.next, nextFormula]
  simp only [CNF.relabel_comp]
  rfl

private theorem numericLoss_eq (word : List Bool) (second : Bool) :
    numericLoss atm c d second word =
      CNF.relabel varIndex (G3LossGuard.guardedClock second
        (guardEndpoint (lastPair atm c d word) second)
        ((castNext atm c d word).relabel (guardVar second))) := by
  rw [numericLoss, emitClock_eq_illDNF, guardTerms_eq, numericStep_eq_castNext,
    G3LossGuard.guardedClock, relabelLoss_eq]

private theorem initialPosition_cast {n m : ℕ} (hm : n = m + 1) (positive : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool) :
    initialPositionOfPositive positive step bank =
      initialPosition (step.relabel (Sum.map (Fin.cast hm) (Fin.cast hm)))
        (bank ∘ Fin.cast hm.symm) := by
  subst n
  have hcast : Sum.map (Fin.cast (rfl : m + 1 = m + 1)) (Fin.cast (rfl : m + 1 = m + 1)) =
      _root_.id := by
    funext v
    cases v <;> rfl
  have hbank : bank ∘ Fin.cast (rfl : m + 1 = m + 1) = bank := by
    funext i
    exact congrArg bank (Fin.ext rfl)
  change initialPosition step bank = _
  rw [hcast, CNF.relabel_id, hbank]

private theorem emitGame_eq (word : List Bool) :
    emitGame atm c d word = instanceFromView atm word (c * word.length + d) := by
  have hm := (lastPair_succ atm c d word).symm
  calc
    _ = initialPosition (castNext atm c d word)
        (initialBank atm word (radius c d word) ∘ Fin.cast hm.symm) := by
      simp only [emitGame, initialPosition, Guards.position, nextGuards, clockPosition]
      rw [numericLoss_eq atm c d word false, numericLoss_eq atm c d word true,
        tabulate_initialSecondBits atm word (radius c d word) (lastPair atm c d word) hm]
      congr 1
      simp only [tabulate, Function.comp_def, List.ofFn_const]
      exact congrArg (fun len => List.replicate len false) (by omega)
    _ = _ := (initialPosition_cast hm bankLength_positive
      (G3NativeGame.next atm word (radius c d word))
      (initialBank atm word (radius c d word))).symm

private theorem emitGame_mem_iff (word : List Bool)
    (hspace : atm.toPTM.toNTM.RunsInSpace word (c * word.length + d)) :
    emitGame atm c d word ∈ G3 ↔ atm.Accepts word :=
  (emitGame_eq atm c d word) ▸ instanceFromView_mem_iff atm word (c * word.length + d) hspace

end Turing.MultiTapeATM.G3GameEmitterCorrect

/-!
## Output length of the framed G₃ reduction

The transition table has fixed height. The moving tape window contributes
linearly many slots per row, and splitting a bounded-width clause contributes
only constantly many clauses. Binary variable names account for the logarithm.
-/

namespace Turing.MultiTapeATM.G3GameSize

open Cslib.Complexity Cslib.Logic.PL
open Cslib.Complexity.G3BankLayout (BankSize)
open Cslib.Complexity.G3IndexedRow (Stride)
open Cslib.Complexity.G3SuccessorCompiler (BankLength RawCount RawWidth bankLength_positive
  length_of_mem_rawFormula length_rawFormula nextFormula rawFormula)
open G3NativeCompiler (HeaderSize)
open G3NativeGame (Budget ChecksPerRow CoreLength RowCount initialBank
  initialPositionOfPositive instanceFromView next_width table table_width)
open G3NativeIndex (initialPosition_length_le)

variable {k : ℕ} {State : Type} [Fintype State] [DecidableEq State]
variable (atm : MultiTapeATM k Bool State) (c d : ℕ)

private theorem affine_le (a b n : ℕ) : a * n + b ≤ (a + b) * (n + 1) := by
  have h : (a + b) * (n + 1) = a * n + b + (b * n + a) := by ring
  omega

private theorem native_dimensions_le :
    ∃ B S : ℕ, ∀ word : List Bool,
      Budget atm word (4 * (c * word.length + d)) ≤ B * (word.length + 1) ∧
      (G3NativeGame.next atm word (4 * (c * word.length + d))).length ≤
        S * (word.length + 1) := by
  let R := RowCount atm
  let W := RawWidth R
  let H := HeaderSize State
  let A := 1 + 16 * k * c + (H + 2 + k * (16 * d + 2))
  let T := 5 + 32 * k * c + (3 * H + 10 + 2 * k + 4 * k * (8 * d + 1))
  refine ⟨A + R + (1 + R * T) * W, (1 + R * T) * W, fun word => ?_⟩
  let n := word.length
  let r := 4 * (c * n + d)
  let u := CoreLength k r n State
  let v := ChecksPerRow k r n State
  have hu : u ≤ A * (n + 1) := by
    convert affine_le (1 + 16 * k * c) (H + 2 + k * (16 * d + 2)) n using 1
    dsimp only [u, CoreLength, H, HeaderSize, r]
    ring
  have hv : v ≤ T * (n + 1) := by
    convert affine_le (5 + 32 * k * c) (3 * H + 10 + 2 * k + 4 * k * (8 * d + 1)) n using 1
    dsimp only [v, ChecksPerRow, Stride, H, r]
    ring
  have hn : 1 ≤ n + 1 := Nat.succ_pos n
  have hraw : RawCount R v ≤ (1 + R * T) * (n + 1) :=
    (Nat.add_le_add hn (Nat.mul_le_mul_left R hv)).trans_eq (by ring)
  have hR : R ≤ R * (n + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left R hn
  constructor
  · change u + (R + RawCount R v * W) ≤ _
    calc
      _ ≤ A * (n + 1) + (R * (n + 1) + ((1 + R * T) * (n + 1)) * W) :=
        Nat.add_le_add hu (Nat.add_le_add hR (Nat.mul_le_mul_right W hraw))
      _ = _ := by ring
  · rw [G3NativeGame.next, nextFormula, CNF.relabel, List.length_map, CNF.length_to3CNF]
    have hsplit : ((rawFormula (table atm word r)).map (fun q => max 1 (q.length - 2))).sum ≤
        RawCount R v * W := by
      rw [← length_rawFormula (table atm word r)]
      apply List.sum_map_le_length_mul
      intro q hq
      have h : q.length ≤ W := length_of_mem_rawFormula _ (table_width atm word r) hq
      exact max_le ((by decide : 1 ≤ 5).trans (le_max_right R 5)) ((Nat.sub_le _ _).trans h)
    exact hsplit.trans ((Nat.mul_le_mul_right W hraw).trans_eq (by ring))

private theorem framed_length_le {n : ℕ} (h : 0 < n)
    (step : CNF (Fin n ⊕ Fin n)) (bank : Fin n → Bool)
    (hwidth : ∀ q ∈ step, q.length ≤ 8) :
    let bits := 8 * (n + 1)
    let terms := (2 * (n + 1)) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * step.length
    (encG3Binary (initialPositionOfPositive h step bank)).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have he : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
    simpa only [initialPositionOfPositive, Nat.succ_eq_add_one, he] using
      initialPosition_length_le step bank hwidth

private theorem instanceFromView_length_le :
    ∃ K : ℕ, ∀ word : List Bool,
      (encG3Binary (instanceFromView atm word (c * word.length + d))).length ≤
        K * (word.length + 1) * Nat.log2 (word.length + 2) := by
  obtain ⟨B, S, hsize⟩ := native_dimensions_le atm c d
  let C := 8 * (B + 1)
  let D := 2 * (B + 1) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * S
  let H := (C + 2).size + 2
  let J := 96 * H + 217
  refine ⟨6 + 2 * C + 3 * D * (96 + J), fun word => ?_⟩
  let n := word.length
  let r := 4 * (c * n + d)
  let L := Nat.log2 (n + 2)
  have hL : 1 ≤ L := by
    rw [show L = Nat.log 2 (n + 2) from Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  let b := Budget atm word r
  let bits := 8 * (b + 1)
  let terms := (2 * (b + 1)) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (G3NativeGame.next atm word r).length
  have hsize' : b ≤ B * (n + 1) ∧
      (G3NativeGame.next atm word r).length ≤ S * (n + 1) := hsize word
  have hb : b + 1 ≤ (B + 1) * (n + 1) :=
    (Nat.add_le_add hsize'.1 (show 1 ≤ n + 1 by omega)).trans_eq (by ring)
  have hbits : bits ≤ C * (n + 1) := (Nat.mul_le_mul_left 8 hb).trans_eq (by dsimp only [C]; ring)
  have hterms : terms ≤ D * (n + 1) := by
    calc
      _ ≤ (2 * ((B + 1) * (n + 1))) * (2 ^ 8 + 2 ^ 12) + 2 ^ 4 * (S * (n + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hb))
          (Nat.mul_le_mul_left _ hsize'.2)
      _ = _ := by dsimp only [D]; ring
  have hlogArg : bits ≤ (n + 2) * (C * 2 ^ (0 * 0)) := by
    rw [Nat.zero_mul, pow_zero, Nat.mul_one, Nat.mul_comm (n + 2)]
    exact hbits.trans (Nat.mul_le_mul_left C (Nat.le_succ (n + 1)))
  have hlog : Nat.log2 bits ≤ L + H := by
    exact (Nat.log2_mono_le (show bits ≤ bits + 2 by omega)).trans (by
      simpa only [Nat.zero_mul, Nat.add_zero, Nat.add_assoc] using
        Nat.log2_add_two_of_exp_bound hlogArg)
  have hJL : J ≤ J * L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left J hL
  have hword : 2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1 ≤ (96 + J) * L := by
    calc
      _ = 96 * Nat.log2 bits + 217 := by ring
      _ ≤ 96 * (L + H) + 217 := Nat.add_le_add_right (Nat.mul_le_mul_left 96 hlog) _
      _ = 96 * L + J := by dsimp only [J]; ring
      _ ≤ 96 * L + J * L := Nat.add_le_add_left hJL _
      _ = _ := by ring
  have hframe : (encG3Binary (instanceFromView atm word (c * n + d))).length ≤
      6 + 2 * bits + 3 * terms * (2 * (12 * (4 * (Nat.log2 bits + 1) + 5)) + 1) :=
    framed_length_le (show 0 < b from bankLength_positive) (G3NativeGame.next atm word r)
      (initialBank atm word r) (fun _ hc => (next_width atm word r hc).trans (by decide))
  have hpref : 6 + 2 * bits ≤ (6 + 2 * C) * (n + 1) * L := by
    calc
      _ ≤ 6 * (n + 1) + 2 * (C * (n + 1)) :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_left 2 hbits)
      _ = (6 + 2 * C) * (n + 1) := by ring
      _ ≤ _ := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((6 + 2 * C) * (n + 1)) hL
  exact hframe.trans
    ((Nat.add_le_add hpref (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hterms) hword)).trans_eq
      (by ring))

end Turing.MultiTapeATM.G3GameSize

/-!
## The native many-one reduction to G₃

An exponentially time-bounded decider gives an alternating decider using
linear work space. The writer copies the supplied input encoding, builds
the game for that alternating machine, and outputs a framed G₃ instance.
-/

namespace Cslib.Complexity.G3

open Turing.MultiTapeTM
open Cslib.Encoding
open Turing.MultiTapeATM.G3GameEmitter (emitGame emitGame_logSpace)
open Turing.MultiTapeATM.G3GameEmitterCorrect (emitGame_eq emitGame_mem_iff)
open Turing.MultiTapeATM.G3GameSize (instanceFromView_length_le)

/-- The native logspace reduction to G₃ has framed length at most
`C * (n + 1) * Nat.log2 (n + 2)` for input length `n`, for a constant `C`
depending on the source problem [Stockmeyer and Chandra, Lemma 3.2][StockmeyerChandra1979]. -/
public theorem reduces_with_length {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ E enc) :
    ∃ (f : α → G3Instance) (C : ℕ),
      ComputableInLogSpace f enc encG3Binary ∧
      (∀ a, a ∈ A ↔ f a ∈ G3) ∧
      ∀ a, (encG3Binary (f a)).length ≤
        C * ((enc a).length + 1) * Nat.log2 ((enc a).length + 2) := by
  obtain ⟨clock, hclock⟩ := mem_E_iff.mp hA
  have hspace : A ∈ ASPACE enc id :=
    DTIME_two_pow_mul_subset_ASPACE_of_spaceConstructible spaceConstructible_id
      Nat.log2_le_self clock hclock
  obtain ⟨k, State, hfinite, atm, c, d, h⟩ := hspace
  let _ : Fintype State := Fintype.ofFinite State
  classical
  have hcopy : ComputableInLogSpace (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  obtain ⟨C, hlength⟩ := instanceFromView_length_le atm c d
  refine ⟨fun a => emitGame atm c d (enc a), C, (emitGame_logSpace atm c d).comp' hcopy, ?_, ?_⟩
  · intro a
    obtain ⟨hbound, haccept⟩ := h.recognizesInSpace a
    exact haccept.trans (emitGame_mem_iff atm c d (enc a) hbound).symm
  · intro a
    change (encG3Binary (emitGame atm c d (enc a))).length ≤ _
    rw [emitGame_eq]
    exact hlength (enc a)

/-- Every problem in `E` reduces to `G3` in native logarithmic space. -/
public theorem logSpaceHard : LogSpaceHard @E encG3Binary G3 := by
  intro α enc A hA
  obtain ⟨f, _, hf, hcorrect, _⟩ := reduces_with_length hA
  exact ⟨f, hf, hcorrect⟩

/-- The framed Boolean formula game is `E`-complete under native logspace many-one
reductions [Stockmeyer and Chandra, Theorem 3.1][StockmeyerChandra1979]. -/
public theorem logSpaceComplete : LogSpaceComplete @E encG3Binary G3 :=
  ⟨G3_mem_E, logSpaceHard⟩

end Cslib.Complexity.G3

/-! A two-branch machine checks both turn conventions on the empty word. -/

namespace Turing.MultiTapeATM.G3GameWitness

open Cslib.Complexity MultiTapeTM
open G3GameEmitter (emitGame)
open G3GameEmitterCorrect (emitGame_mem_iff)

private def firstChoice (univ : Bool) : MultiTapeATM 0 Bool Unit where
  toPTM := {
    initial := ()
    tr _ _ _ _ b := MultiTapeMachine.Action.emptyOracleEquiv.symm {
      inputTape := 0
      workTapes := Fin.elim0
      output := some b
      state := none } }
  universal _ := univ

private theorem firstChoice_space (univ : Bool) :
    (firstChoice univ).toPTM.toNTM.RunsInSpace [] 0 := by
  intro p
  simp only [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space,
    Fin.sum_univ_zero, le_refl]

private theorem accepts_firstChoice_iff (univ : Bool) :
    (firstChoice univ).Accepts [] ↔ univ = false := by
  let atm := firstChoice univ
  let start := atm.toPTM.toNTM.initCfg []
  have hs : start.state = some () := rfl
  have hnext (b : Bool) : (atm.next b start).state = none ∧ (atm.next b start).output = [b] := by
    rw [atm.next_of_state hs]
    exact ⟨rfl, rfl⟩
  have hbranch (b : Bool) (n : ℕ) : atm.AcceptsWithin n (atm.next b start) ↔ b = true := by
    rw [atm.acceptsWithin_of_halted (hnext b).1, (hnext b).2]
    simp only [List.cons.injEq, and_true]
  change (∃ n, atm.AcceptsWithin n start) ↔ univ = false
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact (atm.not_acceptsWithin_zero hs hn).elim
    | succ n =>
      by_contra hb
      have hu : atm.universal () = true := Bool.eq_true_of_not_eq_false hb
      have hn' := (atm.acceptsWithin_succ_of_universal hs hu).mp hn false
      exact Bool.false_ne_true ((hbranch false n).mp hn')
  · intro hb
    have hu : atm.universal () = false := hb
    exact ⟨1, (atm.acceptsWithin_succ_of_existential hs hu).mpr
      ⟨true, (hbranch true 0).mpr rfl⟩⟩

private example : emitGame (firstChoice false) 0 0 [] ∈ G3 :=
  (emitGame_mem_iff _ _ _ _ (firstChoice_space false)).mpr ((accepts_firstChoice_iff false).mpr rfl)

private example : emitGame (firstChoice true) 0 0 [] ∉ G3 :=
  fun hw => Bool.false_ne_true ((accepts_firstChoice_iff true).mp
    ((emitGame_mem_iff _ _ _ _ (firstChoice_space true)).mp hw)).symm

end Turing.MultiTapeATM.G3GameWitness
