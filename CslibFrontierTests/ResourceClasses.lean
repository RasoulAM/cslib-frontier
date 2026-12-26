/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.AcceptCount.Unique
import CslibFrontier.Computability.Complexity.Classes.Measure.DTIME
import CslibFrontier.Computability.Complexity.Classes.NP.WitnessTree
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Downward
import CslibFrontier.Computability.Complexity.Classes.Selective.LeftCut
import CslibFrontier.Computability.Complexity.Classes.Selective.TruthTable
import CslibFrontier.Computability.Complexity.Problems.SAT.Disjunction
import CslibFrontier.Computability.Complexity.Problems.SAT.LeftSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Finset.Tournament
import CslibFrontier.Logics.Propositional.Resolution

/-!
# Concrete boundary and counterexample tests for complexity classes

Tests `truncateBlocks`, standard enumeration and the `allIn` p-martingale, P-selectivity
(`¬IsSelector`, `leftCut`, cyclic tournament, `selectorChain`, `batchCandidates`,
`PolyMembershipComparable`, `SAT.orCNF`, truth-table collapses), and downward self-reducibility
(`CNF.restrict`, `SAT ∈ PSPACE`).
-/

namespace CslibFrontierTests.ResourceClasses

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### PH block truncation -/

example : truncateBlocks [.X + 1, 2] 1 2 [true, false, true, false, true] =
    [true, false, false, true] := by simp [truncateBlocks, takeBlocks]

example : truncateBlocks [.X, .X] 2 2 [true, false, true, true] =
    [true, false, true, true] := by simp [truncateBlocks, takeBlocks]

/-! ### Resource-bounded measure: standard enumeration and concrete p-martingale -/

section Measure

open Cslib.Complexity.Measure

example : stdIndex [] = 0 ∧ stdIndex [false] = 1 ∧ stdIndex [true] = 2 ∧
    stdIndex [false, false] = 3 ∧ stdIndex [false, true] = 4 ∧ stdIndex [true, false] = 5 ∧
    stdIndex [true, true] = 6 ∧ stdIndex [false, false, false] = 7 := by decide

example : stdWord 4 = [false, true] ∧ stdWord 5 = [true, false] := by
  rw [stdWord_eq_iff, stdWord_eq_iff]; decide

private noncomputable def allIn (w : List Bool) : ℝ := if w.all id then 2 ^ w.length else 0

private theorem isPMartingale_allIn : IsPMartingale allIn where
  isMartingale :=
    { nonneg := fun w => by unfold allIn; split <;> positivity
      average := fun w => by
        simp only [allIn, List.all_append, List.all_cons, List.all_nil, id, Bool.and_true,
          Bool.and_false, List.length_append, List.length_singleton, pow_succ]
        split <;> simp }
  exists_approx := ⟨fun p => if p.2.all id then 2 ^ (p.1 + p.2.length) else 0, by fun_prop,
    fun r w => by
      unfold allIn; beta_reduce
      by_cases h : w.all id = true
      · rw [ite_eq_left h, ite_eq_left h, Nat.cast_pow, Nat.cast_ofNat, pow_add,
          mul_div_cancel_left₀ _ (by positivity), sub_self, abs_zero]; positivity
      · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_div, sub_zero, abs_zero]
        positivity⟩

example : IsPMartingale allIn ∧ Set.univ ∈ successSet allIn ∧ ∅ ∉ successSet allIn := by
  refine ⟨isPMartingale_allIn, ?_, ?_⟩
  · rw [mem_successSet_iff]
    intro C; obtain ⟨n, hn⟩ := exists_nat_gt C; refine ⟨n, ?_⟩
    have h : charPrefix Set.univ n = List.replicate n true :=
      List.ext_getElem (by simp) fun j hj _ => by
        rw [List.getElem_replicate, Bool.eq_iff_iff, getElem_charPrefix_eq_true_iff hj]; simp
    have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hall : (List.replicate n true).all id = true := by simp
    rw [allIn, h, ite_eq_left hall, List.length_replicate]; linarith
  · rw [notMem_successSet_iff]
    refine ⟨1, fun n => ?_⟩
    have h : charPrefix ∅ n = List.replicate n false :=
      List.ext_getElem (by simp) fun j hj _ => by
        rw [List.getElem_replicate, Bool.eq_iff_iff, getElem_charPrefix_eq_true_iff hj]; simp
    rcases n with _ | n
    · simp [allIn, charPrefix]
    · simp [allIn, h, List.all_replicate]

end Measure

/-! ### Selectors, left cuts, and cyclic tournament -/

section Selective

example : ¬IsSelector ({1} : Set ℕ) fun x _ => x := fun h =>
  absurd (h.mem (x := 0) (y := 1) (.inr rfl)) (by simp)

private def quarter (i : ℕ) : Bool := i == 1

example : [false, true] ∈ leftCut quarter ∧ [false, false] ∈ leftCut quarter ∧
    [true] ∉ leftCut quarter ∧ [false, true, true] ∉ leftCut quarter := by
  simp only [mem_leftCut]; decide

private def cyclic (x y : Fin 3) : Prop := y = x ∨ y = x + 1
private instance : DecidableRel cyclic := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

example : (∀ y : Fin 3, ∃ x, ¬cyclic x y) ∧
    ∃ S ⊆ (Finset.univ : Finset (Fin 3)), S.card ≤ 2 ∧ ∀ x ∈ Finset.univ, ∃ y ∈ S, cyclic x y :=
  ⟨by decide, Finset.exists_dominating_subset_of_card_lt_two_pow cyclic 2 _
    (fun x _ y _ => by revert x y; decide) (by decide)⟩

private def cyclicSel (p : Fin 3 × Fin 3) : Bool := decide (p.1 = p.2 ∨ p.1 = p.2 + 1)

example : selectorCovers cyclicSel 1 0 = true ∧ selectorCovers cyclicSel 2 1 = true ∧
    selectorCovers cyclicSel 1 2 = false ∧
    (selectorChain cyclicSel [0, 1, 2]).IsChain (fun x y => selectorCovers cyclicSel x y = true) ∧
    (selectorChain cyclicSel [0, 1, 2]).length = 3 :=
  ⟨by decide, by decide, by decide, isChain_selectorChain cyclicSel [0, 1, 2],
    (perm_selectorChain cyclicSel [0, 1, 2]).length_eq⟩

private def sampleCNF : Cslib.Logic.PL.CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (1, true)]]

example : Cslib.Logic.PL.CNF.restrict sampleCNF 0 true = [[(1, true)]] ∧
    (encCNF (Cslib.Logic.PL.CNF.restrict sampleCNF 0 true)).length <
      (encCNF sampleCNF).length :=
  ⟨by decide, by decide⟩

example : SAT ∈ PSPACE encCNF := SAT.downwardSelfReducible.mem_PSPACE

example : SAT.orCNF 2 [[[(0, true)], [(0, false)]], [[(1, true)]]] ∈ SAT ∧
    SAT.orCNF 2 [[]] ∈ SAT ∧
    SAT.orCNF 2 [] ∉ SAT ∧
    SAT.orCNF 2 [[[(0, true)], [(0, false)]], [[(1, true)], [(1, false)]]] ∉ SAT := by
  have h1 : SAT.orCNF 2 [[[(0, true)], [(0, false)]], [[(1, true)]]] ∈ SAT := by
    rw [SAT.orCNF_mem_SAT_iff (by decide)]
    exact ⟨[[(1, true)]], by simp, fun _ => true, by decide⟩
  have h1empty : SAT.orCNF 2 [[]] ∈ SAT := by
    rw [SAT.orCNF_mem_SAT_iff (by decide)]
    exact ⟨[], by simp, fun _ => false, by simp⟩
  have h2 : SAT.orCNF 2 [] ∉ SAT := by
    rw [SAT.orCNF_mem_SAT_iff (by simp)]
    simp
  have h3 : SAT.orCNF 2 [[[(0, true)], [(0, false)]], [[(1, true)], [(1, false)]]] ∉ SAT := by
    rw [SAT.orCNF_mem_SAT_iff (by decide)]
    rintro ⟨ψ, hψ, σ, hσ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl
    · cases h : σ 0 <;> simp [Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval,
        Cslib.Logic.PL.Literal.eval, h] at hσ
    · cases h : σ 1 <;> simp [Cslib.Logic.PL.CNF.eval, Cslib.Logic.PL.Clause.eval,
        Cslib.Logic.PL.Literal.eval, h] at hσ
  exact ⟨h1, h1empty, h2, h3⟩

example : (encCNF (SAT.orCNF (SAT.freshVar sampleCNF) [sampleCNF, sampleCNF])).length + 1 ≤
    2 ^ 1 * ((encCNF sampleCNF).length + 1) * (8 * (2 * (encCNF sampleCNF).length + 2 + 1) + 20) :=
  SAT.length_encCNF_orCNF_le (SAT.size_freshVar_le sampleCNF) (by decide) fun _ hψ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl <;> exact le_rfl

example : SAT.units (sampleCNF.vars.zip [true, true, true, true]) ++ sampleCNF ∈ SAT ∧
    (sampleCNF, [true, true, true, true]) ∈ SAT.witnessTree.prefixSet := by
  have hpref : SAT.units (sampleCNF.vars.zip [true, true, true, true]) ++ sampleCNF ∈ SAT :=
    ⟨fun _ => true, by decide⟩
  exact ⟨hpref, (SAT.units_zip_append_mem_SAT_iff (by decide)).mp hpref⟩

example : ∀ y : List Bool, y.length = 1 → y.headD false = true →
    y = [true] := by
  intro y hy hV
  exact eq_of_acceptCount_le_one (a := ()) (V := fun p : Unit × List Bool => p.2.headD false)
    (acceptCount_le_one (a := ()) fun u v hu hv hVu hVv => by
      rcases u with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hu
      rcases v with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hv
      simp_all)
    hy hV rfl rfl

example :
    WitnessTree.acceptsWith (fun _ : Bool => 1)
      (fun p : Bool × List Bool => p.1 && p.2.getD 0 false)
      (fun l => l.filter (·.all id)) true = true ∧
    WitnessTree.acceptsWith (fun _ : Bool => 1)
      (fun p : Bool × List Bool => p.1 && p.2.getD 0 false)
      (fun l => l.filter (·.all id)) false = false := by
  let T : WitnessTree encBool {true} :=
    ⟨fun _ => 1, fun p => p.1 && p.2.getD 0 false, ComputableInPolyTime.const 1,
      ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 0) false)),
      fun x => ⟨fun hx => ⟨[true], rfl, by rw [Set.mem_singleton_iff] at hx; subst hx; rfl⟩,
        fun ⟨w, hw, hV⟩ => by
          rcases x with _ | _ <;> rcases w with _ | ⟨b, _ | _⟩ <;> simp_all⟩⟩
  have hiff : ∀ x, WitnessTree.acceptsWith T.len T.verify
      (fun l => l.filter (·.all id)) x = true ↔ x ∈ ({true} : Set Bool) := fun x =>
    T.acceptsWith_iff_of_exists_mem_prune (fun _ _ hu => (List.mem_filter.mp hu).1)
      fun {_} _ {_} _ ⟨u, hu, hlen, w, hw, hV, t, hwt⟩ => by
        refine ⟨u, List.mem_filter.mpr ⟨hu, ?_⟩, hlen, w, hw, hV, t, hwt⟩
        rcases x with _ | _ <;> rcases w with _ | ⟨b, _ | _⟩ <;>
          rcases u with _ | ⟨c, _ | _⟩ <;> simp_all [T]
  exact ⟨(hiff true).mpr rfl, Bool.eq_false_iff.mpr fun h => by
    simpa using (hiff false).mp h⟩

example : ¬ PolyMembershipComparable (fun _ => 0) encBool {true} ∧
    PolyMembershipComparable (fun _ => 1) encBool {true} ∧
    PolyMembershipComparable (fun _ => 2) encBool {true} := by
  refine ⟨not_polyMembershipComparable_zero encBool {true}, ?_, ?_⟩
  · rw [polyMembershipComparable_one_iff_mem_P]
    exact ⟨id, ComputableInPolyTime.id', fun b => by simp⟩
  · exact PSel.polyMembershipComparable_two
      ⟨fun u v => u || v, ComputableInPolyTime.bool_or, fun u v => by
        cases u <;> cases v <;> simp⟩

example :
    [false, true] ∈
        batchCandidates (fun _ : Bool => 1) (fun p => p.1) (fun p => p.2.getD 0 false)
          (fun p => p.1 || !p.2) [false, true] ∧
      (batchCandidates (fun _ : Bool => 1) (fun p => p.1) (fun p => p.2.getD 0 false)
        (fun p => p.1 || !p.2) [false, true]).length = 3 := by
  have hmem := trueVec_mem_batchCandidates (L := {true}) (B := {true})
    (r := fun _ : Bool => 1) (q := fun p => p.1) (d := fun p => p.2.getD 0 false)
    (g := fun p : Bool × Bool => p.1 || !p.2)
    (fun u v huv => by cases u <;> cases v <;> simp_all)
    (fun b => by cases b <;> simp [truthTableAnswers]) [false, true]
  refine ⟨?_, by simp [length_batchCandidates]⟩
  convert hmem
  simp [Set.mem_singleton_iff]

example : PolyTimeSublinearTTReducible 1 2 encBool encBool {true} {true} ∧
    PolyMembershipComparable (fun _ => 1) encBool {true} := by
  have hsub : PolyTimeSublinearTTReducible 1 2 encBool encBool {true} {true} :=
    ⟨fun _ => 1, fun p => p.1, fun p => p.2.getD 0 false,
      ⟨ComputableInPolyTime.const 1, ComputableInPolyTime.fst _ _,
        ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
          (ComputableInPolyTime.const 0) false,
        1, fun x => by simp⟩,
      fun x => by cases x <;> simp [truthTableAnswers]⟩
  have hmc : PolyMembershipComparable (fun _ => 1) encBool {true} :=
    ⟨fun xs => xs.map (!·),
      (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.mapWithInput ComputableInPolyTime.id'
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _))),
      fun xs hxs => ⟨by simp, fun heq => by
        cases xs with
        | nil => simp at hxs
        | cons b rest =>
          have h0 := congrArg List.head? heq
          simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h0
          cases b <;> simp at h0⟩⟩
  obtain ⟨r, q, d, ⟨hr, hq, hd, C, hbd⟩, hred⟩ := hsub
  obtain ⟨f, hfp, hf⟩ := hmc
  have _ : r true ^ 2 ≤ C * ((encBool true).length + 1) ^ 1 := hbd true
  have _ : (f [true]).length = 1 := (hf [true] le_rfl).1
  exact ⟨⟨r, q, d, ⟨hr, hq, hd, C, hbd⟩, hred⟩, ⟨f, hfp, hf⟩⟩

private def optCyclicSel : Option (Fin 3) × Option (Fin 3) → Bool
  | (some u, some v) => cyclicSel (u, v)
  | (some _, none) => true
  | (none, _) => false

-- Concrete `batchCandidates` client with cyclic selector lifted with a nonmember `none`,
-- repeated queries across and within blocks (`some 0`, `some 2`), and a zero-query block (`1`)
-- between two nonempty blocks (`0` and `2`).
example :
    let r : ℕ → ℕ := fun x => if x = 0 then 3 else if x = 2 then 3 else 0
    let q : ℕ × ℕ → Option (Fin 3) := fun p =>
      if p.1 = 0 then [some 0, some 1, none].getD p.2 none
      else if p.1 = 2 then [some 2, some 0, some 2].getD p.2 none
      else none
    let d : ℕ × List Bool → Bool := fun p =>
      if p.1 = 0 then p.2.all id
      else if p.1 = 1 then p.2.isEmpty
      else if p.1 = 2 then p.2.getD 0 false && p.2.getD 1 false && p.2.getD 2 false
      else false
    let cands := batchCandidates r q d optCyclicSel [0, 1, 2]
    [false, true, true] ∈ cands ∧ [false, false, true] ∉ cands ∧
      cands.length = 7 ∧ ∀ v ∈ cands, v.length = 3 := by
  intro r q d cands
  let B : Set (Option (Fin 3)) := {x | x.isSome}
  let L : Set ℕ := {x | d (x, truthTableAnswers (q ⁻¹' B) r x) = true}
  have hsel : ∀ u v, u ∈ B ∨ v ∈ B → (if optCyclicSel (u, v) then u else v) ∈ B := by
    rintro (_ | u) (_ | v) huv
    · simp [B] at huv
    · simp [B, optCyclicSel]
    · simp [B, optCyclicSel]
    · cases optCyclicSel (some u, some v) <;> simp [B]
  have hmem := trueVec_mem_batchCandidates (L := L) (r := r) (q := q) (d := d) hsel
    (fun _ => Iff.rfl) [0, 1, 2]
  have htrue : (letI := Classical.propDecidable;
      [0, 1, 2].map fun x => decide (x ∈ L)) = [false, true, true] := by
    have hex : ∃ x : Fin 3, [some (0 : Fin 3), some 1, none][x.val] = none := by decide
    have h0 : 0 ∉ L := by simpa [L, B, r, q, d, truthTableAnswers] using hex
    have h1 : 1 ∈ L := by simp [L, r, d, truthTableAnswers]
    have h2 : 2 ∈ L := by simp [L, B, r, q, d, truthTableAnswers]
    simp [h0, h1, h2]
  refine ⟨htrue ▸ hmem, by decide +kernel, by simp [cands, length_batchCandidates, r],
    fun v hv => by simpa using length_of_mem_batchCandidates hv⟩

-- Non-constant query reduction `r w = w.length` matches ordinary truth-table reducibility
-- against the vacuous `b = 0` parameter, and bounded-truth-table embedding lands at `(0, 1)`.
example :
    (PolyTimeTruthTableReducible encBits encBool {w : List Bool | w.any id} {true} ∧
      PolyTimeSublinearTTReducible 0 0 encBits encBool {w : List Bool | w.any id} {true} ∧
      PolyTimeSublinearTTReducible 2 0 encBits encBool {w : List Bool | w.any id} {true}) ∧
    (PolyTimeSublinearTTReducible 0 1 encBool encBool {true} {true} ∧
      PolyTimeSublinearTTReducible 1 1 encBool encBool {true}ᶜ {true}ᶜ) := by
  have htt : PolyTimeTruthTableReducible encBits encBool {w : List Bool | w.any id} {true} := by
    let r : List Bool → ℕ := List.length
    let q : List Bool × ℕ → Bool := fun p => p.1.getD p.2 false
    let d : List Bool × List Bool → Bool := fun p => p.2.any id
    refine ⟨r, q, d, ⟨?_, ?_, ?_⟩, fun w => ?_⟩
    · exact ComputableInPolyTime.length_bits
    · exact ComputableInPolyTime.bitsGetDWithInput
        (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _) false
    · exact ComputableInPolyTime.anyWithInput
        ((bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.snd _ _)
    · have hans : truthTableAnswers (q ⁻¹' {true}) r w = w :=
        List.ext_getElem (by simp [r]) fun i _ hi => by
          simp [truthTableAnswers, q, List.getD_eq_getElem?_getD, hi]
      simp [hans, d]
  have hb0 : PolyTimeSublinearTTReducible 0 0 encBits encBool {w : List Bool | w.any id} {true} :=
    htt.polyTimeSublinearTTReducible_zero 0
  have hb0_back : PolyTimeTruthTableReducible encBits encBool {w : List Bool | w.any id} {true} :=
    hb0.polyTimeTruthTableReducible
  have hbtt : PolyTimeBTTReducible encBool encBool {true} {true} :=
    ⟨2, fun _ => 2, fun p => p.1, fun p => p.2.getD 0 false && p.2.getD 1 false,
      ⟨ComputableInPolyTime.const 2, ComputableInPolyTime.fst _ _,
        ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
              (ComputableInPolyTime.const 0) false).prod
            (ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd _ _)
              (ComputableInPolyTime.const 1) false)),
        fun _ => le_rfl⟩,
      fun b => by cases b <;> simp [truthTableAnswers]⟩
  have h01 : PolyTimeSublinearTTReducible 0 1 encBool encBool {true} {true} :=
    hbtt.polyTimeSublinearTTReducible
  exact ⟨⟨hb0_back, hb0, htt.polyTimeSublinearTTReducible_zero 2⟩,
    ⟨h01, (h01.mono (by decide) le_rfl).compl_left.compl_right⟩⟩

end Selective

end CslibFrontierTests.ResourceClasses
