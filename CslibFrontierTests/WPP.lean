/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LWPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.WPP.Lowness
import CslibFrontier.Computability.Complexity.Classes.WPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.WPP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.WPP.TwoSided
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Probability.AdaptiveWeights

/-! Concrete nonvacuous clients for `WPP` and `LWPP` (targets, oracle targets, lowness, robustness,
truth-table reductions, bounded quantifiers, two-sided targets) and the `[propext]` axiom guard
for `AdaptiveWeights.map_acceptWeight_exact`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WPP

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped symmDiff

private def language : Set (List Bool) := {w | w.headD false = true}

/-! ### Multiple targets, closures, and reductions -/

private def twoTargets (b : Bool) (_ : ℕ) : ℤ := if b then 1 else -2
private def twoTargetGap (w : List Bool) : ℤ :=
  if w.headD false then (if w.tail.headD false then 1 else -2) else 0

private theorem twoTargets_poly (b : Bool) :
    ComputableInPolyTime (twoTargets b) encUnary encIntBin := by
  cases b <;> exact .const _

private theorem twoTargets_ne_zero (b : Bool) (n : ℕ) : twoTargets b n ≠ 0 := by
  unfold twoTargets; cases b <;> decide

private theorem twoTargetGap_poly :
    ComputableInPolyTime twoTargetGap encBits encIntBin := by
  unfold twoTargetGap; fun_prop

private theorem twoTarget_mem_LWPP : language ∈ LWPP encBits := by
  refine mem_LWPP_of_finset_targets (Finset.univ : Finset Bool)
    (mem_GapP_of_polyTime twoTargetGap_poly)
    (fun b _ => twoTargets_poly b) (fun b _ => twoTargets_ne_zero b) (fun w => ?_) (fun w => ?_)
  · unfold twoTargetGap twoTargets
    cases w.headD false
    · exact Or.inl rfl
    · cases w.tail.headD false
      · exact Or.inr ⟨false, Finset.mem_univ _, rfl⟩
      · exact Or.inr ⟨true, Finset.mem_univ _, rfl⟩
  · change (w.headD false = true) ↔ _
    unfold twoTargetGap twoTargets
    cases w.headD false
    · simp
    · cases w.tail.headD false
      · exact ⟨fun _ => ⟨false, Finset.mem_univ _, rfl⟩, fun _ => rfl⟩
      · exact ⟨fun _ => ⟨true, Finset.mem_univ _, rfl⟩, fun _ => rfl⟩

example :
    ({w : List Bool | w.tail.headD false = true} ∈ LWPP encBits) ∧
    (language \ Set.univ ∈ LWPP encBits ∧ language ∆ Set.univ ∈ WPP encBits) :=
  ⟨PolyTimeReducible.mem_LWPP ⟨List.tail, by fun_prop, fun _ => Iff.rfl⟩ twoTarget_mem_LWPP,
    ⟨diff_mem_LWPP twoTarget_mem_LWPP
      (FewP_subset_LWPP (mem_FewP.mpr ⟨1, 2, fun _ => true, .const true,
        by intro; simp, by intro; simp⟩)),
     symmDiff_mem_WPP (LWPP_subset_WPP twoTarget_mem_LWPP)
      (FewP_subset_WPP (mem_FewP.mpr ⟨1, 2, fun _ => true, .const true,
        by intro; simp, by intro; simp⟩))⟩⟩

/-! ### Oracle lowness and axiom guard -/

private theorem empty_mem_SPP : (∅ : Set (List Bool)) ∈ SPP encBits :=
  ⟨0, GapP.zero_mem, fun _ => Or.inl rfl, fun _ => by simp⟩

private theorem univ_mem_LWPP : (Set.univ : Set (List Bool)) ∈ LWPP encBits :=
  ⟨fun _ => -2, mem_GapP_of_polyTime (.const (-2)), fun _ => -2, .const (-2),
    fun _ => by lia, fun _ => Or.inr rfl, fun _ => by simp⟩

private theorem empty_mem_LWPP : (∅ : Set (List Bool)) ∈ LWPP encBits :=
  ⟨0, GapP.zero_mem, fun _ => -2, .const (-2),
    fun _ => by lia, fun _ => Or.inl rfl, fun _ => by simp⟩

example :
    LWPPWithFixedTarget (∅ : Set (List Bool)) encBits =
      LWPPWithFixedTarget (Set.univ : Set (List Bool)) encBits ∧
    PPWithOracle (∅ : Set (List Bool)) encBits =
      PPWithOracle (Set.univ : Set (List Bool)) encBits ∧
    (∃ S : ℕ → ℤ, ComputableInPolyTime S encUnary encIntBin ∧
      (∀ n, S n ≠ 0) ∧ (fun w : List Bool => S w.length * 1) ∈ GapP encBits) :=
  ⟨(LWPPWithFixedTarget_eq_LWPP_of_mem_LWPP empty_mem_LWPP encBits).trans
      (LWPPWithFixedTarget_eq_LWPP_of_mem_LWPP univ_mem_LWPP encBits).symm,
    (PPWithOracle_eq_PP_of_mem_SPP empty_mem_SPP encBits).trans
      (PPWithOracle_eq_PP_of_mem_WPP (LWPP_subset_WPP univ_mem_LWPP) encBits).symm,
    exists_mul_mem_GapP_of_mem_LWPP univ_mem_LWPP
      (GapP_subset_GapPWithOracle Set.univ encBits GapP.one_mem)⟩

/-- info: 'Cslib.Probability.AdaptiveWeights.map_acceptWeight_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Probability.AdaptiveWeights.map_acceptWeight_exact

/-! ### Oracle-dependent signed targets -/

private def oracleTarget (b : Bool) : ℤ := if b then -2 else -1
private def oracleGap (b : Bool) : ℤ := if b then -2 else 0

private theorem oracle_mem_WPPWithOracle (A : Set (List Bool)) : A ∈ WPPWithOracle A encBits := by
  classical
  have hq := computableInPolyTimeWithOracle_mem A
  have hg := hq.map (ComputableInPolyTime.of_finite (encOut := encIntBin) oracleGap)
  have ht := hq.map (ComputableInPolyTime.of_finite (encOut := encIntBin) oracleTarget)
  refine ⟨_, mem_GapPWithOracle_of_polyTime hg, _, ht, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ A <;> simp [oracleTarget, hw]
  · intro w
    by_cases hw : w ∈ A <;> simp [oracleTarget, oracleGap, hw]
  · intro w
    by_cases hw : w ∈ A <;> simp [oracleTarget, oracleGap, hw]

private def oneBitOracle : Set (List Bool) := {[true]}

example :
    languageᶜ ∈ WPPWithOracle oneBitOracle encBits ∧
    language ∈ LWPPWithOracle oneBitOracle encBits ∧
    {w : List Bool | w.tail.headD false = true} ∈ LWPPWithOracle oneBitOracle encBits :=
  ⟨compl_mem_WPPWithOracle
      (WPPWithFixedTarget_subset_WPPWithOracle oneBitOracle encBits
        (WPP_subset_WPPWithFixedTarget oneBitOracle encBits (LWPP_subset_WPP twoTarget_mem_LWPP))),
    LWPP_subset_LWPPWithOracle oneBitOracle encBits twoTarget_mem_LWPP,
    PolyTimeReducible.mem_LWPPWithOracle ⟨List.tail, by fun_prop, fun _ => Iff.rfl⟩
      (LWPPWithFixedTarget_subset_LWPPWithOracle oneBitOracle encBits
        (LWPP_subset_LWPPWithFixedTarget oneBitOracle encBits twoTarget_mem_LWPP))⟩

open Classical in
example :
    oneBitOracle ∈ WPPWithOracle oneBitOracle encBits ∧
    oneBitOracleᶜ ∈ WPPWithOracle oneBitOracle encBits ∧
    [true] ∈ oneBitOracle ∧ [false] ∉ oneBitOracle ∧
    oracleTarget (decide ([true] ∈ oneBitOracle)) = -2 ∧
    oracleTarget (decide ([false] ∈ oneBitOracle)) = -1 ∧
    oracleTarget (decide ([true] ∈ oneBitOracle)) - oracleGap (decide ([true] ∈ oneBitOracle)) = 0 ∧
    oracleTarget (decide ([false] ∈ oneBitOracle)) -
      oracleGap (decide ([false] ∈ oneBitOracle)) = -1 := by
  refine ⟨oracle_mem_WPPWithOracle _, compl_mem_WPPWithOracle (oracle_mem_WPPWithOracle _), ?_⟩
  simp [oneBitOracle, oracleTarget, oracleGap]

/-! ### Robustness: growing signed and indexed target lists -/

private def robGap (w : List Bool) : ℤ := if w.headD false then -1 else 0
private def robTargets (n : ℕ) : List ℤ := -1 :: -1 :: List.replicate n (-2)

example : robTargets 0 = [-1, -1] ∧ robTargets 3 = [-1, -1, -2, -2, -2] ∧
    (([-1, -1, -2] : List ℤ).map (fun z => z - (-1))).prod = 0 ∧
    (([-1, -1, -2] : List ℤ).map (fun z => z - 0)).prod = -2 :=
  ⟨rfl, rfl, by decide, by decide⟩

example : language ∈ LWPP encBits ∧ (∅ : Set (List Bool)) ∈ WPP encBits := by
  have hgap : robGap ∈ GapP encBits := mem_GapP_of_polyTime (by unfold robGap; fun_prop)
  have ht : ComputableInPolyTime robTargets encUnary (encList encIntBin) := by
    unfold robTargets; fun_prop
  refine ⟨mem_LWPP_of_polyTime_targets hgap ht (by simp [robTargets]) ?_ ?_,
    mem_WPP_of_polyTime_targets (GapP.zero_mem (enc := encBits))
      (ComputableInPolyTime.const ([] : List ℤ)) (by simp) (by simp) (by simp)⟩
  · intro w h
    have ht' : w.headD false = true := h
    simp only [robGap, ht', ite_true, robTargets, List.mem_cons, true_or, eq_self]
  · intro w h
    have ht' : w.headD false = false := Bool.eq_false_iff.mpr h
    simp only [robGap, ht', Bool.false_eq_true, ite_false]

example : language ∈ LWPP encBits := by
  apply mem_LWPP_of_indexed_targets
    (g := fun w : List Bool => if w.headD false then -((w.length + 1 : ℕ) : ℤ) else 0)
    (f := fun ni : ℕ × ℕ => -((ni.2 + 1 : ℕ) : ℤ)) (r := fun n => n + 1)
  · apply mem_GapP_of_polyTime
    have hv : ComputableInPolyTime (fun w : List Bool => -((w.length + 1 : ℕ) : ℤ))
        encBits encIntBin :=
      (show ComputableInPolyTime (fun n : ℕ => -((n + 1 : ℕ) : ℤ)) encUnary encIntBin by
        fun_prop).comp (.encoding_length encBits)
    fun_prop
  · fun_prop
  · fun_prop
  · intro n i _; lia
  · intro w hw
    refine ⟨w.length, by simp only [encBits_apply]; lia, ?_⟩
    have ht : w.headD false = true := hw
    simp only [ht, ite_true]
  · intro w hw
    have ht : w.headD false = false := Bool.eq_false_iff.mpr hw
    simp only [ht, Bool.false_eq_true, ite_false]

/-! ### Truth-table reductions and bounded quantifiers -/

private def ttTarget (n : ℕ) : ℤ := -((n + 1 : ℕ) : ℤ)
private def ttCount (w : List Bool) : ℕ := if w.getD 0 false then w.length else 0
private def ttQuery (x : List Bool × ℕ) : List Bool := x.1.drop x.2
private def ttCombine (x : List Bool × List Bool) : Bool :=
  x.2.getD 0 false ^^ x.2.getD 1 false
private def ttLang : Set (List Bool) :=
  {w | ttCombine (w, truthTableAnswers (ttQuery ⁻¹' language) ttCount w) = true}
private def bitLanguage : Set (List Bool × ℕ) := {x | x.1.getD x.2 false = true}

example : ttCount [true, false] = 2 ∧ ttCount [false, true] = 0 ∧
    (ttQuery ([true, false], 1)).length = 1 ∧ ttTarget 2 = -3 ∧
    (∏ i ∈ Finset.range 2, ttTarget (2 * 2 + 1 + i)) = 42 := by decide

example : [true, false] ∈ ttLang ∧ [true, true] ∉ ttLang ∧ [false, true] ∉ ttLang ∧
    truthTableAnswers (ttQuery ⁻¹' language) ttCount [] = [] := by
  simp [ttLang, truthTableAnswers, ttCount, ttQuery, language, ttCombine]

example : ttLang ∈ LWPP encBits ∧
    ({w | ∀ i < ttCount w, (w, i) ∈ bitLanguage} ∈ LWPP encBits ∧
      {w | ∃ i < ttCount w, (w, i) ∈ bitLanguage} ∈ WPP encBits) := by
  have hq : ComputableInPolyTime ttQuery (encProd encBits encUnary) encBits := by
    unfold ttQuery; fun_prop
  have hc : ComputableInPolyTime ttCount encBits encUnary := by unfold ttCount; fun_prop
  have hd : ComputableInPolyTime ttCombine (encProd encBits encBits) encBool := by
    unfold ttCombine; fun_prop
  have hbit : bitLanguage ∈ LWPP (encProd encBits encUnary) := by
    have ht : ComputableInPolyTime ttTarget encUnary encIntBin := by unfold ttTarget; fun_prop
    have hne : ∀ n, ttTarget n ≠ 0 := fun n => by dsimp [ttTarget]; lia
    let g (x : List Bool × ℕ) : ℤ :=
      if x.1.getD x.2 false then ttTarget ((encProd encBits encUnary) x).length else 0
    have hg : ComputableInPolyTime g (encProd encBits encUnary) encIntBin := by
      dsimp only [g]; fun_prop
    refine ⟨g, mem_GapP_of_polyTime hg, ttTarget, ht, hne, ?_, ?_⟩
    · intro x; cases h : x.1.getD x.2 false <;> simp only [g, h] <;> simp
    · intro x; change (x.1.getD x.2 false = true) ↔ _
      cases h : x.1.getD x.2 false <;> simp only [g, h] <;> simp [Ne.symm (hne _)]
  exact ⟨PolyTimeTruthTableReducible.mem_LWPP
      ⟨ttCount, ttQuery, ttCombine, ⟨hc, hq, hd⟩, fun _ => Iff.rfl⟩ twoTarget_mem_LWPP,
    ⟨forall_lt_mem_LWPP hbit hc, exists_lt_mem_WPP (LWPP_subset_WPP hbit) hc⟩⟩

example : (∀ i < ttCount [true, true], ([true, true], i) ∈ bitLanguage) ∧
    (¬ ∀ i < ttCount [true, false], ([true, false], i) ∈ bitLanguage) ∧
    (∃ i < ttCount [true, false], ([true, false], i) ∈ bitLanguage) ∧
    (¬ ∃ i < ttCount [false, true], ([false, true], i) ∈ bitLanguage) := by
  refine ⟨fun i hi => ?_, fun h => by have := h 1 (by decide); contradiction,
    ⟨0, by decide, rfl⟩, by simp [ttCount]⟩
  have : i = 0 ∨ i = 1 := by have h : i < 2 := hi; lia
  rcases this with rfl | rfl <;> rfl

/-! ### Two-sided disjoint targets (including zero target and empty sides) -/

private def tsGap (w : List Bool) : ℤ := if w.headD false then 0 else 1
private def yesTargets (n : ℕ) : List ℤ := 0 :: List.replicate n (-2)
private def noTargets (n : ℕ) : List ℤ := 1 :: List.replicate (2 * n) 3

example : yesTargets 2 = [0, -2, -2] ∧ noTargets 1 = [1, 3, 3] := ⟨rfl, rfl⟩

example : language ∈ LWPP encBits ∧ languageᶜ ∈ LWPP encBits ∧
    (Set.univ : Set (List Bool)) ∈ WPP encBits ∧ (∅ : Set (List Bool)) ∈ LWPP encBits := by
  have hgap : tsGap ∈ GapP encBits := mem_GapP_of_polyTime (by unfold tsGap; fun_prop)
  have hy : ComputableInPolyTime yesTargets encUnary (encList encIntBin) := by
    unfold yesTargets; fun_prop
  have hn : ComputableInPolyTime noTargets encUnary (encList encIntBin) := by
    unfold noTargets; fun_prop
  have hdisj : ∀ n, (yesTargets n).Disjoint (noTargets n) := fun n => by
    simp [yesTargets, noTargets, List.disjoint_left]
  have hacc : ∀ w ∈ language, tsGap w ∈ yesTargets w.length := fun w h => by
    have ht : w.headD false = true := h
    simp only [tsGap, ht, ite_true, yesTargets, List.mem_cons, true_or, eq_self]
  have hrej : ∀ w ∉ language, tsGap w ∈ noTargets w.length := fun w h => by
    have ht : w.headD false = false := Bool.eq_false_iff.mpr h
    simp only [tsGap, ht, Bool.false_eq_true, ite_false, noTargets, List.mem_cons, true_or, eq_self]
  exact ⟨mem_LWPP_of_disjoint_targets hgap hy hn hdisj hacc hrej,
    mem_LWPP_of_disjoint_targets hgap hn hy (fun n => (hdisj n).symm) hrej
      (fun w hw => hacc w (by simpa using hw)),
    mem_WPP_of_disjoint_targets (GapP.zero_mem (enc := encBits))
      (.const ([0] : List ℤ)) (.const ([] : List ℤ)) (by simp) (by simp) (by simp),
    mem_LWPP_of_disjoint_targets (GapP.zero_mem (enc := encBits))
      (.const ([] : List ℤ)) (.const ([0] : List ℤ)) (by simp) (by simp) (by simp)⟩

end CslibFrontierTests.WPP
