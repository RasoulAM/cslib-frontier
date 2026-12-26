/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Foundations.Data.BitString.List.LeastBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Ring

/-!
# Generic `Σ₃^P` Verifier for Lexicographically-First Hard Truth Tables

This module factors the common `Σ₃^P` verifier pattern shared by `HardTable`, `PH/Kannan`, and
`AvgKannan` (both polynomial-scale and exponentially padded):

* `Cslib.Complexity.firstHardSigma3Verifier`: given a guard `chk`, truth-table length `tableLen`,
  block-size polynomials `tablePoly` and `certPoly`, input projection `proj`, and sound/complete
  append-monotone refuter `refuter`, checks that a guessed truth table `T` is not refuted, every
  lexicographically earlier table `T'` is refuted, and `MCSP.tableValue T (proj x) = true`.
* `Cslib.Complexity.isAlternatingVerifier_firstHardSigma3`,
  `Cslib.Complexity.computableInPolyTime_firstHardSigma3`,
  `Cslib.Complexity.firstHardSigma3_mem_SigmaP_three`: alternating-verifier correctness,
  polynomial-time computability, and `SigmaP 3 enc` membership.
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-- Generic `Σ₃^P` verifier for the lexicographically-first hard truth table language guarded by
`chk x = true`, slicing `w₁` (`tb` bits), `w₂` (`tb + cb` bits), and `w₃` (`cb` bits) from `z.2`. -/
@[expose] noncomputable def firstHardSigma3Verifier {α : Type} (enc : α ↪ List Bool)
    (chk : α → Bool) (tableLen : α → ℕ) (tablePoly certPoly : Polynomial ℕ)
    (proj : α → List Bool) (refuter : α → List Bool → List Bool → Bool)
    (z : α × List Bool) : Bool :=
  let x := z.1
  let w := z.2
  let tb := tablePoly.eval (enc x).length
  let cb := certPoly.eval (enc x).length
  let T := w.take (tableLen x)
  let T' := (w.drop tb).take (tableLen x)
  chk x &&
    (!refuter x T (w.drop (2 * tb)) &&
      (!decide (BitString.binaryValue T' < BitString.binaryValue T) ||
        refuter x T' (w.drop (2 * tb + cb)))) &&
    MCSP.tableValue T (proj x)

private theorem firstHardSigma3Verifier_append {α : Type} (enc : α ↪ List Bool)
    (chk : α → Bool) (tableLen : α → ℕ) (tablePoly certPoly : Polynomial ℕ)
    (proj : α → List Bool) (refuter : α → List Bool → List Bool → Bool)
    (x : α) (hlen : tableLen x ≤ tablePoly.eval (enc x).length)
    {w₁ w₂ : List Bool} (h₁ : w₁.length = tablePoly.eval (enc x).length)
    (h₂ : w₂.length = tablePoly.eval (enc x).length + certPoly.eval (enc x).length)
    (w₃ : List Bool) :
    firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter
        (x, w₁ ++ (w₂ ++ w₃)) =
      (chk x &&
        (!refuter x (w₁.take (tableLen x)) (w₂.drop (tablePoly.eval (enc x).length) ++ w₃) &&
          (!decide (BitString.binaryValue (w₂.take (tableLen x)) <
              BitString.binaryValue (w₁.take (tableLen x))) ||
            refuter x (w₂.take (tableLen x)) w₃)) &&
        MCSP.tableValue (w₁.take (tableLen x)) (proj x)) := by
  have hw₁ : (w₁ ++ (w₂ ++ w₃)).take (tableLen x) = w₁.take (tableLen x) :=
    List.take_append_of_le_length (by rw [h₁]; exact hlen)
  have hw₂ : ((w₁ ++ (w₂ ++ w₃)).drop (tablePoly.eval (enc x).length)).take (tableLen x) =
      w₂.take (tableLen x) := by
    rw [← h₁, List.drop_left]
    exact List.take_append_of_le_length (by rw [h₂]; exact hlen.trans (Nat.le_add_right _ _))
  have hc : (w₁ ++ (w₂ ++ w₃)).drop (2 * tablePoly.eval (enc x).length) =
      w₂.drop (tablePoly.eval (enc x).length) ++ w₃ := by
    rw [Nat.two_mul, ← List.drop_drop, ← h₁, List.drop_left, h₁,
      List.drop_append_of_le_length (by rw [h₂]; exact Nat.le_add_right _ _)]
  have hc' : (w₁ ++ (w₂ ++ w₃)).drop
      (2 * tablePoly.eval (enc x).length + certPoly.eval (enc x).length) = w₃ := by
    rw [← List.append_assoc]
    exact List.drop_left' (by rw [List.length_append, h₁, h₂]; ring)
  simp only [firstHardSigma3Verifier, hw₁, hw₂, hc, hc']

/-- Alternating-verifier correctness for `firstHardSigma3Verifier`. -/
theorem isAlternatingVerifier_firstHardSigma3 {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} {tablePoly certPoly : Polynomial ℕ}
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    {Hard : α → List Bool → Prop} {L : Set α}
    (hL : ∀ x, x ∈ L ↔ chk x = true ∧
      ∃ T, BitString.IsLeastBinary (Hard x) T ∧
        MCSP.tableValue T (proj x) = true)
    (hlen_le : ∀ x, chk x = true → tableLen x ≤ tablePoly.eval (enc x).length)
    (hHard_len : ∀ x T, chk x = true → Hard x T → T.length = tableLen x)
    (hsound : ∀ x T w, chk x = true → T.length = tableLen x →
      refuter x T w = true → ¬ Hard x T)
    (hcomplete : ∀ x T, chk x = true → T.length = tableLen x → ¬ Hard x T →
      ∃ u : List Bool, u.length ≤ certPoly.eval (enc x).length ∧
        ∀ extra, refuter x T (u ++ extra) = true) :
    IsAlternatingVerifier enc true [tablePoly, tablePoly + certPoly, certPoly]
      (firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter) L := by
  intro x
  simp only [List.map_cons, List.map_nil, Polynomial.eval_add, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil]
  rw [hL x]
  set tb := tablePoly.eval (enc x).length
  set cb := certPoly.eval (enc x).length
  set M := tableLen x
  by_cases hchk : chk x = true
  · have hM : M ≤ tb := hlen_le x hchk
    constructor
    · rintro ⟨-, T, hT, hval⟩
      have hTlen : T.length = M := hHard_len x T hchk hT.1
      refine ⟨T ++ List.replicate (tb - M) false, by simp [hTlen]; omega, fun w₂ h₂ => ?_⟩
      have hT'len : (w₂.take M).length = M := by
        rw [List.length_take, Nat.min_eq_left (by rw [h₂]; exact hM.trans (Nat.le_add_right _ _))]
      obtain ⟨w₃, h₃, hw₃⟩ : ∃ w₃ : List Bool, w₃.length = cb ∧
          (BitString.binaryValue (w₂.take M) < BitString.binaryValue T →
            refuter x (w₂.take M) w₃ = true) := by
        by_cases hlt : BitString.binaryValue (w₂.take M) < BitString.binaryValue T
        · have hnotH : ¬ Hard x (w₂.take M) := fun hH => not_le.2 hlt (hT.2 _ hH)
          obtain ⟨u, hu, hV⟩ := hcomplete x (w₂.take M) hchk hT'len hnotH
          refine ⟨u ++ List.replicate (cb - u.length) false,
            by simp only [List.length_append, List.length_replicate]; omega, fun _ => hV _⟩
        · exact ⟨List.replicate cb false, by simp, fun h => absurd h hlt⟩
      refine ⟨w₃, h₃, ?_⟩
      rw [firstHardSigma3Verifier_append enc chk tableLen tablePoly certPoly proj refuter x hM
        (by simp [hTlen]; omega) h₂, show (T ++ List.replicate (tb - M) false).take M = T from by
          rw [← hTlen, List.take_left]]
      simp only [hchk, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
        decide_eq_false_iff_not, not_lt]
      refine ⟨⟨?_, ?_⟩, hval⟩
      · cases hc : refuter x T (w₂.drop tb ++ w₃)
        · rfl
        · exact absurd hT.1 (hsound x T _ hchk hTlen hc)
      · by_cases hlt : BitString.binaryValue (w₂.take M) < BitString.binaryValue T
        · exact Or.inr (hw₃ hlt)
        · exact Or.inl (not_lt.1 hlt)
    · rintro ⟨w₁, h₁, h⟩
      have hpad (u : List Bool) (hu : u.length ≤ tb + cb) :
          (u ++ List.replicate (tb + cb - u.length) false).length = tb + cb := by
        simp only [List.length_append, List.length_replicate]; omega
      have key (w₂ : List Bool) (h₂ : w₂.length = tb + cb) :
          ∃ w₃, w₃.length = cb ∧
            refuter x (w₁.take M) (w₂.drop tb ++ w₃) = false ∧
            (BitString.binaryValue (w₂.take M) < BitString.binaryValue (w₁.take M) →
              refuter x (w₂.take M) w₃ = true) ∧
            MCSP.tableValue (w₁.take M) (proj x) = true := by
        obtain ⟨w₃, h₃, hV⟩ := h w₂ h₂
        rw [firstHardSigma3Verifier_append enc chk tableLen tablePoly certPoly proj refuter x hM
          h₁ h₂] at hV
        simp only [hchk, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
          decide_eq_false_iff_not, not_lt] at hV
        exact ⟨w₃, h₃, hV.1.1, fun hlt => hV.1.2.resolve_left (not_le.2 hlt), hV.2⟩
      have hTlen : (w₁.take M).length = M := by
        rw [List.length_take, Nat.min_eq_left (by rw [h₁]; exact hM)]
      refine ⟨hchk, w₁.take M, ⟨?_, fun T' hT' => ?_⟩, ?_⟩
      · by_contra hnot
        obtain ⟨u, hu, hV⟩ := hcomplete x (w₁.take M) hchk hTlen hnot
        have hu_le : (List.replicate tb false ++ u).length ≤ tb + cb := by
          simp only [List.length_append, List.length_replicate]; omega
        obtain ⟨w₃, -, hw, -, -⟩ := key _ (hpad _ hu_le)
        rw [List.append_assoc, List.drop_left' (by simp), List.append_assoc, hV] at hw
        exact Bool.noConfusion hw
      · by_contra hlt
        have hT'len : T'.length = M := hHard_len x T' hchk hT'
        have hT'le : T'.length ≤ tb + cb := by omega
        obtain ⟨w₃, -, -, hw, -⟩ := key _ (hpad _ hT'le)
        have htake : (T' ++ List.replicate (tb + cb - T'.length) false).take M = T' := by
          rw [← hT'len, List.take_left]
        rw [htake] at hw
        exact hsound x T' w₃ hchk hT'len (hw (not_le.1 hlt)) hT'
      · obtain ⟨_, -, -, -, hw⟩ := key _ (hpad [] (Nat.zero_le _))
        exact hw
  · have hchk_f : chk x = false := Bool.eq_false_iff.mpr hchk
    constructor
    · rintro ⟨h, -⟩; exact absurd h hchk
    · rintro ⟨w₁, -, h⟩
      obtain ⟨w₃, -, hV⟩ := h (List.replicate (tb + cb) false) (by simp)
      simp only [firstHardSigma3Verifier, hchk_f, Bool.false_and] at hV
      exact Bool.noConfusion hV

/-- Polynomial-time computability of `firstHardSigma3Verifier`. -/
theorem computableInPolyTime_firstHardSigma3 {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} (tablePoly certPoly : Polynomial ℕ)
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    (hchk_pt : ComputableInPolyTime chk enc encBool)
    (htableLen_pt : ComputableInPolyTime tableLen enc encUnary)
    (hproj_pt : ComputableInPolyTime proj enc encBits)
    (hrefuter_pt : ∀ {T c : α × List Bool → List Bool},
      ComputableInPolyTime T (encProd enc encBits) encBits →
      ComputableInPolyTime c (encProd enc encBits) encBits →
      ComputableInPolyTime (fun z : α × List Bool => refuter z.1 (T z) (c z))
        (encProd enc encBits) encBool) :
    ComputableInPolyTime
      (firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter)
      (encProd enc encBits) encBool := by
  open ComputableInPolyTime in
  have hx : ComputableInPolyTime (fun z : α × List Bool => z.1) (encProd enc encBits) enc :=
    fst enc encBits
  have hw : ComputableInPolyTime (fun z : α × List Bool => z.2) (encProd enc encBits) encBits :=
    snd enc encBits
  have hlen := (encoding_length enc).comp hx
  have htb : ComputableInPolyTime (fun z : α × List Bool => tablePoly.eval (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval tablePoly).comp hlen
  have hcb : ComputableInPolyTime (fun z : α × List Bool => certPoly.eval (enc z.1).length)
      (encProd enc encBits) encUnary := (unary_eval certPoly).comp hlen
  have hM : ComputableInPolyTime (fun z : α × List Bool => tableLen z.1)
      (encProd enc encBits) encUnary := htableLen_pt.comp hx
  have hT := bitsTakeWithInput hw hM
  have hT' := bitsTakeWithInput (bitsDropWithInput hw htb) hM
  have hc := bitsDropWithInput hw (unary_mul' (const 2) htb)
  have hc' := bitsDropWithInput hw (unary_add' (unary_mul' (const 2) htb) hcb)
  have hnotV := bool_not.comp' (hrefuter_pt hT hc)
  have hlt := bool_not.comp' (binary_lt' (bitsBinaryValue.comp' hT') (bitsBinaryValue.comp' hT))
  have hV' := hrefuter_pt hT' hc'
  have hval := MCSP.computableInPolyTime_tableValue.comp (hT.prod (hproj_pt.comp hx))
  unfold firstHardSigma3Verifier
  exact bool_and' (bool_and' (hchk_pt.comp hx) (bool_and' hnotV (bool_or' hlt hV'))) hval

/-- **`SigmaP 3 enc` membership via `firstHardSigma3Verifier`**: packages
`computableInPolyTime_firstHardSigma3` and `isAlternatingVerifier_firstHardSigma3`. -/
theorem firstHardSigma3_mem_SigmaP_three {α : Type} {enc : α ↪ List Bool}
    {chk : α → Bool} {tableLen : α → ℕ} {tablePoly certPoly : Polynomial ℕ}
    {proj : α → List Bool} {refuter : α → List Bool → List Bool → Bool}
    {Hard : α → List Bool → Prop} {L : Set α}
    (hL : ∀ x, x ∈ L ↔ chk x = true ∧
      ∃ T, BitString.IsLeastBinary (Hard x) T ∧
        MCSP.tableValue T (proj x) = true)
    (hchk_pt : ComputableInPolyTime chk enc encBool)
    (htableLen_pt : ComputableInPolyTime tableLen enc encUnary)
    (hproj_pt : ComputableInPolyTime proj enc encBits)
    (hrefuter_pt : ∀ {T c : α × List Bool → List Bool},
      ComputableInPolyTime T (encProd enc encBits) encBits →
      ComputableInPolyTime c (encProd enc encBits) encBits →
      ComputableInPolyTime (fun z : α × List Bool => refuter z.1 (T z) (c z))
        (encProd enc encBits) encBool)
    (hlen_le : ∀ x, chk x = true → tableLen x ≤ tablePoly.eval (enc x).length)
    (hHard_len : ∀ x T, chk x = true → Hard x T → T.length = tableLen x)
    (hsound : ∀ x T w, chk x = true → T.length = tableLen x →
      refuter x T w = true → ¬ Hard x T)
    (hcomplete : ∀ x T, chk x = true → T.length = tableLen x → ¬ Hard x T →
      ∃ u : List Bool, u.length ≤ certPoly.eval (enc x).length ∧
        ∀ extra, refuter x T (u ++ extra) = true) :
    L ∈ SigmaP 3 enc :=
  ⟨_, firstHardSigma3Verifier enc chk tableLen tablePoly certPoly proj refuter, rfl,
    computableInPolyTime_firstHardSigma3 tablePoly certPoly hchk_pt htableLen_pt hproj_pt
      hrefuter_pt,
    isAlternatingVerifier_firstHardSigma3 hL hlen_le hHard_len hsound hcomplete⟩

end Cslib.Complexity
