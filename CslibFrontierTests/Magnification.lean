/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.MCSP.Magnification
import CslibFrontier.Computability.MCSP.Magnification.MergeTree
import CslibFrontier.Computability.MCSP.Magnification.MergeTree.Circuit
import CslibFrontier.Computability.MCSP.Magnification.MergeTree.Locality

/-!
# Tests for Hardness Magnification via Circuit-Min-Merge and the Merge Tree
-/

namespace Cslib.MCSP.Tests.Magnification

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP Turing.MultiTapeTM

-- The projection `x ↦ x 0` on 1 input has circuit complexity 0.
example : List.ofFn (truthTable 1 (fun x : BitString 1 => x 0)) ∈ GapMCSP.yesSet (fun _ => 0) ∧
    (GapMCSP.yesSet (fun _ => 0)).slice (2 ^ 1)
      (truthTable 1 (fun x : BitString 1 => x 0)) = true :=
  ⟨by rw [GapMCSP.ofFn_mem_yesSet_iff, Equiv.symm_apply_apply, complexity_single_proj],
   by rw [GapMCSP.slice_yesSet_eq_true_iff, Equiv.symm_apply_apply, complexity_single_proj]⟩

example : validCertificate 1 0 [false] = true ∧
    evalCertificate 1 0 [false] [false] = false ∧
    evalCertificate 1 0 [false] [true] = true ∧
    agreesOnPoint 2 0 [true] [false, false] [false, false] [false, false] [true, false] =
      true := by
  decide

-- Concrete yes-instance of `CircuitMinMergeLanguage` at `n = 1, s = 0, p = [], j = 0`.
example : (⟨⟨1, 0, [], 0⟩, [true, false, true, false]⟩ : MergeInput) ∈
    CircuitMinMergeLanguage := by
  refine ⟨rfl, rfl, [false], ⟨⟨rfl, by decide, fun x hx => ?_⟩, fun w' hw' hmerged => ?_⟩, rfl⟩
  · rcases List.length_eq_one_iff.1 hx with ⟨b, rfl⟩
    cases b <;> decide
  · rcases List.length_eq_one_iff.1 hw' with ⟨b, rfl⟩
    cases b <;> decide

-- Concrete no-instance at `j = 1` (unique valid certificate `[false]` has bit 0 equal to `false`).
example : (⟨⟨1, 0, [], 1⟩, [true, false, true, false]⟩ : MergeInput) ∉
    CircuitMinMergeLanguage := by
  rintro ⟨_, _, w, ⟨⟨hwlen, hvalid, _⟩, _⟩, hbit⟩
  rcases List.length_eq_one_iff.1 hwlen with ⟨b, rfl⟩
  cases b
  · exact Bool.false_ne_true hbit
  · exact Bool.false_ne_true hvalid

-- Concrete no-instance when a child validity bit is `false`.
example : (⟨⟨1, 0, [], 0⟩, [false, false, true, false]⟩ : MergeInput) ∉
    CircuitMinMergeLanguage := by
  rintro ⟨hok₀, _⟩
  exact Bool.false_ne_true hok₀

example : ComputableInPolyTime
    (fun a : MergeInput =>
      MergeInput.mk
        (MergeHeader.mk a.header.arity a.header.size a.header.subcube a.header.bitIndex)
        a.childStates)
    encMerge encMerge := by
  fun_prop

-- Concrete positive and negative witnesses for `SolvesSearchMCSP 2 0`: the two size-0 functions
-- on 2 inputs are the coordinate projections `x 0` and `x 1`, distinguished by truth-table entry
-- at `![false, true]`, with certificates `[false, false]` and `[true, false]`.
private def searchMCSP20Circuit : Circuit signature (2 ^ 2) (certLength 2 0) :=
  Circuit.pi fun j : Fin (certLength 2 0) =>
    if j.val = 0 then Circuit.wiring signature fun _ => BitString.equivFin 2 ![false, true]
    else Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0

private theorem solvesSearchMCSP_searchMCSP20Circuit :
    SolvesSearchMCSP 2 0 searchMCSP20Circuit := by
  intro T hT
  have hproj : ∃ i : Fin 2, (truthTable 2).symm T = fun x => x i := by
    by_contra h
    push Not at h
    exact Nat.not_lt.2 hT (one_le_complexity_single h)
  obtain ⟨i, hi⟩ := hproj
  have hTval : T (BitString.equivFin 2 ![false, true]) = (i == 1) := by
    have h := congrFun hi ![false, true]
    rw [truthTable_symm_apply] at h
    fin_cases i <;> simpa using h
  have hout : List.ofFn (searchMCSP20Circuit.eval interpretation T) = [i == 1, false] := by
    refine List.ext_getElem (by simp [certLength]) fun k hk _ => ?_
    simp only [List.length_ofFn, certLength] at hk
    match k with
    | 0 => simp [searchMCSP20Circuit, hTval]
    | 1 => simp [searchMCSP20Circuit, interpretation]
    | k + 2 => omega
  rw [hout]
  fin_cases i
  · refine ⟨by decide, fun x => ?_⟩
    have hx : List.ofFn x = [x 0, x 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    have hTx : Instance.function ⟨2, T, 0⟩ x = x 0 := congrFun hi x
    rw [hx, hTx]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simpa [hx0, hx1] using
      (by decide : evalCertificate 2 0 [false, false] [_, _] = _)
  · refine ⟨by decide, fun x => ?_⟩
    have hx : List.ofFn x = [x 0, x 1] := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    have hTx : Instance.function ⟨2, T, 0⟩ x = x 1 := congrFun hi x
    rw [hx, hTx]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simpa [hx0, hx1] using
      (by decide : evalCertificate 2 0 [true, false] [_, _] = _)

example : SolvesSearchMCSP 2 0 searchMCSP20Circuit ∧
    searchMCSP20Circuit.size = 1 ∧ searchMCSP20Circuit.depth ≤ 1 := by
  refine ⟨solvesSearchMCSP_searchMCSP20Circuit, ?_, ?_⟩
  · simp only [searchMCSP20Circuit, Circuit.size_pi]
    decide
  · refine Circuit.depth_pi_le _ fun j => ?_
    split_ifs <;> simp

-- Negative witness: a constant-certificate circuit fails `SolvesSearchMCSP 2 0` on `x ↦ x 1`.
example : ¬ SolvesSearchMCSP 2 0
    (Circuit.pi fun _ : Fin (certLength 2 0) =>
      Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0) := by
  intro hsol
  have ⟨_, heval⟩ := hsol (truthTable 2 fun x : BitString 2 => x 1)
    (mk_truthTable_mem_iff.2 (by simp [complexity_single_proj]))
  have hpt := heval ![false, true]
  have hout : List.ofFn
      ((Circuit.pi fun _ : Fin (certLength 2 0) =>
        Circuit.oneGate (σ := signature) (Op.const false) Fin.elim0).eval interpretation
          (truthTable 2 fun x : BitString 2 => x 1)) = [false, false] := by
    refine List.ext_getElem (by simp [certLength]) fun k hk _ => ?_
    simp only [List.length_ofFn, certLength] at hk
    match k with
    | 0 => simp [interpretation]
    | 1 => simp [interpretation]
    | k + 2 => omega
  have hx : List.ofFn (![false, true] : BitString 2) = [false, true] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [hout, hx, Instance.function, Equiv.symm_apply_apply] at hpt
  exact Bool.false_ne_true ((by decide : evalCertificate 2 0 [false, false] [false, true] = false)
    ▸ hpt)

-- Soundness bridge witness: decoding `searchMCSP20Circuit`'s output on `x ↦ x 1` via
-- `readCertificate` and `Circuit.ofCode` yields a size-0 circuit computing `x ↦ x 1`.
example :
    let r := readCertificate 2 0
      (List.ofFn (searchMCSP20Circuit.eval interpretation
        (truthTable 2 fun x : BitString 2 => x 1)))
    ∃ D : Circuit signature 2 1,
      Circuit.ofCode 2 1 (r.1, [r.2]) = some D ∧
      D.size ≤ 0 ∧
      D.Computes interpretation (single fun x : BitString 2 => x 1) :=
  solvesSearchMCSP_searchMCSP20Circuit.exists_circuit
    (f := fun x : BitString 2 => x 1) (by simp [complexity_single_proj])

-- Concrete decision circuit for `GapMCSP.yesSet (fun _ => 0)` at `n = 1` with explicit size
-- and depth bounds: `(GapMCSP.yesSet (fun _ => 0)).slice 2 T = (!T i₀) && T i₁`.
example : ∃ C : Circuit signature (2 ^ 1) 1,
    C.Computes interpretation (single ((GapMCSP.yesSet fun _ => 0).slice (2 ^ 1))) ∧
    C.size = 2 ∧ C.depth ≤ 2 := by
  let i₀ : Fin (2 ^ 1) := BitString.equivFin 1 ![false]
  let i₁ : Fin (2 ^ 1) := BitString.equivFin 1 ![true]
  let C : Circuit signature (2 ^ 1) 1 :=
    (Circuit.oneGate (σ := signature) Op.and id).comp
      (Circuit.pi ![Circuit.oneGate (σ := signature) Op.not fun _ => i₀,
        Circuit.wiring signature fun _ => i₁])
  refine ⟨C, Circuit.computes_single_iff.2 fun T => ?_, by simp [C, Fin.sum_univ_two], ?_⟩
  · rw [Bool.eq_iff_iff, GapMCSP.slice_yesSet_eq_true_iff]
    have hC : C.eval interpretation T 0 = (!(T i₀) && T i₁) := by
      simp [C, interpretation]
    rw [hC, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h0, h1⟩
      have heq : (truthTable 1).symm T = fun x : BitString 1 => x 0 := by
        funext x
        have hx : x = ![x 0] := funext fun j => by
          fin_cases j
          rfl
        rw [hx, truthTable_symm_apply]
        cases x 0
        · simpa [i₀] using h0
        · simpa [i₁] using h1
      rw [heq, complexity_single_proj]
    · intro hle
      have hproj : ∃ i : Fin 1, (truthTable 1).symm T = fun x => x i := by
        by_contra h
        push Not at h
        exact Nat.not_lt.2 hle (one_le_complexity_single h)
      obtain ⟨i, hi⟩ := hproj
      fin_cases i
      refine ⟨?_, ?_⟩
      · have h0 := congrFun hi ![false]
        rw [truthTable_symm_apply] at h0
        exact h0
      · have h1 := congrFun hi ![true]
        rw [truthTable_symm_apply] at h1
        exact h1
  · dsimp only [C]
    refine (Circuit.depth_comp_le _ _).trans <|
      Nat.add_le_add (Circuit.depth_oneGate _ _).le (Circuit.depth_pi_le (D := 1) _ fun j => ?_)
    fin_cases j
    · exact le_rfl
    · exact Nat.zero_le 1

-- Type-check witnesses for the strengthened simultaneous size-and-depth magnification API.
example (hNP : NP encBits ⊆ PPolyOn encBits) :
    ∃ c > 0, ∀ n s : ℕ, n ≤ s →
      ∃ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C ∧
        C.size ≤ 2 ^ n * c * (s + 1) ^ c ∧
        C.depth ≤ c * (s + 1) ^ c :=
  exists_circuit_searchMCSP_of_le_of_NP_subset_PPoly hNP

example (h : ∀ c > 0, ∃ n s : ℕ, n ≤ s ∧
      ∀ C : Circuit signature (2 ^ n) (certLength n s),
        SolvesSearchMCSP n s C →
        2 ^ n * c * (s + 1) ^ c < C.size ∨ c * (s + 1) ^ c < C.depth) :
    ¬ (NP encBits ⊆ PPolyOn encBits) ∧ P encBits ≠ NP encBits :=
  ⟨not_NP_subset_PPoly_of_searchMCSP_hard_of_le h, P_ne_NP_of_searchMCSP_hard_of_le h⟩

example (h : ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
      ∀ C : Circuit signature (2 ^ n) 1,
        C.Computes interpretation (single ((GapMCSP.yesSet s).slice (2 ^ n))) →
        2 ^ n * c * (n + s n + 1) ^ c < C.size ∨ c * (n + s n + 1) ^ c < C.depth) :
    ¬ (NP encBits ⊆ PPolyOn encBits) :=
  not_NP_subset_PPoly_of_yesSet_size_depth_hard h

end Cslib.MCSP.Tests.Magnification

namespace CslibFrontierTests.MagnificationMergeTree

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.MCSP.MergeTree

-- The one-node tree: a root leaf query on the whole truth table decides `MCSP[s]`.
example (s : ℕ → ℕ) (n : ℕ) (T : BitString (2 ^ n)) :
    encQuery (Query.ofNode n (s n) [] n true 0 (List.ofFn T)) ∈ oracle ↔
      (GapMCSP.yesSet s).slice (2 ^ n) T = true :=
  encQuery_ofNode_nil_mem_oracle_iff_leaf s T fun e => by simp

-- Node-query header length does not depend on the requested bit.
example (n s : ℕ) (p : List Bool) (k : ℕ) (leaf : Bool) (j j' : Fin (stateWidth n s))
    (v : List Bool) :
    (encQuery (Query.ofNode n s p k leaf j v)).length =
      (encQuery (Query.ofNode n s p k leaf j' v)).length := by
  rw [encQuery_ofNode, encQuery_ofNode _ _ _ _ _ j', List.length_append, List.length_append,
    length_encQuery_ofNode _ _ _ _ _ j.isLt.le, length_encQuery_ofNode _ _ _ _ _ j'.isLt.le]

-- Queries for different arities are distinct words.
example : encQuery (Query.ofNode 1 0 [] 0 true 0 []) ≠ encQuery (Query.ofNode 2 0 [] 0 true 0 []) :=
  fun h => by simpa [Query.ofNode] using congrArg Query.arity (encQuery.injective h)

-- Zero-level and one-level merge-tree circuit costs.
example (s : ℕ → ℕ) (n k : ℕ) (T : BitString (2 ^ n)) :
    (circuit n (s n) k 0).eval (oracleInterpretation oracle) T 0 =
        (GapMCSP.yesSet s).slice (2 ^ n) T ∧
      (circuit n (s n) k 0).program.cost OracleOp.queryWeight = 1 ∧
      (circuit n (s n) k 1).program.cost OracleOp.queryWeight = 1 + stateWidth n (s n) * 2 ^ k :=
  ⟨eval_circuit s (by simp) T, by simp [cost_program_circuit], by simp [cost_program_circuit]⟩

-- Concrete `[MMW19]` level counts and locality parameters.
example :
    mmwLevels 12 4 = 3 ∧
    mmwLevels 16 16 = 1 ∧
    128 * 16 / (Nat.log 2 16 + 2) + 1 = 342 ∧
    12 * (Nat.log 2 16 + 2) ^ 4 = 15552 ∧
    Nat.log 2 16 / Nat.log 2 (Nat.log 2 16 + 2) + 1 = 3 ∧
    129 * 16 / (Nat.log 2 16 + 2) + 3 = 347 := by
  have h4 : Nat.log 2 4 = 2 := by
    rw [show 4 = 2 ^ 2 by rfl, Nat.log_pow (by norm_num)]
  have h16 : Nat.log 2 16 = 4 := by
    rw [show 16 = 2 ^ 4 by rfl, Nat.log_pow (by norm_num)]
  have h6 : Nat.log 2 6 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  simp [mmwLevels, h4, h16, h6]

example :
    LocalCircuitClass (fun m => 128 * m / (Nat.log 2 m + 2) + 1)
      (fun m => 12 * (Nat.log 2 m + 2) ^ 4)
      (fun m => Nat.log 2 m / Nat.log 2 (Nat.log 2 m + 2) + 1)
      (fun m => 129 * m / (Nat.log 2 m + 2) + 3)
      (GapMCSP.yesSet (· + 2)) (GapMCSP.noSet (· + 2)) :=
  localCircuitClass_MCSP (s := (· + 2)) (fun _ => by omega) (fun _ => by omega)

end CslibFrontierTests.MagnificationMergeTree
