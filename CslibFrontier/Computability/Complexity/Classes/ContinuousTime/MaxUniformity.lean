/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalHigh
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Semantics
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Tactic.LogSpace

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges circuit-compilation uniformity obligations for both fixed-width and variable-length
integer `MAX` encodings:

* Over the fixed-width bounded encoding `encFixedBoundedMaxInstance B`,
  `fixedBoundedMaxShape_uniform`, `fixedBoundedMaxParams_uniform`, and `fixedBoundedMaxInit_uniform`
  discharge shape, raw-entry coordinate parameter extraction, and simplex-barycenter initialization
  in `ac0Discipline` (`LogspaceUniformAC 0`, hence also `nc1Discipline`), using the prefix and
  fixed-slice `AC⁰` DNF combinators from `MaxUniformity.Core`.
* Over the variable-length delimited encodings `encBoundedMaxInstance B` and `encMaxInstance`,
  `maxShape_uniform`, `boundedMaxShape_uniform`, `maxIndicatorParams_uniform`,
  `boundedMaxParams_uniform`, `maxInit_uniform`, and `boundedMaxInit_uniform` discharge shape,
  coordinate-indexed parameters, and simplex-barycenter initialization in `cpDiscipline`
  (`LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1 ⊆ LogspaceUniformNCAll`), compiled via the shared
  19-layer `TC⁰` builder `maxTC`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman,
  *A Theory of Complexity for Continuous Time Systems*][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 6a: `TC⁰ ⊆ NC¹ ⊆ NC` uniformity over variable-length `encIntList` -/

private theorem tc0_subset_ncAll {L : Language Bool} (hL : L ∈ LogspaceUniformTC 0) :
    L ∈ LogspaceUniformNCAll :=
  Set.mem_iUnion.mpr ⟨1, LogspaceUniformTC_zero_subset_LogspaceUniformNC_one hL⟩

private def maxTCLang (q : MaxTCQuery) : Language Bool :=
  {w : List Bool | evalL q 18 w.length (fun i => w[i.val]) 0 0 0 0 = true}

private theorem evalL_ofFn_getElem (q : MaxTCQuery) (l N : ℕ) (x : BitString N) :
    evalL q l (List.ofFn x).length (fun i => (List.ofFn x)[i.val]) 0 0 0 0 =
      evalL q l N x 0 0 0 0 := by
  have h : ∀ (M : ℕ) (y : BitString M) (hMN : M = N),
      (∀ i : Fin M, y i = x (Fin.cast hMN i)) →
      evalL q l M y 0 0 0 0 = evalL q l N x 0 0 0 0 := by
    rintro _ y rfl hy
    have hyx : y = x := funext hy
    rw [hyx]
  exact h _ _ List.length_ofFn fun i => by simp [Fin.cast]

private theorem maxTC_hval_gate (q : MaxTCQuery) (l N : ℕ) (x : BitString N)
    (g : Fin ((maxTC q l).numG N)) :
    maxVal q N x (N + g.val) =
      Unbounded.extInterpretation majority ((maxTC q l).op N g.val)
        (fun j => maxVal q N x ((maxTC q l).wireAt N g.val j.val)) := by
  have hl : layerIdx g.val N < 19 := (Nat.div_lt_iff_lt_mul (stride4_pos N)).mpr
    (by simpa [maxTC_numG, Nat.mul_comm] using g.isLt)
  have hval_lhs : maxVal q N x (N + g.val) = evalL q (layerIdx g.val N) N x
      (coordA g.val N) (coordB g.val N) (coordC g.val N) (coordD g.val N) := by simp [maxVal]
  rw [hval_lhs, maxTC_op]
  simp_rw [maxTC_wireAt]
  dsimp only [maxTCOp, maxTCWireAt]
  rcases hl_eq : layerIdx g.val N with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | l'
  · exact evalL_0 q x
  · exact evalL_1 q x
  · exact evalL_2 q x
  · exact evalL_3 q x
  · exact evalL_4 q x
  · exact evalL_5 q x
  · exact evalL_6 q x
  · exact evalL_7 q x
  · exact evalL_8 q x
  · exact evalL_9 q x
  · exact evalL_10 q x
  · exact evalL_11 q x
  · exact evalL_12 q x
  · exact evalL_13 q x
  · exact evalL_14 q x
  · exact evalL_15 q x
  · exact evalL_16 q x
  · exact evalL_17 q x
  · exact evalL_18 q x
  · omega

private theorem maxTCLang_mem_ncAll (q : MaxTCQuery) : maxTCLang q ∈ LogspaceUniformNCAll := by
  refine tc0_subset_ncAll
    ((maxTC q 18).mem_logspaceUniformTC_zero (maxTCLang q) (maxVal q)
      (fun _ x i => by simp [maxVal, i.isLt]) (maxTC_hval_gate q 18) fun N x => ?_)
  rw [maxTC_outW q le_rfl N, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
  change evalL q 18 N x 0 0 0 0 = true ↔
    evalL q 18 (List.ofFn x).length (fun i => (List.ofFn x)[i.val]) 0 0 0 0 = true
  rw [evalL_ofFn_getElem]

private theorem mem_maxTCLang_iff {q : MaxTCQuery} {w : List Bool} :
    w ∈ maxTCLang q ↔ evalL q 18 w.length (fun i => w[i.val]) 0 0 0 0 = true :=
  Iff.rfl

private theorem shape_eval_mem (a : MaxInstance) (i : ℕ) :
    encBitQuery encMaxInstance (i, a) ∈ maxTCLang .shape ↔ i < a.entries.length := by
  rw [mem_maxTCLang_iff]
  exact shape_eval a i (fun r => (encBitQuery encMaxInstance (i, a))[r.val]) List.ofFn_getElem

private theorem encBitQuery_boundedMax (B i : ℕ) (a : BoundedMaxInstance B) :
    encBitQuery (encBoundedMaxInstance B) (i, a) =
      encBitQuery encMaxInstance (i, a.toMaxInstance) :=
  rfl

private theorem encVecBitQuery_boundedMax (B i j : ℕ) (a : BoundedMaxInstance B) :
    encVecBitQuery (encBoundedMaxInstance B) (i, j, a) =
      encVecBitQuery encMaxInstance (i, j, a.toMaxInstance) :=
  rfl

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) extraction of the input dimension `a.entries.length` for
arbitrary-bit-width `MaxInstance` over variable-length `encMaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn cpDiscipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) where
  polyOutLen := ⟨fun L => L, by fun_prop, fun a => by
    rw [encUnary_apply, List.length_replicate]
    exact length_le_length_encList encIntBin a.entries⟩
  exists_bitLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [shape_eval_mem a i, encUnary_apply]
    constructor
    · intro hi
      simp [hi]
    · intro hget
      by_contra hge
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hge)] at hget
      cases hget⟩
  exists_lenLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [encUnary_apply, List.length_replicate]
    exact shape_eval_mem a i⟩

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) extraction of the input dimension `a.entries.length` for
`BoundedMaxInstance B` over variable-length `encBoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn cpDiscipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) where
  polyOutLen := ⟨fun L => L, by fun_prop, fun a => by
    rw [encUnary_apply, List.length_replicate]
    exact length_le_length_encList encIntBin a.entries⟩
  exists_bitLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [encBitQuery_boundedMax, shape_eval_mem a.toMaxInstance i, encUnary_apply]
    constructor
    · intro hi
      simp [hi]
    · intro hget
      by_contra hge
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hge)] at hget
      cases hget⟩
  exists_lenLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [encBitQuery_boundedMax, encUnary_apply, List.length_replicate]
    exact shape_eval_mem a.toMaxInstance i⟩

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) coordinate-indexed extraction of the `{2, 3}` unique-maximum
indicator parameters `maxIndicatorParams a` over variable-length `encMaxInstance`. -/
theorem maxIndicatorParams_uniform :
    VecBitComputableIn cpDiscipline.paramClass encMaxInstance encRat
      (fun a => List.ofFn (maxIndicatorParams a)) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun a => by
    rw [List.length_ofFn]
    exact length_le_length_encList encIntBin a.entries⟩
  polyElemLen := ⟨fun _ => 8, by fun_prop, fun a i => by
    simp only [Fin.getElem_fin, List.getElem_ofFn, maxIndicatorParams]
    split_ifs
    · rw [encRat_three_eq]
      decide
    · rw [encRat_two_eq]
      decide⟩
  exists_vecLenLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [List.length_ofFn]
    exact shape_eval_mem a i⟩
  exists_coordBitLang := ⟨maxTCLang .indicatorBit, maxTCLang_mem_ncAll .indicatorBit,
    fun a i j => by
      rw [mem_maxTCLang_iff,
        indicatorBit_eval a i j (fun r => (encVecBitQuery encMaxInstance (i, j, a))[r.val])
          List.ofFn_getElem]
      simp only [List.length_ofFn, List.getElem_ofFn]⟩
  exists_coordLenLang := ⟨maxTCLang .indicatorLen, maxTCLang_mem_ncAll .indicatorLen,
    fun a i j => by
      rw [mem_maxTCLang_iff,
        indicatorLen_eval a i j (fun r => (encVecBitQuery encMaxInstance (i, j, a))[r.val])
          List.ofFn_getElem]
      simp only [List.length_ofFn, List.getElem_ofFn]
      refine ⟨fun ⟨hi, hj⟩ => ⟨hi, ?_⟩, fun ⟨hi, hj⟩ => ⟨hi, ?_⟩⟩
      · have hlen8 : (encRat (maxIndicatorParams a ⟨i, hi⟩)).length = 8 := by
          dsimp only [maxIndicatorParams]
          split_ifs
          · rw [encRat_three_eq]
            rfl
          · rw [encRat_two_eq]
            rfl
        omega
      · have hlen8 : (encRat (maxIndicatorParams a ⟨i, hi⟩)).length = 8 := by
          dsimp only [maxIndicatorParams]
          split_ifs
          · rw [encRat_three_eq]
            rfl
          · rw [encRat_two_eq]
            rfl
        omega⟩

private theorem length_encRat_intCast_le (z : ℤ) :
    (encRat (z : ℚ)).length ≤ (delimit (encIntBin z)).length + 1 := by
  have hnum : (z : ℚ).num = z := Rat.num_intCast z
  have hden : (z : ℚ).den = 1 := Rat.den_intCast z
  simp only [encRat_apply, encRatData, encProd_apply, hnum, hden, encNat_apply,
    show (1 : ℕ).bits = [true] from rfl, List.length_append, List.length_singleton, le_refl]

private theorem length_delimit_elem_le_encIntList (entries : List ℤ) (i : ℕ)
    (hi : i < entries.length) :
    (delimit (encIntBin entries[i])).length ≤ (encIntList entries).length := by
  induction entries generalizing i with
  | nil => simp at hi
  | cons z rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, encIntList, encList_cons, List.length_append]
      exact Nat.le_add_right _ _
    | succ i =>
      simp only [List.getElem_cons_succ, encIntList, encList_cons, List.length_append]
      exact (ih i (Nat.lt_of_succ_lt_succ hi)).trans (Nat.le_add_left _ _)

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) coordinate-indexed extraction of raw rational parameters
`maxParams a.toMaxInstance` over variable-length `encBoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    VecBitComputableIn cpDiscipline.paramClass (encBoundedMaxInstance B) encRat
      (fun a => List.ofFn (maxParams a.toMaxInstance)) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun a => by
    rw [List.length_ofFn]
    exact length_le_length_encList encIntBin a.entries⟩
  polyElemLen := ⟨fun L => L + 1, by fun_prop, fun a i => by
    have hi' : i.val < a.entries.length := by simpa using i.isLt
    simp only [Fin.getElem_fin, List.getElem_ofFn, maxParams]
    exact (length_encRat_intCast_le a.entries[i.val]).trans
      (Nat.add_le_add_right (length_delimit_elem_le_encIntList a.entries i.val hi') 1)⟩
  exists_vecLenLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    rw [encBitQuery_boundedMax, List.length_ofFn]
    exact shape_eval_mem a.toMaxInstance i⟩
  exists_coordBitLang := ⟨maxTCLang .paramBit, maxTCLang_mem_ncAll .paramBit, fun a i j => by
    rw [encVecBitQuery_boundedMax, mem_maxTCLang_iff,
      paramBit_eval a.toMaxInstance i j
        (fun r => (encVecBitQuery encMaxInstance (i, j, a.toMaxInstance))[r.val])
        List.ofFn_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]⟩
  exists_coordLenLang := ⟨maxTCLang .paramLen, maxTCLang_mem_ncAll .paramLen, fun a i j => by
    rw [encVecBitQuery_boundedMax, mem_maxTCLang_iff,
      paramLen_eval a.toMaxInstance i j
        (fun r => (encVecBitQuery encMaxInstance (i, j, a.toMaxInstance))[r.val])
        List.ofFn_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]⟩

private theorem init_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (toMax : α → MaxInstance)
    (henc : ∀ a, enc a = encMaxInstance (toMax a)) :
    VecBitComputableIn cpDiscipline.initClass enc encRat
      (fun a => List.ofFn fun _ : Fin (toMax a).entries.length =>
        (((toMax a).entries.length : ℚ))⁻¹) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun a => by
    rw [List.length_ofFn, henc a]
    exact length_le_length_encList encIntBin (toMax a).entries⟩
  polyElemLen := ⟨fun L => 5 + L, by fun_prop, fun a i => by
    have hm : 0 < (toMax a).entries.length :=
      Nat.lt_of_lt_of_le (by decide : 0 < 2) (toMax a).two_le_length
    have hsz : (toMax a).entries.length.size ≤ (toMax a).entries.length :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have hl : (toMax a).entries.length ≤ (enc a).length := by
      rw [henc a]
      exact length_le_length_encList encIntBin (toMax a).entries
    simp only [Fin.getElem_fin, List.getElem_ofFn, encRat_inv_length hm]
    omega⟩
  exists_vecLenLang := ⟨maxTCLang .shape, maxTCLang_mem_ncAll .shape, fun a i => by
    have hq : encBitQuery enc (i, a) = encBitQuery encMaxInstance (i, toMax a) := by
      simp [encBitQuery, encProd_apply, henc a]
    rw [hq, List.length_ofFn]
    exact shape_eval_mem (toMax a) i⟩
  exists_coordBitLang := ⟨maxTCLang .initBit, maxTCLang_mem_ncAll .initBit, fun a i j => by
    have hq : encVecBitQuery enc (i, j, a) = encVecBitQuery encMaxInstance (i, j, toMax a) := by
      simp [encVecBitQuery, encProd_apply, henc a]
    rw [hq, mem_maxTCLang_iff,
      initBit_eval (toMax a) i j
        (fun r => (encVecBitQuery encMaxInstance (i, j, toMax a))[r.val])
        List.ofFn_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn, exists_prop]⟩
  exists_coordLenLang := ⟨maxTCLang .initLen, maxTCLang_mem_ncAll .initLen, fun a i j => by
    have hq : encVecBitQuery enc (i, j, a) = encVecBitQuery encMaxInstance (i, j, toMax a) := by
      simp [encVecBitQuery, encProd_apply, henc a]
    rw [hq, mem_maxTCLang_iff,
      initLen_eval (toMax a) i j
        (fun r => (encVecBitQuery encMaxInstance (i, j, toMax a))[r.val])
        List.ofFn_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn, exists_prop]⟩

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) coordinate-indexed initialization of the simplex barycenter
`(1/m, ..., 1/m)` over variable-length `encMaxInstance`. -/
theorem maxInit_uniform :
    VecBitComputableIn cpDiscipline.initClass encMaxInstance encRat
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_tc encMaxInstance id fun _ => rfl

/-- Uniform `NC` (`TC⁰ ⊆ NC¹ ⊆ NC`) coordinate-indexed initialization of the simplex barycenter
`(1/m, ..., 1/m)` over variable-length `encBoundedMaxInstance B`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    VecBitComputableIn cpDiscipline.initClass (encBoundedMaxInstance B) encRat
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_tc (encBoundedMaxInstance B) BoundedMaxInstance.toMaxInstance fun _ => rfl

/-! ### Part 6b: `LogspaceUniformAC 0` uniformity over fixed-width `encFixedBoundedMaxInstance B` -/

private def fixedShapeLang (B : ℕ) : Language Bool :=
  {w : List Bool | ∃ (k : ℕ) (u : List Bool),
    w = encProd encUnary encBits (k, u) ∧ decide ((k + 1) * B.size ≤ u.length) = true}

private theorem fixedShapeLang_mem_ac0 (B : ℕ) :
    fixedShapeLang B ∈ LogspaceUniformAC 0 :=
  mem_LogspaceUniformAC_zero_onePrefix (fun k len => decide ((k + 1) * B.size ≤ len)) (by logspace)

private theorem mem_fixedShapeLang_iff (B : ℕ) (a : BoundedMaxInstance B) (i : ℕ) :
    encBitQuery (encFixedBoundedMaxInstance B) (i, a) ∈ fixedShapeLang B ↔
      i < a.entries.length := by
  have hB : 2 ≤ B := a.two_le_bound
  have hw : 0 < B.size := Nat.size_pos.mpr (by omega)
  simp only [fixedShapeLang, decide_eq_true_eq]
  constructor
  · rintro ⟨k, u, heq, hle⟩
    have hq : encProd encUnary encBits (i, encFixedBoundedMaxInstance B a) =
        encProd encUnary encBits (k, u) := heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encProd encUnary encBits).injective hq)
    rw [length_encFixedBoundedMaxInstance, Nat.add_mul, one_mul] at hle
    exact Nat.lt_of_mul_lt_mul_right (by omega : i * B.size < a.entries.length * B.size)
  · intro hi
    refine ⟨i, encFixedBoundedMaxInstance B a, rfl, ?_⟩
    rw [length_encFixedBoundedMaxInstance]
    exact Nat.mul_le_mul_right B.size hi

/-- Uniform `AC⁰` extraction of the input dimension `a.entries.length` over the fixed-width
encoding `encFixedBoundedMaxInstance B`. -/
theorem fixedBoundedMaxShape_uniform (B : ℕ) :
    BitComputableIn ac0Discipline.paramClass (encFixedBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) where
  polyOutLen := ⟨fun L => L, by fun_prop, fun a => by
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
    rw [encUnary_apply, List.length_replicate, length_encFixedBoundedMaxInstance]
    exact Nat.le_mul_of_pos_right _ hw⟩
  exists_bitLang := ⟨fixedShapeLang B, fixedShapeLang_mem_ac0 B, fun a i => by
    rw [mem_fixedShapeLang_iff B a i, encUnary_apply]
    constructor
    · intro hi
      simp [hi]
    · intro hget
      by_contra hge
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hge)] at hget
      cases hget⟩
  exists_lenLang := ⟨fixedShapeLang B, fixedShapeLang_mem_ac0 B, fun a i => by
    rw [encUnary_apply, List.length_replicate]
    exact mem_fixedShapeLang_iff B a i⟩

private theorem length_encRat_nat_le (B : ℕ) {n : ℕ} (hn : n ≤ B) :
    (encRat (n : ℚ)).length ≤ 2 * B.size + 4 := by
  have h1 : (encRat ((n : ℤ) : ℚ)).length ≤ (delimit (encIntBin (n : ℤ))).length + 1 :=
    length_encRat_intCast_le (n : ℤ)
  rw [Int.cast_natCast, length_delimit, length_encIntBin, Int.natAbs_natCast] at h1
  have hsz : n.size ≤ B.size := Nat.size_le_size hn
  omega

private theorem fixedSlice_eq_entry_iff (B : ℕ) (a : BoundedMaxInstance B)
    (i : ℕ) (hi : i < a.entries.length) (v : Fin (B + 1)) :
    (∀ r : Fin B.size, (encFixedBoundedMaxInstance B a)[i * B.size + r.val]? =
      some (v.val.testBit r.val)) ↔ v.val = a.entries[i].toNat := by
  have hpos : 0 < a.entries[i] := a.pos ⟨i, hi⟩
  have hle : a.entries[i] ≤ B := a.le_bound ⟨i, hi⟩
  have hnat_le : a.entries[i].toNat ≤ B := by omega
  constructor
  · intro hall
    refine Nat.eq_of_testBit_eq fun r => ?_
    by_cases hr : r < B.size
    · have h1 := hall ⟨r, hr⟩
      rw [getElem?_encFixedBoundedMaxInstance B a ⟨i, hi⟩ ⟨r, hr⟩, Option.some.injEq] at h1
      exact h1.symm
    · have hpow : B < 2 ^ r :=
        (Nat.size_le.mp le_rfl).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hr))
      rw [Nat.testBit_lt_two_pow (by omega : v.val < 2 ^ r),
        Nat.testBit_lt_two_pow (by omega : a.entries[i].toNat < 2 ^ r)]
  · intro hveq r
    rw [getElem?_encFixedBoundedMaxInstance B a ⟨i, hi⟩ r, Fin.getElem_fin, hveq]

private def fixedSliceLang (B J : ℕ) (Q : Fin (B + 1) → Fin J → Bool) : Language Bool :=
  {bs : List Bool | ∃ (i' : ℕ) (j' : Fin J) (v : Fin (B + 1)) (u : List Bool),
    bs = encVecBitQuery encBits (i', j'.val, u) ∧ (i' + 1) * B.size ≤ u.length ∧
      (∀ r : Fin B.size, u[i' * B.size + r.val]? = some (v.val.testBit r.val)) ∧ Q v j' = true}

private theorem mem_fixedSliceLang_iff (B : ℕ) (J : ℕ)
    (Q : Fin (B + 1) → Fin J → Bool) (a : BoundedMaxInstance B) (i j : ℕ) :
    encVecBitQuery (encFixedBoundedMaxInstance B) (i, j, a) ∈ fixedSliceLang B J Q ↔
      ∃ hi : i < a.entries.length, ∃ hj : j < J,
        Q ⟨a.entries[i].toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (a.le_bound ⟨i, hi⟩))⟩
          ⟨j, hj⟩ = true := by
  have hB : 2 ≤ B := a.two_le_bound
  have hw : 0 < B.size := Nat.size_pos.mpr (by omega)
  change (∃ (i' : ℕ) (j' : Fin J) (v : Fin (B + 1)) (u : List Bool), _) ↔ _
  constructor
  · rintro ⟨i', j', v, u, heq, hlen, hbits, hQ⟩
    have hq : encVecBitQuery encBits (i, j, encFixedBoundedMaxInstance B a) =
        encVecBitQuery encBits (i', j'.val, u) := heq
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective hq)
    rw [length_encFixedBoundedMaxInstance, Nat.add_mul, one_mul] at hlen
    have hi : i < a.entries.length :=
      Nat.lt_of_mul_lt_mul_right (by omega : i * B.size < a.entries.length * B.size)
    have hv_lt : a.entries[i].toNat < B + 1 :=
      Nat.lt_succ_of_le (Int.toNat_le.mpr (a.le_bound ⟨i, hi⟩))
    have hv : v = ⟨a.entries[i].toNat, hv_lt⟩ :=
      Fin.ext ((fixedSlice_eq_entry_iff B a i hi v).mp hbits)
    exact ⟨hi, j'.isLt, hv ▸ hQ⟩
  · rintro ⟨hi, hj, hQ⟩
    have hv_lt : a.entries[i].toNat < B + 1 :=
      Nat.lt_succ_of_le (Int.toNat_le.mpr (a.le_bound ⟨i, hi⟩))
    let v : Fin (B + 1) := ⟨a.entries[i].toNat, hv_lt⟩
    refine ⟨i, ⟨j, hj⟩, v, encFixedBoundedMaxInstance B a, rfl, ?_,
      (fixedSlice_eq_entry_iff B a i hi v).mpr rfl, hQ⟩
    rw [length_encFixedBoundedMaxInstance]
    exact Nat.mul_le_mul_right B.size hi

private theorem fixedBoundedMaxParams_slice_iff (B : ℕ)
    (Q : Fin (B + 1) → Fin (2 * B.size + 4) → Bool) (P : ℚ → ℕ → Prop)
    (hQP : ∀ (v : Fin (B + 1)) (j : ℕ),
      (∃ hj : j < 2 * B.size + 4, Q v ⟨j, hj⟩ = true) ↔ P (v.val : ℚ) j)
    (a : BoundedMaxInstance B) (i j : ℕ) :
    encVecBitQuery (encFixedBoundedMaxInstance B) (i, j, a) ∈
      fixedSliceLang B (2 * B.size + 4) Q ↔
      ∃ hi : i < (List.ofFn (maxParams a.toMaxInstance)).length,
        P ((List.ofFn (maxParams a.toMaxInstance))[i]) j := by
  rw [mem_fixedSliceLang_iff B (2 * B.size + 4) Q a i j]
  simp only [List.length_ofFn, List.getElem_ofFn]
  refine exists_congr fun hi => ?_
  have hpos : 0 < a.entries[i] := a.pos ⟨i, hi⟩
  have hle : a.entries[i] ≤ B := a.le_bound ⟨i, hi⟩
  have hcast : maxParams a.toMaxInstance ⟨i, hi⟩ = ((a.entries[i].toNat : ℕ) : ℚ) := by
    simp only [maxParams]
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ a.entries[i])).symm
  rw [hcast]
  exact hQP ⟨a.entries[i].toNat, by omega⟩ j

/-- Uniform `AC⁰` coordinate-indexed extraction of raw rational parameters
`maxParams a.toMaxInstance` over the fixed-width encoding `encFixedBoundedMaxInstance B`. -/
theorem fixedBoundedMaxParams_uniform (B : ℕ) :
    VecBitComputableIn ac0Discipline.paramClass (encFixedBoundedMaxInstance B) encRat
      (fun a => List.ofFn (maxParams a.toMaxInstance)) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun a => by
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
    rw [List.length_ofFn, length_encFixedBoundedMaxInstance]
    exact Nat.le_mul_of_pos_right _ hw⟩
  polyElemLen := ⟨fun _ => 2 * B.size + 4, by fun_prop, fun a i => by
    have hi : i.val < a.entries.length := by simpa using i.isLt
    have hpos : 0 < a.entries[i.val] := a.pos ⟨i.val, hi⟩
    have hle : a.entries[i.val] ≤ B := a.le_bound ⟨i.val, hi⟩
    have hcast : maxParams a.toMaxInstance ⟨i.val, hi⟩ = ((a.entries[i.val].toNat : ℕ) : ℚ) := by
      simp only [maxParams]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ a.entries[i.val])).symm
    simp only [Fin.getElem_fin, List.getElem_ofFn, hcast]
    exact length_encRat_nat_le B (by omega)⟩
  exists_vecLenLang := ⟨fixedShapeLang B, fixedShapeLang_mem_ac0 B, fun a i => by
    rw [List.length_ofFn]
    exact mem_fixedShapeLang_iff B a i⟩
  exists_coordBitLang := by
    let Q : Fin (B + 1) → Fin (2 * B.size + 4) → Bool := fun v j =>
      (encRat (v.val : ℚ)).getD j.val false
    refine ⟨fixedSliceLang B (2 * B.size + 4) Q,
      mem_LogspaceUniformAC_zero_twoPrefix_fixedSlice B.size (2 * B.size + 4) (B + 1) Q,
      fixedBoundedMaxParams_slice_iff B Q (fun q j => (encRat q)[j]? = some true) fun v j => ?_⟩
    simp only [Q, List.getD_eq_getElem?_getD, Option.getD_eq_iff, Bool.false_eq_true, and_false,
      or_false]
    refine ⟨fun ⟨_, h⟩ => h, fun h => ⟨?_, h⟩⟩
    have hlt : j < (encRat (v.val : ℚ)).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      cases h
    exact hlt.trans_le (length_encRat_nat_le B (Nat.le_of_lt_succ v.isLt))
  exists_coordLenLang := by
    let Q : Fin (B + 1) → Fin (2 * B.size + 4) → Bool := fun v j =>
      decide (j.val < (encRat (v.val : ℚ)).length)
    refine ⟨fixedSliceLang B (2 * B.size + 4) Q,
      mem_LogspaceUniformAC_zero_twoPrefix_fixedSlice B.size (2 * B.size + 4) (B + 1) Q,
      fixedBoundedMaxParams_slice_iff B Q (fun q j => j < (encRat q).length) fun v j => ?_⟩
    simp only [Q, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h,
      fun h => ⟨h.trans_le (length_encRat_nat_le B (Nat.le_of_lt_succ v.isLt)), h⟩⟩

private def fixedTwoPrefixLang (P : ℕ × ℕ → ℕ → Bool) : Language Bool :=
  {bs : List Bool | ∃ (i' j' : ℕ) (u : List Bool),
    bs = encVecBitQuery encBits (i', j', u) ∧ P (i', j') u.length = true}

private theorem mem_fixedTwoPrefix_iff (B : ℕ) (P : ℕ × ℕ → ℕ → Bool)
    (a : BoundedMaxInstance B) (i j : ℕ) :
    encVecBitQuery (encFixedBoundedMaxInstance B) (i, j, a) ∈ fixedTwoPrefixLang P ↔
      P (i, j) (a.entries.length * B.size) = true := by
  change (∃ (i' j' : ℕ) (u : List Bool), _) ↔ _
  constructor
  · rintro ⟨i', j', u, heq, hPu⟩
    have hq : encVecBitQuery encBits (i, j, encFixedBoundedMaxInstance B a) =
        encVecBitQuery encBits (i', j', u) := heq
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj ((encVecBitQuery encBits).injective hq)
    simpa only [length_encFixedBoundedMaxInstance] using hPu
  · intro hP
    exact ⟨i, j, encFixedBoundedMaxInstance B a, rfl,
      by simpa only [length_encFixedBoundedMaxInstance] using hP⟩

/-- Uniform `AC⁰` coordinate-indexed initialization of the simplex barycenter `(1/m, ..., 1/m)`
over the fixed-width encoding `encFixedBoundedMaxInstance B`. -/
theorem fixedBoundedMaxInit_uniform (B : ℕ) :
    VecBitComputableIn ac0Discipline.initClass (encFixedBoundedMaxInstance B) encRat
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) where
  polyVecLen := ⟨fun L => L, by fun_prop, fun a => by
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
    rw [List.length_ofFn, length_encFixedBoundedMaxInstance]
    exact Nat.le_mul_of_pos_right _ hw⟩
  polyElemLen := ⟨fun L => 5 + L, by fun_prop, fun a i => by
    have hm : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 1 ≤ B.size := Nat.size_pos.mpr (by omega)
    have hsz : a.entries.length.size ≤ a.entries.length := Nat.size_le.mpr Nat.lt_two_pow_self
    have hl : a.entries.length ≤ (encFixedBoundedMaxInstance B a).length := by
      rw [length_encFixedBoundedMaxInstance]
      exact Nat.le_mul_of_pos_right _ hw
    simp only [Fin.getElem_fin, List.getElem_ofFn, encRat_inv_length hm]
    omega⟩
  exists_vecLenLang := ⟨fixedShapeLang B, fixedShapeLang_mem_ac0 B, fun a i => by
    rw [List.length_ofFn]
    exact mem_fixedShapeLang_iff B a i⟩
  exists_coordBitLang := by
    let P : ℕ × ℕ → ℕ → Bool := fun ij len =>
      let m := len / B.size
      decide (ij.1 < m) && decide (ij.2 < 5 + m.size) && rawInvRatBit m ij.2
    have hP : ComputableInLogSpace (fun p : (ℕ × ℕ) × ℕ => P p.1 p.2)
        (encProd (encProd encUnary encUnary) encUnary) encBool := by
      unfold P rawInvRatBit
      logspace
    refine ⟨fixedTwoPrefixLang P, mem_LogspaceUniformAC_zero_twoPrefix P hP, fun a i j => ?_⟩
    have hm : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 0 < B.size := Nat.size_pos.mpr (by omega)
    rw [mem_fixedTwoPrefix_iff B P a i j]
    simp only [P, Nat.mul_div_cancel _ hw, Bool.and_eq_true, decide_eq_true_eq,
      List.length_ofFn, List.getElem_ofFn, encRat_inv_getElem?_iff hm, exists_prop, and_assoc]
  exists_coordLenLang := by
    let P : ℕ × ℕ → ℕ → Bool := fun ij len =>
      let m := len / B.size
      decide (ij.1 < m) && decide (ij.2 < 5 + m.size)
    have hP : ComputableInLogSpace (fun p : (ℕ × ℕ) × ℕ => P p.1 p.2)
        (encProd (encProd encUnary encUnary) encUnary) encBool := by
      unfold P
      logspace
    refine ⟨fixedTwoPrefixLang P, mem_LogspaceUniformAC_zero_twoPrefix P hP, fun a i j => ?_⟩
    have hm : 0 < a.entries.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) a.two_le_length
    have hB : 2 ≤ B := a.two_le_bound
    have hw : 0 < B.size := Nat.size_pos.mpr (by omega)
    rw [mem_fixedTwoPrefix_iff B P a i j]
    simp only [P, Nat.mul_div_cancel _ hw, Bool.and_eq_true, decide_eq_true_eq,
      List.length_ofFn, List.getElem_ofFn, encRat_inv_length hm, exists_prop]

end Cslib.Complexity.ContinuousTime
