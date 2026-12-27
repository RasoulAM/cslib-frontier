/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.JetArray
public import CslibFrontier.Foundations.Data.Polynomial.StagedJetArithmetic
import CslibFrontier.Foundations.Algebra.Polynomial.MonomialSums
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# `JetRows` ↔ `JetTable` bridge, Taylor-jet extraction, and Cauchy-product certificates

Foundational algebraic bridge and polynomial-time primitives supporting
`CslibFrontier.Computability.PolyTime.CommonCountingAccum`:

* `toJetTable` / `ofJetTable`: lossless bridge between dense integer arrays `JetRows` and
  `JetTable J ℓ ℤ` with bit-length bounds from entry sizes and $\ell^1$ norms.
* `taylorOuterVJet`: Taylor-jet ring homomorphism `R[T][V] →+* JetTable J ℓ R`.
* `extractCoordNodeJets` / `extractAllCoordNodeJets`: per-coordinate `Q × J` node-jet slicing
  with exact Taylor-coefficient clearing and `ComputableInPolyTime` certificates.
* `prodJet` / `weightedProdJet`: truncated `r`-fold Cauchy product and scalar weighting in
  `ℤ[V]/(V^ℓ)[z]/(z^J)` with denominator clearing and `ComputableInPolyTime` certificates.
* `rangeAddJet` and `exists_natAbs_rowEntry_le_two_pow`: additive-fold and entry-growth helpers
  shared by the local group-sum and outer round-accumulator stages.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §3.3–3.5, §5.3–5.4, B.2–B.3
-/

public section

namespace Cslib.CommonCountingAccum

open Cslib.BitString Turing.MultiTapeTM

-- Local performance shortcut: bypass repeated `Module ℚ≥0`/`Module ℚ` instance searches.
private local instance (priority := 10000) {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B] :
    AddMonoidHomClass (A →+* B) A B := RingHomClass.toAddMonoidHomClass

/-- Jet-accumulator loop states `(((J, ℓ), ctx), acc)`, with the dimensions in unary: the framed
pair of the dimensions and the context, then the accumulator `acc` encoded by `encIntTable`. Inside
that pair, the dimension pair `(J, ℓ)` is framed, with `J` framed again before `ℓ`, and the context
encoded by `encCtx` follows. -/
abbrev encJetAccum {α : Type} (encCtx : α ↪ List Bool) : ((ℕ × ℕ) × α) × JetRows ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) encCtx) encIntTable

/-- Outputs `(w, Hs)` of one outer round: the framed weight `w` in binary, then the list `Hs` of
group jets, the concatenation of the framed jets, each encoded by `encIntTable`. -/
abbrev encRoundOutput : ℤ × List JetRows ↪ List Bool :=
  encProd encIntBin (encList encIntTable)

/-- Inputs `(ctx, (d, w))` of a group-product evaluator: the framed context encoded by `encCtx`,
then the framed unary dimension `d`, then the local Boolean assignment `w` as its bits. -/
abbrev encGroupProdInput {α : Type} (encCtx : α ↪ List Bool) : α × ℕ × List Bool ↪ List Bool :=
  encProd encCtx (encProd encUnary encBits)

/-! ### 1. `JetRows` ↔ `JetTable` bridge and encoded bit-length bounds -/

/-- Interpret `A : JetRows` as a `(J × ℓ)` `JetTable` via `Cslib.rowEntry` (out-of-range = `0`). -/
@[expose] def toJetTable (J ℓ : ℕ) (A : JetRows) : JetTable J ℓ ℤ :=
  JetTable.of fun j u => rowEntry A j u

@[simp] theorem toJetTable_apply (J ℓ : ℕ) (A : JetRows) (j : Fin J) (u : Fin ℓ) :
    toJetTable J ℓ A j u = rowEntry A j u := rfl

/-- Tabulate `T : JetTable J ℓ ℤ` into a dense `(J × ℓ)` integer table (`[]` when `J = 0`, and
`List.replicate J []` when `ℓ = 0`). -/
@[expose] def ofJetTable {J ℓ : ℕ} (T : JetTable J ℓ ℤ) : JetRows :=
  tabulateTable J ℓ fun j u => if h : j < J ∧ u < ℓ then T ⟨j, h.1⟩ ⟨u, h.2⟩ else 0

theorem isTableShape_ofJetTable {J ℓ : ℕ} (T : JetTable J ℓ ℤ) : IsTableShape J ℓ (ofJetTable T) :=
  isTableShape_tabulateTable J ℓ _

@[simp] theorem ofJetTable_zero_rows {ℓ : ℕ} (T : JetTable 0 ℓ ℤ) : ofJetTable T = [] := rfl

@[simp] theorem ofJetTable_zero_cols {J : ℕ} (T : JetTable J 0 ℤ) :
    ofJetTable T = List.replicate J [] := by
  apply List.ext_getElem (by simp only [ofJetTable, tabulateTable, List.length_map,
    List.length_range, List.length_replicate])
  intro _ _ _; simp only [ofJetTable, tabulateTable, List.getElem_map, List.range_zero,
    List.map_nil, List.getElem_replicate]

theorem rowEntry_ofJetTable_of_lt {J ℓ : ℕ} (T : JetTable J ℓ ℤ) {j u : ℕ} (hj : j < J)
    (hu : u < ℓ) : rowEntry (ofJetTable T) j u = T ⟨j, hj⟩ ⟨u, hu⟩ := by
  rw [ofJetTable, rowEntry_tabulateTable_of_lt _ hj hu]; simp only [hj, hu, and_self, ↓reduceDIte]

@[simp] theorem toJetTable_ofJetTable {J ℓ : ℕ} (T : JetTable J ℓ ℤ) :
    toJetTable J ℓ (ofJetTable T) = T :=
  JetTable.ext fun j u => rowEntry_ofJetTable_of_lt T j.isLt u.isLt

theorem ofJetTable_toJetTable {J ℓ : ℕ} {A : JetRows} (hA : IsTableShape J ℓ A) :
    ofJetTable (toJetTable J ℓ A) = A :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_ofJetTable _) hA fun _ hj _ hu =>
    rowEntry_ofJetTable_of_lt _ hj hu

theorem eq_of_isTableShape_of_toJetTable_eq {J ℓ : ℕ} {A B : JetRows} (hA : IsTableShape J ℓ A)
    (hB : IsTableShape J ℓ B) (h : toJetTable J ℓ A = toJetTable J ℓ B) : A = B := by
  rw [← ofJetTable_toJetTable hA, ← ofJetTable_toJetTable hB, h]

@[simp] theorem toJetTable_zeroJet (J ℓ : ℕ) : toJetTable J ℓ (zeroJet J ℓ) = 0 :=
  JetTable.ext fun _ _ => by simp only [toJetTable_apply, rowEntry_zeroJet, JetTable.coe_zero]

theorem toJetTable_constJet (J ℓ : ℕ) (c : ℤ) :
    toJetTable J ℓ (constJet J ℓ c) = JetTable.const c :=
  JetTable.ext fun j u => by
    rw [toJetTable_apply, rowEntry_constJet c j.isLt u.isLt, JetTable.const_apply]

@[simp] theorem toJetTable_constJet_one (J ℓ : ℕ) : toJetTable J ℓ (constJet J ℓ 1) = 1 :=
  toJetTable_constJet J ℓ 1

@[simp] theorem toJetTable_addJet (J ℓ : ℕ) (A B : JetRows) :
    toJetTable J ℓ (addJet J ℓ A B) = toJetTable J ℓ A + toJetTable J ℓ B :=
  JetTable.ext fun j u => by
    simp only [toJetTable_apply, rowEntry_addJet A B j.isLt u.isLt, JetTable.coe_add]

@[simp] theorem toJetTable_smulJet (J ℓ : ℕ) (c : ℤ) (A : JetRows) :
    toJetTable J ℓ (smulJet J ℓ c A) = c • toJetTable J ℓ A :=
  JetTable.ext fun j u => by
    simp only [toJetTable_apply, rowEntry_smulJet c A j.isLt u.isLt, JetTable.coe_zsmul,
      smul_eq_mul]

private theorem sum_fin_filter_eq_range {M : Type*} [AddCommMonoid M] {N : ℕ} (k : Fin N)
    (g : ℕ → ℕ → M) :
    (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N => (a : ℕ) + (b : ℕ) = (k : ℕ)),
      g a b) = ∑ a ∈ Finset.range ((k : ℕ) + 1), g a ((k : ℕ) - a) := by
  simp only [Finset.sum_filter]; rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun ab _ => (ab.1 : ℕ)) ?_ ?_ ?_ ?_
  · intro ab hab; simp only [Finset.mem_filter] at hab; exact Finset.mem_range.mpr (by omega)
  · intro ab₁ h₁ ab₂ h₂ h; simp only [Finset.mem_filter] at h₁ h₂
    have e₁ := h₁.2; have e₂ := h₂.2; exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
  · intro a ha; have hlt := Finset.mem_range.mp ha; have hk : (k : ℕ) < N := k.isLt
    refine ⟨(⟨a, by omega⟩, ⟨(k : ℕ) - a, by omega⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]; omega
  · intro ab hab; simp only [Finset.mem_filter] at hab
    have e := hab.2; exact congrArg (g (ab.1 : ℕ)) (by omega)

private theorem conv_of_eq_sum_range {R : Type*} [CommSemiring R] {J ℓ : ℕ}
    (f g : ℕ → ℕ → R) (j : Fin J) (u : Fin ℓ) :
    JetTable.conv (JetTable.of fun j' u' => f j' u') (JetTable.of fun j' u' => g j' u') j u =
      ∑ j₁ ∈ Finset.range ((j : ℕ) + 1), ∑ u₁ ∈ Finset.range ((u : ℕ) + 1),
        f j₁ u₁ * g ((j : ℕ) - j₁) ((u : ℕ) - u₁) := by
  rw [JetTable.conv_apply, ← sum_fin_filter_eq_range j fun j₁ j₂ =>
    ∑ u₁ ∈ Finset.range ((u : ℕ) + 1), f j₁ u₁ * g j₂ ((u : ℕ) - u₁)]
  exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
    sum_fin_filter_eq_range u fun u₁ u₂ => f j₁ u₁ * g j₂ u₂

@[simp] theorem toJetTable_convJet (J ℓ : ℕ) (A B : JetRows) :
    toJetTable J ℓ (convJet J ℓ A B) = toJetTable J ℓ A * toJetTable J ℓ B := by
  ext j u; rw [toJetTable_apply, rowEntry_convJet A B j.isLt u.isLt, JetTable.mul_eq_conv]
  exact (conv_of_eq_sum_range (rowEntry A) (rowEntry B) j u).symm

theorem l1Norm_toJetTable_eq {J ℓ : ℕ} {A : JetRows} (hA : IsTableShape J ℓ A) :
    (toJetTable J ℓ A).l1Norm = jetL1Norm A := by
  have h (j : Fin J) := Fin.sum_univ_eq_sum_range (fun u => (rowEntry A j u).natAbs) ℓ
  have hsum : (toJetTable J ℓ A).l1Norm =
      ∑ j ∈ Finset.range J, ∑ u ∈ Finset.range ℓ, (rowEntry A j u).natAbs := by
    simpa only [JetTable.l1Norm, toJetTable_apply, h] using
      Fin.sum_univ_eq_sum_range (fun j => ∑ u ∈ Finset.range ℓ, (rowEntry A j u).natAbs) J
  exact hsum.trans (jetL1Norm_eq_sum_rowEntry hA).symm

/-- Encoded bit-length bound for `(J, ℓ)`-shaped `A` (`hA`) with entry `natAbs.size ≤ b`. -/
theorem length_encJetRows_le_of_size_le {J ℓ b : ℕ} {A : JetRows} (hA : IsTableShape J ℓ A)
    (hb : ∀ j < J, ∀ u < ℓ, (rowEntry A j u).natAbs.size ≤ b) :
    (encIntTable A).length ≤ J * (2 * (ℓ * (2 * b + 3)) + 1) := by
  have hrow_len : ∀ row ∈ A, (encList encIntBin row).length ≤ ℓ * (2 * b + 3) := fun row hrow => by
    have hrlen : row.length = ℓ := hA.2 row hrow
    have h1 := length_encList_le encIntBin row (b := b + 1) fun z hz => by
      obtain ⟨j, u, hj, hu, rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
      rw [length_encIntBin]; exact Nat.add_le_add_right (hb j (hA.1 ▸ hj) u (hrlen ▸ hu)) 1
    rwa [hrlen, show 2 * (b + 1) + 1 = 2 * b + 3 by omega] at h1
  have hA_len := length_encList_le (encList encIntBin) A hrow_len; rwa [hA.1] at hA_len

theorem length_encJetRows_le_of_natAbs_le {J ℓ M : ℕ} {A : JetRows} (hA : IsTableShape J ℓ A)
    (hM : ∀ j < J, ∀ u < ℓ, (rowEntry A j u).natAbs ≤ M) :
    (encIntTable A).length ≤ J * (2 * (ℓ * (2 * M.size + 3)) + 1) :=
  length_encJetRows_le_of_size_le hA fun j hj u hu => Nat.size_le_size (hM j hj u hu)

/-- Encoded bit-length bound from `(toJetTable J ℓ A).l1Norm ≤ L` under `IsTableShape J ℓ A`. -/
theorem length_encJetRows_le_of_l1Norm_le {J ℓ L : ℕ} {A : JetRows} (hA : IsTableShape J ℓ A)
    (hL : (toJetTable J ℓ A).l1Norm ≤ L) :
    (encIntTable A).length ≤ J * (2 * (ℓ * (2 * L.size + 3)) + 1) :=
  length_encJetRows_le_of_natAbs_le hA fun j _ u _ =>
    (natAbs_rowEntry_le_jetL1Norm A j u).trans ((l1Norm_toJetTable_eq hA).symm.trans_le hL)

theorem size_natAbs_le_length_encJetRows {A : JetRows} {row : List ℤ} (hrow : row ∈ A)
    {z : ℤ} (hz : z ∈ row) : z.natAbs.size ≤ (encIntTable A).length := by
  have h1 : (encIntBin z).length ≤ (encList encIntBin row).length :=
    SizedListEncoding.length_elem_le row z hz
  have h2 : (encList encIntBin row).length ≤ (encIntTable A).length :=
    SizedListEncoding.length_elem_le A row hrow
  have h := h1.trans h2; rw [length_encIntBin] at h; omega

theorem size_natAbs_rowEntry_le_length_encJetRows (A : JetRows) (j u : ℕ) :
    (rowEntry A j u).natAbs.size ≤ (encIntTable A).length :=
  rowEntry_rel_of_mem (by simp only [Int.natAbs_zero, Nat.size_zero, Nat.zero_le])
    (fun _ hrow _ hz => size_natAbs_le_length_encJetRows hrow hz) j u

/-- Polynomial bit-length outputs for `f : γ → JetRows` give a polynomial bit-bound `M` such that
every entry of `f y` has `natAbs ≤ 2 ^ M x` whenever `(encΓ y).length ≤ L x`. -/
theorem exists_natAbs_rowEntry_le_two_pow {ι γ : Type} {sz : ι → ℕ}
    {encΓ : γ ↪ List Bool} {f : γ → JetRows} {L : ι → ℕ}
    (hf : PolyBounded (fun y => (encΓ y).length) (fun y => (encIntTable (f y)).length))
    (hL : PolyBounded sz L) :
    ∃ M : ι → ℕ, PolyBounded sz M ∧
      ∀ x y, (encΓ y).length ≤ L x → ∀ j u, (rowEntry (f y) j u).natAbs ≤ 2 ^ M x := by
  obtain ⟨c, d, hle⟩ := hf.exists_le
  refine ⟨fun x => c * (L x + 1) ^ d, by growth_poly, fun x y hy j u => ?_⟩
  have hout := (hle y).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hy 1) d))
  exact (Nat.size_le.mp ((size_natAbs_rowEntry_le_length_encJetRows (f y) j u).trans hout)).le

/-! ### 2. `taylorOuterVJet`, coordinate node-jet slicing, and `prodJet` / `weightedProdJet` -/

/-- Taylor jet extraction homomorphism `R[T][V] →+* JetTable J ℓ R` at node `t : R`
(outer indeterminate `V`, inner indeterminate `T`). -/
noncomputable def taylorOuterVJet (J ℓ : ℕ) {R : Type*} [CommRing R] (t : R) :
    Polynomial (Polynomial R) →+* JetTable J ℓ R where
  toFun P := JetTable.of fun j u => (Polynomial.taylor t (P.coeff u)).coeff j
  map_one' := JetTable.ext fun j u => by
    simp only [JetTable.of_apply, JetTable.one_eq_const, JetTable.const_apply]
    by_cases hu : (u : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;>
      simp only [hu, hj, and_self, and_false, false_and, ↓reduceIte, Polynomial.taylor_one,
        Polynomial.C_1, Polynomial.coeff_one, LinearMap.map_zero, Polynomial.coeff_zero]
  map_mul' P Q := JetTable.ext fun j u => by
    refine Eq.trans ?_ (conv_of_eq_sum_range
      (fun j' u' => (Polynomial.taylor t (P.coeff u')).coeff j')
      (fun j' u' => (Polynomial.taylor t (Q.coeff u')).coeff j') j u).symm
    change (Polynomial.taylor t ((P * Q).coeff u)).coeff j = _
    rw [Cslib.ForMathlib.Polynomial.coeff_mul_eq_sum_range, map_sum, Polynomial.finsetSum_coeff,
      ← Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [show Polynomial.taylor t (P.coeff u₁ * Q.coeff ((u : ℕ) - u₁)) =
      Polynomial.taylor t (P.coeff u₁) * Polynomial.taylor t (Q.coeff ((u : ℕ) - u₁)) by
        simp only [Polynomial.taylor_apply, Polynomial.mul_comp]]
    exact Cslib.ForMathlib.Polynomial.coeff_mul_eq_sum_range _ _ j
  map_zero' := JetTable.ext fun _ _ => by
    simp only [JetTable.of_apply, Polynomial.coeff_zero, LinearMap.map_zero, JetTable.coe_zero]
  map_add' P Q := JetTable.ext fun _ _ => by
    simp only [JetTable.of_apply, JetTable.coe_add, Polynomial.coeff_add, LinearMap.map_add]

@[simp] theorem taylorOuterVJet_apply (J ℓ : ℕ) {R : Type*} [CommRing R] (t : R)
    (P : Polynomial (Polynomial R)) (j : Fin J) (u : Fin ℓ) :
    taylorOuterVJet J ℓ t P j u = (Polynomial.taylor t (P.coeff u)).coeff j := by rfl

/-- Extract the `nodeJets.length × J` Taylor-jet table at `V ^ u` across per-node `J × ℓ` arrays
`nodeJets`, indexed `(nodeIdx, derivOrder)` (out-of-range node/entry lookups default to `[]`/`0`;
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix B.3, p. 50). -/
@[expose] def extractCoordNodeJets (J u : ℕ) (nodeJets : List JetRows) : JetRows :=
  tabulateTable nodeJets.length J fun i j => rowEntry (nodeJets.getD i []) j u

/-- Extract all `ℓ` per-coordinate `nodeJets.length × J` Taylor-jet tables (`u = 0, …, ℓ - 1`). -/
@[expose] def extractAllCoordNodeJets (J ℓ : ℕ) (nodeJets : List JetRows) : List JetRows :=
  (List.range ℓ).map fun u => extractCoordNodeJets J u nodeJets

theorem isTableShape_extractCoordNodeJets (J u : ℕ) (nodeJets : List JetRows) :
    IsTableShape nodeJets.length J (extractCoordNodeJets J u nodeJets) :=
  isTableShape_tabulateTable nodeJets.length J _

@[simp] theorem length_extractAllCoordNodeJets (J ℓ : ℕ) (nodeJets : List JetRows) :
    (extractAllCoordNodeJets J ℓ nodeJets).length = ℓ := by
  simp only [extractAllCoordNodeJets, List.length_map, List.length_range]

theorem rowEntry_extractCoordNodeJets_of_lt (J u : ℕ) (nodeJets : List JetRows) {i j : ℕ}
    (hi : i < nodeJets.length) (hj : j < J) :
    rowEntry (extractCoordNodeJets J u nodeJets) i j = rowEntry nodeJets[i] j u := by
  rw [extractCoordNodeJets, rowEntry_tabulateTable_of_lt _ hi hj, List.getD_eq_getElem _ _ hi]

-- Local performance shortcut: resolve `Fin` bounds directly without `Std.Rcc.mem_iff` scans.
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact Fin.isLt _)

/-- Under `hlen` and `hclear`, `extractCoordNodeJets` gives the `Ω`-scaled `(i, j)` Taylor
coefficients of `P.coeff u` (unconditional in `K`). -/
theorem rowEntry_extractCoordNodeJets_eq_taylor {J ℓ : ℕ} {K : Type*} [CommRing K]
    (Ω : ℤ) (nodes : List ℤ) (nodeJets : List JetRows) (hlen : nodeJets.length = nodes.length)
    (P : Polynomial (Polynomial K))
    (hclear : ∀ i : Fin nodes.length, Ω • taylorOuterVJet J ℓ (nodes[i] : K) P =
      JetTable.castRingHom K (toJetTable J ℓ (nodeJets[i.val]'(hlen.symm ▸ i.isLt))))
    (u : Fin ℓ) (i : Fin nodes.length) (j : Fin J) :
    (rowEntry (extractCoordNodeJets J u nodeJets) i j : K) =
      (Ω : K) * (Polynomial.taylor (nodes[i] : K) (P.coeff u)).coeff j := by
  rw [rowEntry_extractCoordNodeJets_of_lt J u nodeJets (hlen.symm ▸ i.isLt) j.isLt]
  simpa only [JetTable.coe_zsmul, zsmul_eq_mul, taylorOuterVJet_apply, JetTable.castRingHom_apply,
    toJetTable_apply] using (congr_fun (congr_fun (hclear i) j) u).symm

@[fun_prop] theorem computableInPolyTime_extractCoordNodeJets {α : Type} {encIn : α ↪ List Bool}
    {J u : α → ℕ} {nodeJets : α → List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hu : ComputableInPolyTime u encIn encUnary)
    (hnodeJets : ComputableInPolyTime nodeJets encIn (encList encIntTable)) :
    ComputableInPolyTime (fun x => extractCoordNodeJets (J x) (u x) (nodeJets x))
      encIn encIntTable := by
  polytime [extractCoordNodeJets]

@[fun_prop] theorem computableInPolyTime_extractAllCoordNodeJets {α : Type} {encIn : α ↪ List Bool}
    {J ℓ : α → ℕ} {nodeJets : α → List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hnodeJets : ComputableInPolyTime nodeJets encIn (encList encIntTable)) :
    ComputableInPolyTime (fun x => extractAllCoordNodeJets (J x) (ℓ x) (nodeJets x))
      encIn (encList encIntTable) := by
  polytime [extractAllCoordNodeJets]

/-- Truncated `r`-fold product in `ℤ[V]/(V^ℓ)[z]/(z^J)` from `constJet J ℓ 1`
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], eq. (3.11) and Appendix B.2,
p. 49; returns `constJet J ℓ 1` on `[]`). -/
@[expose] def prodJet (J ℓ : ℕ) (factors : List JetRows) : JetRows :=
  factors.foldl (convJet J ℓ) (constJet J ℓ 1)

@[simp] theorem prodJet_nil (J ℓ : ℕ) : prodJet J ℓ [] = constJet J ℓ 1 := rfl

theorem isTableShape_prodJet (J ℓ : ℕ) (factors : List JetRows) :
    IsTableShape J ℓ (prodJet J ℓ factors) := by
  suffices ∀ {init}, IsTableShape J ℓ init → IsTableShape J ℓ (factors.foldl (convJet J ℓ) init)
    from this (isTableShape_constJet J ℓ 1)
  intro init hinit; induction factors generalizing init with
  | nil => exact hinit
  | cons A _ ih => exact ih (isTableShape_convJet J ℓ init A)

@[simp] theorem toJetTable_prodJet (J ℓ : ℕ) (factors : List JetRows) :
    toJetTable J ℓ (prodJet J ℓ factors) = (factors.map (toJetTable J ℓ)).prod := by
  have h (init : JetRows) : toJetTable J ℓ (factors.foldl (convJet J ℓ) init) =
      toJetTable J ℓ init * (factors.map (toJetTable J ℓ)).prod := by
    induction factors generalizing init with
    | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
    | cons _ _ ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, toJetTable_convJet, mul_assoc]
  rw [prodJet, h, toJetTable_constJet_one, one_mul]

theorem jetL1Norm_prodJet_le (J ℓ : ℕ) (factors : List JetRows) :
    jetL1Norm (prodJet J ℓ factors) ≤ (factors.map jetL1Norm).prod := by
  have h (init : JetRows) : jetL1Norm (factors.foldl (convJet J ℓ) init) ≤
      jetL1Norm init * (factors.map jetL1Norm).prod := by
    induction factors generalizing init with
    | nil => simp only [List.foldl_nil, List.map_nil, List.prod_nil, Nat.mul_one, le_rfl]
    | cons A _ ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      exact (ih _).trans ((Nat.mul_le_mul_right _ (jetL1Norm_convJet_le J ℓ init A)).trans_eq
        (Nat.mul_assoc _ _ _))
  exact (h (constJet J ℓ 1)).trans
    ((Nat.mul_le_mul_right _ (jetL1Norm_constJet_le J ℓ 1)).trans_eq (Nat.one_mul _))

/-- Product denominator clearing (`prodJet` over `Fin r`) under `∑ g, m_group g = m_test`
(eq. (3.11) and Appendix B.2, p. 49; unconditional in `K`). -/
theorem cast_prodJet_ofFn_cleared {J ℓ r m_test : ℕ} {K : Type*} [CommRing K]
    (Γ : ℤ) (m_group : Fin r → ℕ) (hm : ∑ g : Fin r, m_group g = m_test)
    (S_rat : Fin r → JetTable J ℓ K) (S_int : Fin r → JetRows)
    (hS : ∀ g, (Γ ^ m_group g) • S_rat g = JetTable.castRingHom K (toJetTable J ℓ (S_int g))) :
    (Γ ^ m_test) • (∏ g : Fin r, S_rat g) =
      JetTable.castRingHom K (toJetTable J ℓ (prodJet J ℓ (List.ofFn S_int))) := by
  rw [toJetTable_prodJet, List.map_ofFn, Fin.prod_ofFn]
  exact JetTable.cast_groupProd_cleared Γ m_group hm S_rat (fun g => toJetTable J ℓ (S_int g)) hS

private theorem size_natAbs_foldl_convJet_le {J ℓ b₀ b : ℕ} {factors : List JetRows}
    (hf : ∀ F ∈ factors, ∀ row ∈ F, ∀ z ∈ row, z.natAbs.size ≤ b)
    {init : JetRows} (hinit : ∀ row ∈ init, ∀ z ∈ row, z.natAbs.size ≤ b₀) (j u : ℕ) :
    (rowEntry (factors.foldl (convJet J ℓ) init) j u).natAbs.size ≤
      b₀ + factors.length * (b + (J * ℓ).size) := by
  induction factors generalizing init b₀ with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact rowEntry_rel_of_mem (by simp only [Int.natAbs_zero, Nat.size_zero, Nat.zero_le]) hinit j u
  | cons A _ ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hA := hf A List.mem_cons_self
    have hnext : ∀ row ∈ convJet J ℓ init A, ∀ z ∈ row,
        z.natAbs.size ≤ b₀ + (b + (J * ℓ).size) := fun row hrow z hz => by
      obtain ⟨j', u', rfl⟩ := exists_rowEntry_eq hrow hz
      exact (size_natAbs_rowEntry_convJet_le hinit hA j' u').trans_eq (Nat.add_assoc _ _ _)
    exact (ih (fun F hF => hf F (List.mem_cons_of_mem _ hF)) hnext).trans_eq (by ring)

theorem size_natAbs_rowEntry_prodJet_le {J ℓ b : ℕ} {factors : List JetRows}
    (hf : ∀ F ∈ factors, ∀ row ∈ F, ∀ z ∈ row, z.natAbs.size ≤ b) (j u : ℕ) :
    (rowEntry (prodJet J ℓ factors) j u).natAbs.size ≤
      1 + factors.length * (b + (J * ℓ).size) := by
  refine size_natAbs_foldl_convJet_le hf (fun row hrow z hz => ?_) j u
  obtain ⟨j', u', hj', hu', rfl⟩ := exists_rowEntry_eq_of_mem hrow hz
  have hshape := isTableShape_constJet J ℓ 1
  rw [rowEntry_constJet 1 (hshape.1 ▸ hj') (hshape.2 row hrow ▸ hu')]; split_ifs <;> decide

@[fun_prop] theorem computableInPolyTime_prodJet {α : Type} {encIn : α ↪ List Bool}
    {J ℓ : α → ℕ} {factors : α → List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hfactors : ComputableInPolyTime factors encIn (encList encIntTable)) :
    ComputableInPolyTime (fun x => prodJet (J x) (ℓ x) (factors x)) encIn encIntTable := by
  let Lf : α → ℕ := fun x => (encList encIntTable (factors x)).length
  let B : α → ℕ := fun x => J x * (2 * (ℓ x * (2 * (1 + Lf x * (Lf x + J x * ℓ x)) + 3)) + 1)
  have hB : PolyBounded (fun x => (encIn x).length) B := by growth_poly
  refine ComputableInPolyTime.foldlWith
    (par := fun x => (J x, ℓ x)) (step := fun p acc A => convJet p.1 p.2 acc A)
    (hJ.prod hℓ) hfactors (computableInPolyTime_constJet hJ hℓ (.const 1)) convJet_polytime hB
    fun x i _ => ?_
  have hentry : ∀ F ∈ (factors x).take i, ∀ row ∈ F, ∀ z ∈ row, z.natAbs.size ≤ Lf x :=
    fun F hF _ hrow _ hz => (size_natAbs_le_length_encJetRows hrow hz).trans
      (SizedListEncoding.length_elem_le (factors x) F (List.mem_of_mem_take hF))
  have hlist_le : (factors x).length ≤ Lf x :=
    @SizedListEncoding.length_le JetRows encIntTable _ _ (factors x)
  have hlen_le := (List.length_take_le' i (factors x)).trans hlist_le
  have hsize_JL : (J x * ℓ x).size ≤ J x * ℓ x := Nat.size_le.mpr (J x * ℓ x).lt_two_pow_self
  exact length_encJetRows_le_of_size_le (isTableShape_prodJet _ _ _) fun j _ u _ =>
    (size_natAbs_rowEntry_prodJet_le hentry j u).trans
      (Nat.add_le_add_left (Nat.mul_le_mul hlen_le (Nat.add_le_add_left hsize_JL _)) 1)

/-- Multiply `groups` modulo `(z^J, V^ℓ)` and scale by `w : ℤ` (`zeroJet J ℓ` when `w = 0`;
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], eq. (3.13)). -/
@[expose] def weightedProdJet (J ℓ : ℕ) (w : ℤ) (groups : List JetRows) : JetRows :=
  smulJet J ℓ w (prodJet J ℓ groups)

theorem isTableShape_weightedProdJet (J ℓ : ℕ) (w : ℤ) (groups : List JetRows) :
    IsTableShape J ℓ (weightedProdJet J ℓ w groups) := isTableShape_smulJet J ℓ w _

@[simp] theorem toJetTable_weightedProdJet (J ℓ : ℕ) (w : ℤ) (groups : List JetRows) :
    toJetTable J ℓ (weightedProdJet J ℓ w groups) = w • (groups.map (toJetTable J ℓ)).prod := by
  rw [weightedProdJet, toJetTable_smulJet, toJetTable_prodJet]

theorem jetL1Norm_weightedProdJet_le (J ℓ : ℕ) (w : ℤ) (groups : List JetRows) :
    jetL1Norm (weightedProdJet J ℓ w groups) ≤ w.natAbs * (groups.map jetL1Norm).prod :=
  (jetL1Norm_smulJet_le J ℓ w _).trans (Nat.mul_le_mul_left w.natAbs (jetL1Norm_prodJet_le J ℓ _))

@[fun_prop] theorem computableInPolyTime_weightedProdJet {α : Type} {encIn : α ↪ List Bool}
    {J ℓ : α → ℕ} {w : α → ℤ} {groups : α → List JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encIntBin)
    (hgroups : ComputableInPolyTime groups encIn (encList encIntTable)) :
    ComputableInPolyTime (fun x => weightedProdJet (J x) (ℓ x) (w x) (groups x))
      encIn encIntTable := by
  exact computableInPolyTime_smulJet hJ hℓ hw (computableInPolyTime_prodJet hJ hℓ hgroups)

/-! ### 3. Shared additive-fold helpers for streaming jet accumulators -/

/-- Left-fold `addJet J ℓ` across `0, …, j - 1` starting from `zeroJet J ℓ`. -/
@[expose] def rangeAddJet (J ℓ j : ℕ) (f : ℕ → JetRows) : JetRows :=
  (List.range j).foldl (fun acc i => addJet J ℓ acc (f i)) (zeroJet J ℓ)

/-- `rangeAddJet` preserves the `(J, ℓ)` table shape. -/
theorem isTableShape_rangeAddJet (J ℓ j : ℕ) (f : ℕ → JetRows) :
    IsTableShape J ℓ (rangeAddJet J ℓ j f) := by
  suffices ∀ (xs : List ℕ) {init}, IsTableShape J ℓ init →
      IsTableShape J ℓ (xs.foldl (fun acc x => addJet J ℓ acc (f x)) init) from
    this _ (isTableShape_zeroJet J ℓ)
  intro xs; induction xs with
  | nil => exact id
  | cons x _ ih => intro init h; exact ih (isTableShape_addJet J ℓ init (f x))

/-- Left-folding `addJet` corresponds to summing `toJetTable` entries. -/
theorem toJetTable_foldl_addJet {ι : Type*} (J ℓ : ℕ) (f : ι → JetRows)
    (xs : List ι) (init : JetRows) :
    toJetTable J ℓ (xs.foldl (fun acc x => addJet J ℓ acc (f x)) init) =
      toJetTable J ℓ init + (xs.map fun x => toJetTable J ℓ (f x)).sum := by
  induction xs generalizing init with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
  | cons _ _ ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih, toJetTable_addJet, add_assoc]

/-- `toJetTable` of `rangeAddJet J ℓ j f` is `∑ i ∈ Finset.range j, toJetTable J ℓ (f i)`. -/
theorem toJetTable_rangeAddJet (J ℓ j : ℕ) (f : ℕ → JetRows) :
    toJetTable J ℓ (rangeAddJet J ℓ j f) = ∑ i ∈ Finset.range j, toJetTable J ℓ (f i) := by
  rw [rangeAddJet, toJetTable_foldl_addJet, toJetTable_zeroJet, zero_add, List.sum_map_range]
  exact Fin.sum_univ_eq_sum_range (fun i => toJetTable J ℓ (f i)) j

private theorem natAbs_rowEntry_rangeAddJet_le (J ℓ j M : ℕ) (f : ℕ → JetRows)
    (hf : ∀ i < j, ∀ j' < J, ∀ u' < ℓ, (rowEntry (f i) j' u').natAbs ≤ M) (j' u' : ℕ) :
    (rowEntry (rangeAddJet J ℓ j f) j' u').natAbs ≤ j * M := by
  by_cases hju : j' < J ∧ u' < ℓ
  · obtain ⟨hj', hu'⟩ := hju
    induction j with
    | zero =>
      simp only [rangeAddJet, List.range_zero, List.foldl_nil, rowEntry_zeroJet, Int.natAbs_zero,
        Nat.zero_mul, le_rfl]
    | succ k ih =>
      simp only [rangeAddJet, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [rowEntry_addJet _ _ hj' hu']
      exact (Int.natAbs_add_le _ _).trans
        ((Nat.add_le_add (ih fun i hi => hf i (by omega)) (hf k (by omega) j' hj' u' hu')).trans_eq
          (by ring))
  · rw [rowEntry_eq_zero_of_isTableShape (isTableShape_rangeAddJet J ℓ j f) hju]
    simp only [Int.natAbs_zero, Nat.zero_le]

/-- Encoded bit-length bound for `rangeAddJet J ℓ j f` for every prefix `j ≤ N` when summands
have entry magnitudes at most `M`. -/
theorem length_encJetRows_rangeAddJet_le {J ℓ j N M : ℕ} {f : ℕ → JetRows}
    (hj : j ≤ N) (hM : ∀ i < j, ∀ j' < J, ∀ u' < ℓ, (rowEntry (f i) j' u').natAbs ≤ M) :
    (encIntTable (rangeAddJet J ℓ j f)).length ≤ J * (2 * (ℓ * (2 * (N.size + M.size) + 3)) + 1) :=
  length_encJetRows_le_of_size_le (isTableShape_rangeAddJet J ℓ j f) fun j' _ u' _ =>
    (Nat.size_le_size ((natAbs_rowEntry_rangeAddJet_le J ℓ j M f hM j' u').trans
      (Nat.mul_le_mul_right M hj))).trans (Nat.size_mul_le N M)

end Cslib.CommonCountingAccum
