/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.GaoMateer
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.SubspaceFFT
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Cantor Artin–Schreier tower bases and monomial-input additive FFT in `B₂`

Connects the `ZMod 2` monomial-to-Cantor-basis circuit `monomialToCantorB2` with the
`BinaryField w` subspace-vanishing additive FFT `subspaceAdditiveFftB2` to construct an end-to-end
pure-XOR `B₂` multipoint evaluation circuit directly from standard monomial coefficients:

* **Cantor Artin–Schreier bases (`IsCantorBasis`):** predicates `β₀ = 1` and
  `β_{j+1}² + β_{j+1} = β_j`, proving `𝔽₂`-linear independence, identification of the normalized
  subspace-vanishing basis `subspaceBasisPoly β` with `cantorBasisPoly k`, and infinite-family
  existence on `BinaryField (2 ^ m)` for every `m : ℕ` and prefix length `k ≤ 2 ^ m`.
* **Monomial-input additive FFT (`cantorAdditiveFftMonomialB2`):** lifts `monomialToCantorB2 k`
  across the `w` bit planes via `fieldVecLiftB2` and composes with `subspaceAdditiveFftB2 hw β ω`,
  evaluating `polyOfFieldVec a = ∑ a_i X^i` on `ω + span β` in pure-XOR size
  `4 * size ≤ w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k)` and depth
  `≤ k * (k - 1) + k * (Nat.clog 2 w + 2)`.

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.IsCantorBasis`: `Prop`-valued structure characterizing
  a Cantor Artin–Schreier basis in `BinaryField w`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cantorAdditiveFftMonomialB2`: end-to-end pure-XOR
  `B₂` circuit evaluating a monomial-form polynomial over `BinaryField w` on `ω + span β`.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.IsCantorBasis.linearIndependent`: every Cantor
  Artin–Schreier basis is `𝔽₂`-linearly independent ([Cantor1989]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.IsCantorBasis.subspaceBasisPoly_eq`: over a Cantor
  basis, `subspaceBasisPoly β i` equals the scalar extension of `cantorBasisPoly k i`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.exists_isCantorBasis_two_pow`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.exists_isCantorBasis_of_le_two_pow`: infinite-family
  existence of Cantor bases in `BinaryField (2 ^ m)` for every `m` and `k ≤ 2 ^ m` ([Cantor1989]).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_cantorAdditiveFftMonomialB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_cantorAdditiveFftMonomialB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_cantorAdditiveFftMonomialB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_cantorAdditiveFftMonomialB2`:
  correctness, gate count, depth bound, and pure-XOR cost for end-to-end monomial-input additive
  FFT ([Cantor1989], [GaoMateer2010]).

## Implementation notes

* `IsCantorBasis` is defined as a `Prop`-valued `structure` with named fields `zero_eq_one` and
  `succ_sq_add_self` to avoid anonymous conjunction projections.
* Identification of `normSubspacePoly β j` with `cantorSubspacePoly j` compares two monic
  degree-`2 ^ j` polynomials that both vanish on the `2 ^ j`-element `𝔽₂`-span of `basisPrefix β j`
  (`monic_eq_of_eq_on_fin_span`).
* Because `cantorBasisPoly k` has coefficients in `ZMod 2`, lifting `monomialToCantorB2 k`
  componentwise across the `w` bit planes via `fieldVecLiftB2` performs exact `BinaryField w`
  basis conversion (`sum_fieldVec_poly_bitplanes`).

## References

* [Cantor1989]
* [GaoMateer2010]
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Polynomial Finset

/-! ### 1. Cantor Artin–Schreier bases and subspace-vanishing basis identification -/

/-- A Cantor Artin–Schreier basis in `BinaryField w`: `β₀ = 1` and `β_{j+1}² + β_{j+1} = β_j` for
every `j + 1 < k`.

By iterated Artin–Schreier theory ([Cantor1989]), a Cantor basis of length `k`
exists in `BinaryField w` (`w ≠ 0`) if and only if `k ≤ 2 ^ v₂(w)` (where `2 ^ v₂(w)` is the
largest power of `2` dividing `w`): in particular, a full-field Cantor basis (`k = w`) exists if
and only if `w = 2 ^ m` (`exists_isCantorBasis_two_pow`), every length `k ≤ 2 ^ m` is witnessed in
`BinaryField (2 ^ m)` (`exists_isCantorBasis_of_le_two_pow`), and for odd `w` (`v₂(w) = 0`) the
predicate is vacuous whenever `k ≥ 2`. -/
structure IsCantorBasis {w k : ℕ} (β : Fin k → BinaryField w) : Prop where
  /-- The initial basis vector is `1` whenever `0 < k`. -/
  zero_eq_one : ∀ hk : 0 < k, β ⟨0, hk⟩ = 1
  /-- Successive basis vectors satisfy `β_{j+1}² + β_{j+1} = β_j`. -/
  succ_sq_add_self :
    ∀ (j : ℕ) (hj : j + 1 < k), β ⟨j + 1, hj⟩ ^ 2 + β ⟨j + 1, hj⟩ = β ⟨j, by omega⟩

private theorem isLinearized_cantorSubspacePoly (r : ℕ) : IsLinearized (cantorSubspacePoly r) := by
  fun_induction cantorSubspacePoly r with
  | case1 =>
    rw [← pow_one Polynomial.X, ← pow_zero 2]
    exact IsLinearized.X_pow_two_pow 0
  | case2 _ ih => exact ih.sq.add ih

private theorem natDegree_cantorSubspacePoly (r : ℕ) :
    (cantorSubspacePoly r).natDegree = 2 ^ r := by
  fun_induction cantorSubspacePoly r with
  | case1 => simp
  | case2 r ih =>
    have hlt : (cantorSubspacePoly r).natDegree < (cantorSubspacePoly r ^ 2).natDegree := by
      rw [Polynomial.natDegree_pow, ih]
      have := Nat.two_pow_pos r
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_pow, ih,
      Nat.succ_eq_add_one]
    ring

private theorem monic_cantorSubspacePoly (r : ℕ) : (cantorSubspacePoly r).Monic := by
  fun_induction cantorSubspacePoly r with
  | case1 => exact Polynomial.monic_X
  | case2 r ih =>
    have hdeg : (cantorSubspacePoly r).natDegree < (cantorSubspacePoly r ^ 2).natDegree := by
      rw [Polynomial.natDegree_pow, natDegree_cantorSubspacePoly]
      have := Nat.two_pow_pos r
      omega
    exact (ih.pow 2).add_of_left (Polynomial.degree_lt_degree hdeg)

private theorem isLinearized_map_cantorSubspacePoly (w r : ℕ) :
    IsLinearized ((cantorSubspacePoly r).map (algebraMap (ZMod 2) (BinaryField w))) := by
  intro i hi
  have hi' : i ∈ (cantorSubspacePoly r).support := Polynomial.support_map_subset _ _ hi
  exact isLinearized_cantorSubspacePoly r i hi'

section CantorBasisProps

variable {w k : ℕ} {β : Fin k → BinaryField w}

private theorem eval_cantorSubspacePoly_cantorBasis (hβ : IsCantorBasis β) (r : ℕ) (i : Fin k) :
    ((cantorSubspacePoly r).map (algebraMap (ZMod 2) (BinaryField w))).eval (β i) =
      if h : r ≤ i.val then β ⟨i.val - r, by omega⟩ else 0 := by
  fun_induction cantorSubspacePoly r with
  | case1 => simp
  | case2 r ih =>
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.eval_add,
      Polynomial.eval_pow, ih]
    by_cases h1 : r + 1 ≤ i.val
    · have h0 : r ≤ i.val := by omega
      rw [dite_eq_left h0, dite_eq_left h1]
      have hstep := hβ.succ_sq_add_self (i.val - (r + 1)) (by omega)
      have heq : (⟨i.val - r, by omega⟩ : Fin k) =
          ⟨(i.val - (r + 1)) + 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [heq, hstep]
    · rw [dite_eq_right h1]
      by_cases h0 : r ≤ i.val
      · have hir : i.val = r := by omega
        have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        rw [dite_eq_left h0]
        have hzero : (⟨i.val - r, by omega⟩ : Fin k) = ⟨0, hk⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hzero, hβ.zero_eq_one hk, one_pow]
        exact CharTwo.add_self_eq_zero 1
      · rw [dite_eq_right h0]
        simp

private theorem IsCantorBasis.eval_cantorSubspacePoly_self (hβ : IsCantorBasis β) (j : Fin k) :
    ((cantorSubspacePoly j.val).map (algebraMap (ZMod 2) (BinaryField w))).eval (β j) = 1 := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [eval_cantorSubspacePoly_cantorBasis hβ j.val j, dite_eq_left le_rfl]
  have h0 : (⟨j.val - j.val, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (Nat.sub_self j.val)
  rw [h0, hβ.zero_eq_one hk]

/-- Every Cantor Artin–Schreier basis is `𝔽₂`-linearly independent ([Cantor1989]). -/
theorem IsCantorBasis.linearIndependent (hβ : IsCantorBasis β) :
    LinearIndependent (ZMod 2) β := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Clear coefficients from the top index downward using the triangular action of `s_i(β_j)`.
  suffices h : ∀ m : ℕ, ∀ i : Fin k, k - m ≤ i.val → g i = 0 from
    fun i => h k i (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    have := i.isLt
    omega
  | succ m ih =>
    intro i hi
    by_cases hlt : k - m ≤ i.val
    · exact ih i hlt
    · have heq : i.val = k - (m + 1) := by omega
      let S := (cantorSubspacePoly i.val).map (algebraMap (ZMod 2) (BinaryField w))
      have hlin : IsLinearized S := isLinearized_map_cantorSubspacePoly w i.val
      have heval0 : S.eval (∑ j : Fin k, g j • β j) = 0 := by
        rw [hg]
        exact hlin.eval_zero
      -- Linearity of `S` isolates the single term `g i • S(β_i) = g i • 1`.
      have hmap : S.eval (∑ j : Fin k, g j • β j) = ∑ j : Fin k, g j • S.eval (β j) := by
        change hlin.toLinearMap (∑ j : Fin k, g j • β j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul]
        rfl
      rw [hmap] at heval0
      have hsingle : (∑ j : Fin k, g j • S.eval (β j)) = g i • (1 : BinaryField w) := by
        rw [Finset.sum_eq_single i]
        · rw [hβ.eval_cantorSubspacePoly_self i]
        · intro j _ hji
          by_cases hgt : i.val < j.val
          · rw [ih j (by omega), zero_smul]
          · have hltj : j.val < i.val := by
              have : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega
            rw [eval_cantorSubspacePoly_cantorBasis hβ i.val j, dite_eq_right (by omega), smul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ i) hmem
      rw [hsingle] at heval0
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g i) with hgi | hgi
      · exact hgi
      · rw [hgi, one_smul] at heval0
        exact absurd heval0 one_ne_zero

private theorem monic_eq_of_eq_on_fin_span {d : ℕ} {S P : (BinaryField w)[X]}
    (hSmonic : S.Monic) (hSdeg : S.natDegree = 2 ^ d)
    (hPmonic : P.Monic) (hPdeg : P.natDegree = 2 ^ d)
    {v : Fin d → BinaryField w} (hv : LinearIndependent (ZMod 2) v)
    (heq : ∀ c : Fin d → ZMod 2,
      S.eval (∑ r : Fin d, c r • v r) = P.eval (∑ r : Fin d, c r • v r)) :
    S = P := by
  by_contra hne
  let D := S - P
  have hDne : D ≠ 0 := sub_ne_zero.mpr hne
  -- Both polynomials are monic of degree `2 ^ d`, so their difference has degree `< 2 ^ d`.
  have hDdeg : D.natDegree < 2 ^ d := by
    have hlead : S.coeff (2 ^ d) = P.coeff (2 ^ d) := by
      conv_lhs => rw [← hSdeg]
      conv_rhs => rw [← hPdeg]
      rw [hSmonic.coeff_natDegree, hPmonic.coeff_natDegree]
    have hle : D.natDegree ≤ 2 ^ d :=
      (Polynomial.natDegree_sub_le S P).trans (max_le hSdeg.le hPdeg.le)
    have hne_deg : D.natDegree ≠ 2 ^ d := fun hEq => by
      have hc := Polynomial.leadingCoeff_ne_zero.mpr hDne
      rw [Polynomial.leadingCoeff, hEq, Polynomial.coeff_sub, hlead, sub_self] at hc
      exact hc rfl
    omega
  -- Yet `D` vanishes on all `2 ^ d` distinct points of `span v`, contradicting the root bound.
  let f : (Fin d → ZMod 2) → BinaryField w := fun c => ∑ r : Fin d, c r • v r
  have hfinj : Function.Injective f := fun c₁ c₂ h => by
    have hsub : ∑ r : Fin d, (c₁ r - c₂ r) • v r = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    exact funext fun r => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hsub r)
  have hcard := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (s := Finset.univ)
    hDne hfinj.injOn fun c _ => by
      rw [Polynomial.eval_sub, heq c, sub_self]
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  omega

private theorem IsCantorBasis.normSubspacePoly_eq (hβ : IsCantorBasis β) (j : Fin k) :
    normSubspacePoly β j =
      (cantorSubspacePoly j.val).map (algebraMap (ZMod 2) (BinaryField w)) := by
  let ι := algebraMap (ZMod 2) (BinaryField w)
  let S := (cantorSubspacePoly j.val).map ι
  let P := subspacePoly (basisPrefix β j)
  have hSlin : IsLinearized S := isLinearized_map_cantorSubspacePoly w j.val
  have hli : LinearIndependent (ZMod 2) (basisPrefix β j) :=
    hβ.linearIndependent.comp (fun r : Fin j.val => ⟨r.val, lt_trans r.isLt j.isLt⟩)
      (fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
  -- Both `S` and `P` are monic of degree `2 ^ j` and vanish on `span (basisPrefix β j)`.
  have hSP : S = P := monic_eq_of_eq_on_fin_span
    ((monic_cantorSubspacePoly j.val).map ι)
    (by rw [Polynomial.natDegree_map_eq_of_injective ι.injective, natDegree_cantorSubspacePoly])
    (monic_subspacePoly (basisPrefix β j)) (natDegree_subspacePoly (basisPrefix β j)) hli
    fun c => by
      have hPx : P.eval (∑ r : Fin j.val, c r • basisPrefix β j r) = 0 := by
        rw [eval_subspacePoly_eq_zero_iff]
        exact Submodule.sum_smul_mem _ _ fun r _ => Submodule.subset_span ⟨r, rfl⟩
      have hSx : S.eval (∑ r : Fin j.val, c r • basisPrefix β j r) = 0 := by
        change hSlin.toLinearMap (∑ r : Fin j.val, c r • basisPrefix β j r) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [LinearMap.map_smul]
        change c r • S.eval (β ⟨r.val, lt_trans r.isLt j.isLt⟩) = 0
        rw [eval_cantorSubspacePoly_cantorBasis hβ j.val ⟨r.val, lt_trans r.isLt j.isLt⟩,
          dite_eq_right (by simp [r.isLt]), smul_zero]
      rw [hSx, hPx]
  -- Since `S(β_j) = 1`, normalization leaves `P = S` unchanged.
  simp only [normSubspacePoly]
  change Polynomial.C ((P.eval (β j))⁻¹) * P = S
  rw [← hSP, hβ.eval_cantorSubspacePoly_self j, inv_one, map_one, one_mul]

/-- For any Cantor Artin–Schreier basis `β`, the normalized subspace-vanishing basis polynomial
`subspaceBasisPoly β i` over `BinaryField w` equals the scalar extension of `cantorBasisPoly k i`
from `(ZMod 2)[X]`. -/
theorem IsCantorBasis.subspaceBasisPoly_eq (hβ : IsCantorBasis β) (i : Fin (2 ^ k)) :
    subspaceBasisPoly β i =
      (cantorBasisPoly k i).map (algebraMap (ZMod 2) (BinaryField w)) := by
  simp only [subspaceBasisPoly, cantorBasisPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact hβ.normSubspacePoly_eq j
  · simp

end CantorBasisProps

/-! ### 2. Infinite-family Cantor tower basis existence on `BinaryField (2 ^ m)` -/

private theorem cantorSubspacePoly_add (a b : ℕ) :
    cantorSubspacePoly (a + b) = (cantorSubspacePoly a).comp (cantorSubspacePoly b) := by
  fun_induction cantorSubspacePoly a with
  | case1 => rw [Nat.zero_add, Polynomial.X_comp]
  | case2 a ih =>
    rw [Nat.succ_add, cantorSubspacePoly, ih, Polynomial.add_comp, Polynomial.pow_comp]

private theorem cantorSubspacePoly_two_pow (m : ℕ) :
    cantorSubspacePoly (2 ^ m) = Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := two_pow_succ_eq m
    rw [h2, cantorSubspacePoly_add, ih, Polynomial.add_comp, Polynomial.pow_comp,
      Polynomial.X_comp, add_pow_char_pow (R := (ZMod 2)[X]) (p := 2) (2 ^ m) _ _,
      ← pow_mul, ← pow_add]
    calc (Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) + Polynomial.X ^ 2 ^ 2 ^ m : (ZMod 2)[X]) +
          (Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X)
        = Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) +
            (Polynomial.X ^ 2 ^ 2 ^ m + Polynomial.X ^ 2 ^ 2 ^ m) + Polynomial.X := by ring
      _ = Polynomial.X ^ 2 ^ (2 ^ m + 2 ^ m) + Polynomial.X := by
            rw [CharTwo.add_self_eq_zero (Polynomial.X ^ 2 ^ 2 ^ m : (ZMod 2)[X]), add_zero]

/-- **Infinite-family Cantor tower basis existence ([Cantor1989]):** for every `m : ℕ`,
`BinaryField (2 ^ m)` (`𝔽_{2^{2^m}}`) admits a full-rank Cantor Artin–Schreier basis
`β : Fin (2 ^ m) → BinaryField (2 ^ m)`. -/
theorem exists_isCantorBasis_two_pow :
    ∀ m : ℕ, ∃ β : Fin (2 ^ m) → BinaryField (2 ^ m), IsCantorBasis β := by
  intro m
  let N := 2 ^ m
  have hNpos : 0 < N := Nat.two_pow_pos m
  have hN : N ≠ 0 := hNpos.ne'
  let ι := algebraMap (ZMod 2) (BinaryField N)
  let S : ℕ → (BinaryField N)[X] := fun r => (cantorSubspacePoly r).map ι
  have hS_succ : ∀ (r : ℕ) (x : BinaryField N),
      (S (r + 1)).eval x = (S r).eval x ^ 2 + (S r).eval x := by
    intro r x
    simp [S, cantorSubspacePoly]
  -- `S_N(X) = X^{2^N} + X` vanishes on the entire field `BinaryField N`.
  have hSN_zero : ∀ x : BinaryField N, (S N).eval x = 0 := by
    intro x
    simp only [S, N, cantorSubspacePoly_two_pow, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    have hcard : Fintype.card (BinaryField (2 ^ m)) = 2 ^ 2 ^ m := BinaryField.card hN
    rw [← hcard, FiniteField.pow_card, CharTwo.add_self_eq_zero]
  -- Pick `γ` outside the roots of `S_{N-1}`; then `S_{N-1}(γ)` is a nonzero root of `y² + y = 0`.
  have hex : ∃ γ : BinaryField N, (S (N - 1)).eval γ ≠ 0 := by
    have hlt : (S (N - 1)).natDegree < (Finset.univ : Finset (BinaryField N)).card := by
      rw [Polynomial.natDegree_map_eq_of_injective ι.injective, natDegree_cantorSubspacePoly,
        Finset.card_univ, BinaryField.card hN]
      exact Nat.pow_lt_pow_right one_lt_two (by omega)
    obtain ⟨γ, -, hγ⟩ := Polynomial.exists_mem_eval_ne_zero_of_natDegree_lt
      ((monic_cantorSubspacePoly (N - 1)).map ι).ne_zero hlt
    exact ⟨γ, hγ⟩
  obtain ⟨γ, hγ⟩ := hex
  have hγ_one : (S (N - 1)).eval γ = 1 := by
    have hstep : (S (N - 1)).eval γ ^ 2 + (S (N - 1)).eval γ = 0 := by
      have hEq : N - 1 + 1 = N := by omega
      rw [← hS_succ, hEq, hSN_zero]
    have hsq : (S (N - 1)).eval γ * (S (N - 1)).eval γ = (S (N - 1)).eval γ * 1 := by
      calc (S (N - 1)).eval γ * (S (N - 1)).eval γ
          = ((S (N - 1)).eval γ ^ 2 + (S (N - 1)).eval γ) + (S (N - 1)).eval γ := by
              rw [sq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (S (N - 1)).eval γ * 1 := by rw [hstep, zero_add, mul_one]
    exact mul_left_cancel₀ hγ hsq
  -- Iterating `S_r(γ)` in reverse index order produces the full Cantor basis.
  refine ⟨fun i => (S (N - 1 - i.val)).eval γ, ?_, ?_⟩
  · intro _
    simpa only [Nat.sub_zero] using hγ_one
  · intro j hj
    have hidx : N - 1 - j = (N - 1 - (j + 1)) + 1 := by omega
    change (S (N - 1 - (j + 1))).eval γ ^ 2 + (S (N - 1 - (j + 1))).eval γ =
      (S (N - 1 - j)).eval γ
    rw [hidx, hS_succ]

/-- **Prefix Cantor basis existence:** for every `m : ℕ` and `k ≤ 2 ^ m`, `BinaryField (2 ^ m)`
admits a Cantor Artin–Schreier basis of length `k`. -/
theorem exists_isCantorBasis_of_le_two_pow {m k : ℕ} (hk : k ≤ 2 ^ m) :
    ∃ β : Fin k → BinaryField (2 ^ m), IsCantorBasis β := by
  obtain ⟨β, hβ⟩ := exists_isCantorBasis_two_pow m
  exact ⟨fun i => β ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
    fun hk0 => hβ.zero_eq_one (lt_of_lt_of_le hk0 hk),
    fun j hj => hβ.succ_sq_add_self j (lt_of_lt_of_le hj hk)⟩

/-! ### 3. End-to-end monomial-input Cantor/Gao–Mateer additive FFT circuit -/

private theorem sum_fieldVec_poly_bitplanes {n w : ℕ} (hw : w ≠ 0)
    (c : Fin n → BinaryField w) (P : Fin n → (ZMod 2)[X]) :
    ∑ i : Fin n, Polynomial.C (c i) * (P i).map (algebraMap (ZMod 2) (BinaryField w)) =
      ∑ b : Fin w, Polynomial.C (BinaryField.basis hw b) *
        (∑ i : Fin n, Polynomial.C (bitEquiv.symm (BinaryField.equivBits hw (c i) b)) * P i).map
          (algebraMap (ZMod 2) (BinaryField w)) := by
  let ι := algebraMap (ZMod 2) (BinaryField w)
  have hci : ∀ i : Fin n,
      Polynomial.C (c i) =
        ∑ b : Fin w, Polynomial.C (BinaryField.basis hw b) *
          Polynomial.C (ι (bitEquiv.symm (BinaryField.equivBits hw (c i) b))) := by
    intro i
    conv_lhs =>
      rw [← (BinaryField.equivBits hw).symm_apply_apply (c i), BinaryField.equivBits_symm_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def, map_mul, mul_comm]
  sum_ring [hci, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]

section MonomialCantorFft

variable {w k : ℕ} (hw : w ≠ 0) (β : Fin k → BinaryField w)

/-- End-to-end monomial-input Cantor/Gao–Mateer additive FFT `B₂` circuit: converts monomial
coefficients via `fieldVecLiftB2 w (monomialToCantorB2 k)` and evaluates on `ω + span β` via
`subspaceAdditiveFftB2 hw β ω`. -/
noncomputable def cantorAdditiveFftMonomialB2 (ω : BinaryField w) :
    Circuit (fullSignature 2 Bool) (2 ^ k * w) (2 ^ k * w) :=
  (subspaceAdditiveFftB2 hw β ω).comp (fieldVecLiftB2 w (monomialToCantorB2 k))

/-- **Correctness of `cantorAdditiveFftMonomialB2`:** directly evaluates the standard monomial
polynomial `polyOfFieldVec a = ∑ a_i X^i` at all `2 ^ k` points `subspacePoint β ω u` whenever `β`
is a Cantor basis. -/
theorem eval_cantorAdditiveFftMonomialB2 (hβ : IsCantorBasis β) (ω : BinaryField w)
    (a : Fin (2 ^ k) → BinaryField w) (u : Fin (2 ^ k)) :
    decodeFieldVec hw
      ((cantorAdditiveFftMonomialB2 hw β ω).eval fullInterpretation (encodeFieldVec hw a)) u =
      (polyOfFieldVec a).eval (subspacePoint β ω u) := by
  let cBits := (fieldVecLiftB2 w (monomialToCantorB2 k)).eval fullInterpretation
    (encodeFieldVec hw a)
  let c : Fin (2 ^ k) → BinaryField w := decodeFieldVec hw cBits
  have hcBits : encodeFieldVec hw c = cBits := encodeFieldVec_decodeFieldVec hw cBits
  -- Check that the bit-plane lifted Cantor transform preserves the polynomial over `BinaryField w`.
  have hpoly :
      ∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i = polyOfFieldVec a := by
    have h1 : ∑ i : Fin (2 ^ k), Polynomial.C (c i) * subspaceBasisPoly β i =
        ∑ i : Fin (2 ^ k), Polynomial.C (c i) *
          (cantorBasisPoly k i).map (algebraMap (ZMod 2) (BinaryField w)) :=
      Finset.sum_congr rfl fun i _ => by rw [hβ.subspaceBasisPoly_eq i]
    have h2 : polyOfFieldVec a =
        ∑ i : Fin (2 ^ k), Polynomial.C (a i) *
          (Polynomial.X ^ i.val : (ZMod 2)[X]).map (algebraMap (ZMod 2) (BinaryField w)) := by
      simp [polyOfFieldVec]
    rw [h1, h2, sum_fieldVec_poly_bitplanes hw c (cantorBasisPoly k),
      sum_fieldVec_poly_bitplanes hw a (fun i => Polynomial.X ^ i.val)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    have hplane : ∀ i : Fin (2 ^ k),
        BinaryField.equivBits hw (c i) b =
          (monomialToCantorB2 k).eval fullInterpretation
            (fun r => BinaryField.equivBits hw (a r) b) i := by
      intro i
      simp only [c, decodeFieldVec, AddEquiv.apply_symm_apply, cBits]
      simp only [eval_fieldVecLiftB2, encodeFieldVec, Equiv.symm_apply_apply]
    simp_rw [hplane]
    exact eval_monomialToCantorB2 k (fun r => BinaryField.equivBits hw (a r) b)
  -- Compose with `eval_subspaceAdditiveFftB2`.
  simp only [cantorAdditiveFftMonomialB2, circuit_simps]
  change decodeFieldVec hw
    ((subspaceAdditiveFftB2 hw β ω).eval fullInterpretation cBits) u = _
  rw [← hcBits, eval_subspaceAdditiveFftB2 hw β hβ.linearIndependent ω c u, hpoly]

/-- **Gate count of `cantorAdditiveFftMonomialB2`:**
`4 * size ≤ w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k)`. -/
theorem size_cantorAdditiveFftMonomialB2_le (ω : BinaryField w) :
    4 * (cantorAdditiveFftMonomialB2 hw β ω).size ≤
      w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k) := by
  simp only [cantorAdditiveFftMonomialB2, circuit_simps, size_fieldVecLiftB2]
  have h1 := size_monomialToCantorB2 k
  have h2 : 2 * (subspaceAdditiveFftB2 hw β ω).size ≤ w * (w + 1) * (k * 2 ^ k) := by
    have hs := size_subspaceAdditiveFftB2_le hw β ω
    have hpow : 2 * (w * (w + 1) * (k * 2 ^ (k - 1))) = w * (w + 1) * (k * 2 ^ k) := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        ring
    omega
  have hcalc : 4 * (w * (monomialToCantorB2 k).size + (subspaceAdditiveFftB2 hw β ω).size) =
      w * (4 * (monomialToCantorB2 k).size) + 2 * (2 * (subspaceAdditiveFftB2 hw β ω).size) := by
    ring
  rw [hcalc, h1]
  have hrhs : w * (k * (k - 1) * 2 ^ k) + 2 * (w * (w + 1) * (k * 2 ^ k)) =
      w * (k - 1 + 2 * (w + 1)) * (k * 2 ^ k) := by ring
  omega

/-- **Depth bound of `cantorAdditiveFftMonomialB2`:**
`depth ≤ k * (k - 1) + k * (Nat.clog 2 w + 2)`. -/
theorem depth_cantorAdditiveFftMonomialB2_le (ω : BinaryField w) :
    (cantorAdditiveFftMonomialB2 hw β ω).depth ≤ k * (k - 1) + k * (Nat.clog 2 w + 2) := by
  have := depth_subspaceAdditiveFftB2_le hw β ω
  have := (depth_fieldVecLiftB2_le w (monomialToCantorB2 k)).trans (depth_monomialToCantorB2_le k)
  circuit_bound [cantorAdditiveFftMonomialB2]

/-- **Pure binary-XOR cost of `cantorAdditiveFftMonomialB2`:** every gate has
`binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_cantorAdditiveFftMonomialB2 (ω : BinaryField w) :
    (cantorAdditiveFftMonomialB2 hw β ω).program.cost binaryB2Cost =
      (cantorAdditiveFftMonomialB2 hw β ω).size := by
  simp only [cantorAdditiveFftMonomialB2, circuit_simps]
  rw [cost_binaryB2Cost_fieldVecLiftB2, cost_binaryB2Cost_monomialToCantorB2,
    cost_binaryB2Cost_subspaceAdditiveFftB2, size_fieldVecLiftB2]

end MonomialCantorFft

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
