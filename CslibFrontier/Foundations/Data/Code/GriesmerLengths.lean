/-
Copyright (c) 2026 cslib-frontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cslib-frontier contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Code.Griesmer
import CslibFrontier.Foundations.Data.Code.Puncturing
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Least block lengths in the Griesmer bound

Residual puncturing bounds the least length admitting a linear code of
given dimension and distance, and the Griesmer sum bounds it from below.
The Singleton bound for this least length holds over every field; over a
finite field it also follows from the Griesmer sum, as in [Roth2006],
Problem 4.4(1–3).
-/

public section

namespace Cslib.Code

open Finset Module

/-- The least length of an `F`-linear code of dimension `k` and minimum distance at least `d`. -/
noncomputable def minLinearCodeLength (F : Type*) [Field F] [DecidableEq F] (k d : ℕ) : ℕ :=
  sInf {n | ∃ C : Submodule F (Fin n → F),
    Module.finrank F C = k ∧ (d : ℕ∞) ≤ minDist (C : Set (Fin n → F))}

private theorem exists_code_fin_of_code {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F]
    (C : Submodule F (ι → F)) {d : ℕ} (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → F))) :
    ∃ D : Submodule F (Fin (Fintype.card ι) → F),
      Module.finrank F D = Module.finrank F C ∧
        (d : ℕ∞) ≤ minDist (D : Set (Fin (Fintype.card ι) → F)) := by
  let e := Fintype.equivFin ι
  let L := LinearEquiv.funCongrLeft F F e.symm
  let D := C.map L.toLinearMap
  refine ⟨D, LinearEquiv.finrank_map_eq L C, (le_minDist_iff_hammingNorm D).mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hx₀
  have hxne : x ≠ 0 := fun h => hx₀ (h ▸ L.map_zero)
  have hweight : hammingNorm (L x) = hammingNorm x :=
    Cslib.ForMathlib.hammingNorm_comp_equiv e.symm x
  change (d : ℕ∞) ≤ hammingNorm (L x)
  rw [hweight]
  exact (le_minDist_iff_hammingNorm C).mp hd x hx hxne

/-- The shortest-length problem is inhabited for all dimensions and distances:
repeating each message coordinate `max d 1` times produces an eligible code. -/
theorem exists_finrank_eq_and_le_minDist (F : Type*) [Field F] [DecidableEq F]
    (k d : ℕ) :
    ∃ n, ∃ C : Submodule F (Fin n → F),
      Module.finrank F C = k ∧ (d : ℕ∞) ≤ minDist (C : Set (Fin n → F)) := by
  classical
  let m := max d 1
  let enc := LinearMap.funLeft F F (Prod.fst : Fin k × Fin m → Fin k)
  let C := LinearMap.range enc
  have hpos : 0 < m := by omega
  have henc : Function.Injective enc := by
    intro x y h
    funext i
    exact congrFun h (i, ⟨0, hpos⟩)
  have hdim : Module.finrank F C = k :=
    (LinearMap.finrank_range_of_inj henc).trans (finrank_fin_fun F)
  have hd : (d : ℕ∞) ≤ minDist (C : Set ((Fin k × Fin m) → F)) := by
    apply (le_minDist_iff_hammingNorm C).mpr
    rintro _ ⟨x, rfl⟩ hx
    have hx₀ : x ≠ 0 := fun h => hx (h ▸ enc.map_zero)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    have hcard : m ≤ hammingNorm (enc x) := by
      have h := card_le_card_of_injOn (s := (univ : Finset (Fin m)))
        (t := univ.filter fun j : Fin k × Fin m => enc x j ≠ 0)
        (fun j : Fin m => (i, j))
        (fun j _ => mem_filter.2 ⟨mem_univ _, hi⟩) (fun _ _ _ _ h => congrArg Prod.snd h)
      simpa only [card_univ, Fintype.card_fin, hammingNorm] using h
    exact Nat.cast_le.mpr ((le_max_left _ _).trans hcard)
  obtain ⟨D, hD, hdist⟩ := exists_code_fin_of_code C hd
  exact ⟨_, D, hD.trans hdim, hdist⟩

/-- A shortest code exists at the block length specified by `minLinearCodeLength`. -/
theorem exists_code_minLinearCodeLength (F : Type*) [Field F] [DecidableEq F]
    (k d : ℕ) :
    ∃ C : Submodule F (Fin (minLinearCodeLength F k d) → F),
      Module.finrank F C = k ∧
        (d : ℕ∞) ≤ minDist (C : Set (Fin (minLinearCodeLength F k d) → F)) :=
  Nat.sInf_mem (s := {n | ∃ C : Submodule F (Fin n → F),
    Module.finrank F C = k ∧ (d : ℕ∞) ≤ minDist (C : Set (Fin n → F))})
    (exists_finrank_eq_and_le_minDist F k d)

/-- Every code of dimension `k` and distance at least `d` has length at least
`minLinearCodeLength F k d`. -/
theorem minLinearCodeLength_le {F : Type*} [Field F] [DecidableEq F]
    {n k d : ℕ} (C : Submodule F (Fin n → F)) (hk : finrank F C = k)
    (hd : (d : ℕ∞) ≤ minDist (C : Set (Fin n → F))) : minLinearCodeLength F k d ≤ n :=
  Nat.sInf_le ⟨C, hk, hd⟩

private theorem exists_shorter_code_of_one_lt_minDist
    {F : Type*} [Field F] [Finite F] [DecidableEq F] {n d : ℕ}
    (C : Submodule F (Fin n → F)) (hn : 0 < n) (hd : 2 ≤ d)
    (hC : minDist (C : Set (Fin n → F)) = (d : ℕ∞)) :
    ∃ D : Submodule F (Fin (n - 1) → F), finrank F D = finrank F C ∧
      minDist (D : Set (Fin (n - 1) → F)) = ((d - 1 : ℕ) : ℕ∞) := by
  let _ := Fintype.ofFinite F
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨i, hcard, hdist⟩ := exists_card_eq_minDist_puncture hd hC
  refine ⟨punctureLinear C i.succAbove, ?_, (coe_punctureLinear C i.succAbove).symm ▸ hdist⟩
  rw [← coe_punctureLinear] at hcard
  change Nat.card (punctureLinear C i.succAbove) = Nat.card C at hcard
  rw [Module.natCard_eq_pow_finrank (K := F) (V := ↥(punctureLinear C i.succAbove)),
    Module.natCard_eq_pow_finrank (K := F) (V := ↥C)] at hcard
  rw [Nat.card_eq_fintype_card] at hcard
  exact pow_right_injective₀ Fintype.card_pos (Nat.ne_of_gt Fintype.one_lt_card) hcard

/-- A shortest positive-dimensional code of distance at least `d > 0` has a witness of
distance exactly `d`. Thus the threshold convention for `minLinearCodeLength` gives
Roth's shortest length for exact distance. -/
theorem exists_code_minLinearCodeLength_exact
    (F : Type*) [Field F] [Finite F] [DecidableEq F] {k d : ℕ}
    (hk : 0 < k) (hd : 0 < d) :
    ∃ C : Submodule F (Fin (minLinearCodeLength F k d) → F),
      finrank F C = k ∧
      minDist (C : Set (Fin (minLinearCodeLength F k d) → F)) = (d : ℕ∞) := by
  obtain ⟨C, hCk, hCd⟩ := exists_code_minLinearCodeLength F k d
  refine ⟨C, hCk, ?_⟩
  have hnt : (C : Set (Fin (minLinearCodeLength F k d) → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Module.nontrivial_of_finrank_pos (hCk.symm ▸ hk))
  obtain ⟨x, _, y, _, _, hm⟩ := exists_hammingDist_eq_minDist hnt
  have hn := Submodule.finrank_le C
  rw [hCk, finrank_fin_fun] at hn
  by_contra hne
  rw [← hm, Nat.cast_le] at hCd
  rw [← hm, Nat.cast_inj] at hne
  have hstrong : d < hammingDist x y := lt_of_le_of_ne hCd (Ne.symm hne)
  obtain ⟨D, hDk, hDd⟩ := exists_shorter_code_of_one_lt_minDist C (by omega)
    (by omega : 2 ≤ hammingDist x y) hm.symm
  have hlen : minLinearCodeLength F k d ≤ minLinearCodeLength F k d - 1 :=
    minLinearCodeLength_le D (hDk.trans hCk) (hDd.symm ▸ Nat.cast_le.mpr (by omega))
  omega

/-- Residual puncturing gives the least-length recurrence [Roth2006],
Problem 4.4(1), p. 120. -/
theorem add_minLinearCodeLength_ceilDiv_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) (d : ℕ) :
    d + minLinearCodeLength F (k - 1) (d ⌈/⌉ Fintype.card F) ≤
      minLinearCodeLength F k d := by
  classical
  obtain ⟨C, hCk, hCd⟩ := exists_code_minLinearCodeLength F k d
  have hnt : (C : Set (Fin (minLinearCodeLength F k d) → F)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Module.nontrivial_of_finrank_pos (hCk.symm ▸ hk))
  obtain ⟨x, hx, y, hy, hxy, hmin⟩ := exists_hammingDist_eq_minDist hnt
  let c := x - y
  let d' := hammingNorm c
  let q := Fintype.card F
  have hc : c ∈ C := C.sub_mem hx hy
  have hc₀ : c ≠ 0 := sub_ne_zero.mpr hxy
  have hm : minDist (C : Set (Fin (minLinearCodeLength F k d) → F)) = (d' : ℕ∞) := by
    rw [← hmin]
    change (hammingDist x y : ℕ∞) = ↑(hammingNorm (x - y))
    rw [Cslib.ForMathlib.hammingNorm_sub]
  have hdd' : d ≤ d' := Nat.cast_le.mp (hm ▸ hCd)
  have hq : 0 < q := Fintype.card_pos
  have hmul : (q - 1) * d' + d' = q * d' := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
  have hd₀ : 0 < d' := hammingNorm_pos_iff.mpr hc₀
  have hwd : (q - 1) * d' < q * d' := by omega
  have hresDim := finrank_residualLinear_add_one hc hc₀ hm.ge hwd
  have hresDist := le_minDist_residualLinear hc hm.ge
  rw [show q * d' - (q - 1) * d' = d' by omega] at hresDist
  have hlift : (↑(d ⌈/⌉ q) : ℕ∞) ≤
      minDist (residualLinear C c : Set ({i // c i = 0} → F)) := by
    exact (Nat.cast_le.mpr ((gc_mul_ceilDiv hq).monotone_l hdd')).trans hresDist
  obtain ⟨D, hdim, hdist⟩ := exists_code_fin_of_code (residualLinear C c) hlift
  have hlen : minLinearCodeLength F (k - 1) (d ⌈/⌉ q) ≤ Fintype.card {i // c i = 0} :=
    minLinearCodeLength_le D (by omega) hdist
  have hpartition := card_filter_add_card_filter_not (s := univ)
    (fun i : Fin (minLinearCodeLength F k d) => c i = 0)
  rw [← Fintype.card_subtype, card_univ, Fintype.card_fin] at hpartition
  change Fintype.card {i // c i = 0} + d' = minLinearCodeLength F k d at hpartition
  change d + minLinearCodeLength F (k - 1) (d ⌈/⌉ q) ≤ minLinearCodeLength F k d
  omega

/-- The Griesmer bound for the least admissible length, [Roth2006],
Problem 4.4(2), p. 120. The library's Griesmer proof proceeds by induction
on the dimension via residual puncturing. -/
theorem sum_ceilDiv_pow_le_minLinearCodeLength
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k d : ℕ) :
    ∑ i ∈ range k, d ⌈/⌉ Fintype.card F ^ i ≤ minLinearCodeLength F k d := by
  obtain ⟨C, hk, hd⟩ := exists_code_minLinearCodeLength F k d
  simpa only [hk, Fintype.card_fin] using sum_ceilDiv_pow_le_card C hd

/-- The Singleton bound for the least admissible length, [Roth2006],
Problem 4.4(3), p. 120. Roth derives it from the Griesmer sum, which
`add_sub_one_le_sum_ceilDiv_pow` compares with `d + k - 1`. This statement needs no
finiteness of the field. -/
theorem singleton_le_minLinearCodeLength
    (F : Type*) [Field F] [DecidableEq F] {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    d + k - 1 ≤ minLinearCodeLength F k d := by
  obtain ⟨C, hC, hd⟩ := exists_code_minLinearCodeLength F k d
  have hbot : C ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hC
    omega
  have h := finrank_add_le_card_add_one hbot hd
  rw [hC, Fintype.card_fin] at h
  omega

end Cslib.Code
