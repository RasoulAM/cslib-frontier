/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.SubsystemLocality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Client Witnesses for Geometric Locality, Subsystem Codes, and Subsystem Locality

Consolidated concrete finite-dimensional witnesses exercising `GeometricLocality`,
`SubsystemCode`, and `SubsystemLocality` on:
1. The `[[4, 2, 2]]` four-qubit CSS code embedded on 2D (`2 × 2`) and 1D (`1 × 4`) lattices and
   as a subsystem code (`toSubsystemCode`, `toLocalSubsystemCode`), with non-trivial correctability.
2. The parametric 2D `(m + 1) × (m + 1)` toric stabilizer code (`[[2 (m + 1)², 2, m + 1]]`) at
   `m = 90` (`L = 91`, `ℓ = 7`, `|qubitsIn (toricBox o 7)| = 98 ≥ 91 = d`) directly exercising
   `isCorrectable_toricBox` strictly beyond the `card < d` regime (`isCorrectable_of_card_lt`)
   on a non-degenerate (`logicalDim > 0`, `HasDistance 91`) local stabilizer code, plus the
   `n > ρ * L ^ D` branch of `tradeoff_nat_of_fixed_scale`.
3. The parametric 2D `m × m` non-stabilizer Bacon–Shor subsystem code (`gauge ≠ stab`,
   `logicalDim > 0`, `HasDistance m`), instantiated at `m = 2` (`[[4, 1, 1, 2]]`) for the exact
   dimension law, even radical codimension, subsystem quantum Singleton bound, bare cleaning,
   Bravyi–Terhal and Bravyi (2011) tradeoffs, and at `m = 46` (`[[2116, 1, 2025, 46]]`, `ℓ = 7`,
   `|qubitsIn (toricBox o 7)| = 49 ≥ 46 = d`) directly exercising `isBareCorrectable_toricBox`
   strictly beyond `isCorrectable_of_card_lt`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Quantum.SubsystemLocality

open Cslib.Quantum

example : openCoordDist (0 : Fin 5) (3 : Fin 5) = 3 := rfl

example : toricCoordDist 5 (0 : Fin 5) (4 : Fin 5) = 1 := rfl

/-- Exercising `tradeoff_nat_of_fixed_scale` in the non-small-distance branch when
`n > ρ * L ^ D` (`10 > 1 * 2 ^ 2`), witnessing removal of the redundant `hnL` hypothesis. -/
example :
    ¬ (10 ≤ 1 * 2 ^ 2) ∧
      1 ^ (2 - 1) * 5 ^ 1 ≤ (1 * (2 * 2 * 0 + 1)) ^ 1 * (8 ^ 1 * 1) ^ (2 - 1) * 10 ^ (2 - 1) :=
  ⟨by decide, tradeoff_nat_of_fixed_scale (D := 2) (L := 2) (r := 0) (ρ := 1) (n := 10) (k := 1)
    (d := 5) (e := 1) (c0 := 1) (cFix := 1) (by omega) (by omega) (by omega)
    (fun _ => by omega) (by omega) (fun _ _ hPL _ => by
      rw [pow_one]
      omega)⟩

/-! ### Shared single-qubit Pauli, symplectic, support, and pigeonhole helpers -/

private def pauliUnit {n : ℕ} (isZ : Bool) (q : Fin n) : PauliVec n :=
  if isZ then (0, Pi.single q 1) else (Pi.single q 1, 0)

private lemma pauliSymp_pauliUnit {n : ℕ} (p : PauliVec n) (isZ : Bool) (q : Fin n) :
    pauliSymp p (pauliUnit isZ q) = if isZ then p.fst q else p.snd q := by
  cases isZ <;>
    simp only [pauliSymp, pauliUnit, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply,
      mul_zero, zero_add, add_zero, Pi.single_apply, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ]

private lemma pauliSymp_pauliUnit_same {n : ℕ} (isZ : Bool) (q₁ q₂ : Fin n) :
    pauliSymp (pauliUnit isZ q₁) (pauliUnit isZ q₂) = 0 := by
  rw [pauliSymp_pauliUnit]
  cases isZ <;> simp only [pauliUnit, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply]

private lemma pauliVec_eq_sum_units {n : ℕ} (p : PauliVec n) :
    p = (∑ q : Fin n, p.fst q • pauliUnit false q) + (∑ q : Fin n, p.snd q • pauliUnit true q) := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, pauliUnit, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, pauliUnit, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ]

private lemma eq_of_mem_pauliSupp_unit {n : ℕ} {isZ : Bool} {q u : Fin n}
    (h : u ∈ pauliSupp (pauliUnit isZ q)) : u = q := by
  by_contra hne
  cases isZ <;>
    simp only [mem_pauliSupp, pauliUnit, Bool.false_eq_true, ↓reduceIte, Pi.single_apply,
      hne, Pi.zero_apply, ne_eq, not_true_eq_false, or_self] at h

private lemma mem_pauliSupp_add_unit {n : ℕ} {isZ : Bool} {q₁ q₂ u : Fin n}
    (h : u ∈ pauliSupp (pauliUnit isZ q₁ + pauliUnit isZ q₂)) : u = q₁ ∨ u = q₂ :=
  (Finset.mem_union.mp (pauliSupp_add_subset _ _ h)).imp
    eq_of_mem_pauliSupp_unit eq_of_mem_pauliSupp_unit

private lemma mem_pauliSupp_add4_unit {n : ℕ} {isZ : Bool} {q₁ q₂ q₃ q₄ u : Fin n}
    (h : u ∈ pauliSupp (pauliUnit isZ q₁ + pauliUnit isZ q₂ +
      (pauliUnit isZ q₃ + pauliUnit isZ q₄))) :
    u = q₁ ∨ u = q₂ ∨ u = q₃ ∨ u = q₄ :=
  (Finset.mem_union.mp (pauliSupp_add_subset _ _ h)).elim
    (fun h12 => (mem_pauliSupp_add_unit h12).imp id Or.inl)
    (fun h34 => Or.inr (Or.inr (mem_pauliSupp_add_unit h34)))

private lemma mem_sympOrth_span_iff {n : ℕ} (G : Finset (PauliVec n)) (p : PauliVec n) :
    p ∈ sympOrth (Submodule.span (ZMod 2) (G : Set (PauliVec n))) ↔
      ∀ g ∈ G, pauliSymp p g = 0 := by
  refine ⟨fun hp g hg => hp g (Submodule.subset_span hg), fun h q hq => ?_⟩
  refine Submodule.span_induction (motive := fun q _ => pauliSymp p q = 0) ?_ ?_ ?_ ?_ hq
  · exact fun g hg => h g hg
  · exact pauliSymp_zero_right p
  · exact fun _ _ _ _ hu hw => by
      rw [pauliSymp_add_right, hu, hw, add_zero]
  · exact fun _ _ _ hu => by
      rw [pauliSymp_smul_right, hu, mul_zero]

private lemma not_isCorrectable_univ {n : ℕ} (C : StabilizerCode n) (hk : 0 < C.logicalDim) :
    ¬ C.IsCorrectable Finset.univ := fun hall => by
  have hk0 := C.logicalDim_le_card_of_correctable_pair (R := ∅) hall C.isCorrectable_empty
    fun i => Or.inl (Finset.mem_univ i)
  simp only [Finset.card_empty] at hk0
  omega

private lemma exists_zero_slice {n m : ℕ} {p : PauliVec n} (hwt : pauliVecWeight p < m)
    (f : Fin m → Fin m → Fin n) (hf : ∀ a a' b b', f a b = f a' b' → a = a')
    (proj : PauliVec n → Fin n → ZMod 2)
    (hproj : ∀ q, proj p q ≠ 0 → q ∈ pauliSupp p) :
    ∃ a : Fin m, ∀ b : Fin m, proj p (f a b) = 0 := by
  by_contra h
  push Not at h
  choose g hg using h
  have hinj : Function.Injective (fun a => f a (g a)) := fun _ _ heq => hf _ _ _ _ heq
  have hle : m ≤ pauliVecWeight p := by
    calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ = ((Finset.univ : Finset (Fin m)).image fun a => f a (g a)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (pauliSupp p).card := Finset.card_le_card fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
          exact hproj _ (hg a)
  omega

/-! ### 1. `[[4, 2, 2]]` local stabilizer code and `toLocalSubsystemCode` -/

private def code422 : CSSCode 4 1 1 where
  hx _ _ := true
  hz _ _ := true
  orth _ _ := by decide

private lemma code422_hasDistance_two : code422.toStabilizerCode.HasDistance 2 := by
  rw [code422.toStabilizerCode_hasDistance_iff]
  have hpar : ∀ v : Fin 4 → Bool, v ≠ 0 → v ⬝ᵥ (fun _ => true) = false → 2 ≤ hammingNorm v := by
    decide
  refine ⟨fun z hz hn => hpar z (fun h => hn (h ▸ code422.stabX.zero_mem)) ?_,
    fun x hx hn => hpar x (fun h => hn (h ▸ code422.stabZ.zero_mem)) ?_⟩
  · rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hz 0
  · rw [dotProduct_comm]
    exact Cslib.Code.mem_parityCheckCode_iff_forall_dotProduct.mp hx 0

private lemma code422_logicalDim_pos : 0 < code422.toStabilizerCode.logicalDim := by
  rw [code422.toStabilizerCode_logicalDim]
  have hle := code422.n_sub_mX_sub_mZ_le_logicalDim
  omega

/-- Embedding of the `[[4, 2, 2]]` stabilizer code onto the `2 × 2` grid (`r = 1`, `ρ = 1`). -/
private def code422Local2D : LocalStabilizerCode 2 2 1 1 4 :=
  LocalStabilizerCode.ofOpenBoundary code422.toStabilizerCode code422.pauliGenerators
    code422.toStabilizerCode_span_generators
    (fun q => ![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩])
    (fun x => by
      have hcard : ∀ y : Fin 2 → Fin 2,
          (Finset.univ.filter fun q : Fin 4 =>
            (![⟨q.val / 2, by omega⟩, ⟨q.val % 2, by omega⟩] : Fin 2 → Fin 2) = y).card ≤ 1 := by
        decide
      exact hcard x)
    (fun _ _ u _ v _ => by
      have hdist : ∀ a b : Fin 4,
          openLinfDist
            (![⟨a.val / 2, by omega⟩, ⟨a.val % 2, by omega⟩] : Fin 2 → Fin 2)
            (![⟨b.val / 2, by omega⟩, ⟨b.val % 2, by omega⟩] : Fin 2 → Fin 2) ≤ 1 := by
        decide
      exact hdist u v)

/-- 2D Bravyi–Terhal and Bravyi–Poulin–Terhal witnesses on `code422Local2D`. -/
example :
    2 ≤ 2 * 1 * (1 + 1) * 2 ∧
      code422Local2D.code.logicalDim * 2 ^ 2 ≤ bptConst 2 1 1 * 4 ∧
      (code422Local2D.code.logicalDim : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((192 * 2 * (2 - 1) * (1 + 1) ^ 2 : ℕ) : ℝ) * (4 : ℝ) :=
  ⟨bravyi_terhal_distance_bound_2d code422Local2D code422_logicalDim_pos code422_hasDistance_two,
    bpt_rate_distance_tradeoff_2d code422Local2D code422_hasDistance_two,
    bpt_rate_distance_tradeoff code422Local2D le_rfl code422_hasDistance_two⟩

/-- 1D embedding of `code422` (`L = 4`, `r = 3`, `ρ = 1`) exercising the 1D Bravyi–Terhal bound. -/
example :
    ∃ C : LocalStabilizerCode 1 4 3 1 4,
      0 < C.code.logicalDim ∧ C.code.HasDistance 2 ∧ 2 ≤ 2 * 1 * (3 + 1) := by
  let C : LocalStabilizerCode 1 4 3 1 4 :=
    LocalStabilizerCode.ofOpenBoundary code422.toStabilizerCode code422.pauliGenerators
      code422.toStabilizerCode_span_generators (fun q _ => q)
      (fun x => by
        have h : ∀ y : Fin 1 → Fin 4,
            (Finset.univ.filter fun q : Fin 4 => (fun _ : Fin 1 => q) = y).card ≤ 1 := by
          decide
        exact h x)
      (fun _ _ u _ v _ => by
        have h : ∀ a b : Fin 4, openLinfDist (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ≤ 3 := by
          decide
        exact h u v)
  exact ⟨C, code422_logicalDim_pos, code422_hasDistance_two,
    bravyi_terhal_distance_bound_1d C code422_logicalDim_pos code422_hasDistance_two⟩

/-- Canonical stabilizer-to-subsystem embedding (`toLocalSubsystemCode`) on the non-degenerate
`[[4, 2, 2]]` code, witnessing preservation of `logicalDim`, non-trivial `{0}` correctability, and
non-correctability of `Finset.univ`. -/
example :
    let sub422 := code422Local2D.toLocalSubsystemCode
    sub422.code.logicalDim = code422Local2D.code.logicalDim ∧
      0 < sub422.code.logicalDim ∧
      code422Local2D.code.IsCorrectable {0} ∧
      sub422.code.IsBareCorrectable {0} ∧
      ¬ code422Local2D.code.IsCorrectable Finset.univ := by
  intro sub422
  have hdim : sub422.code.logicalDim = code422Local2D.code.logicalDim :=
    code422Local2D.code.toSubsystemCode_logicalDim
  have hcorr0 : code422Local2D.code.IsCorrectable {0} :=
    code422Local2D.code.isCorrectable_of_card_lt code422_hasDistance_two (by decide)
  exact ⟨hdim, hdim ▸ code422_logicalDim_pos, hcorr0,
    (code422Local2D.code.toSubsystemCode_isBareCorrectable_iff _).mpr hcorr0,
    not_isCorrectable_univ code422Local2D.code code422_logicalDim_pos⟩

/-! ### 2. Parametric 2D `(m + 1) × (m + 1)` toric stabilizer code (`isCorrectable_toricBox`)

Any non-degenerate (`logicalDim > 0`) local stabilizer or subsystem code satisfying the hypercube
correctability hypothesis `ρ * (2 * D * r + 1) * (ℓ + 2 * r) ^ (D - 1) < d` on a non-empty
`toricBox` (`ℓ ≥ 1`) must have `D ≥ 2` (by `subsystem_bravyi_terhal_distance_bound`), `r ≥ 1`
(as `r = 0` decouples single sites of size `≤ ρ < d`, forcing `logicalDim = 0`), and therefore
`d > ρ * 5 * (ℓ + 2)`. At `ℓ = 7`, the 2D toric code (`ρ = 2`, `r = 1`, `k = 2`, `d = m + 1`)
meets `2 * 5 * 9 = 90 < 91 = d` at `m = 90` (`L = 91`), where `|qubitsIn (toricBox o 7)| = 98 ≥ d`
strictly exceeds the small-region `isCorrectable_of_card_lt` regime. -/

private def zmodToFin {m : ℕ} (a : ZMod (m + 1)) : Fin (m + 1) :=
  ⟨a.val, ZMod.val_lt a⟩

private lemma toricCoordDist_add_one {m : ℕ} (a : ZMod (m + 1)) :
    toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + 1)) ≤ 1 := by
  have ha := ZMod.val_lt a
  have h1 : (a + 1).val = (a.val + 1) % (m + 1) := by
    rw [ZMod.val_add]
    have h1v : (1 : ZMod (m + 1)).val = 1 % (m + 1) := by
      simpa only [Nat.cast_one] using ZMod.val_natCast (n := m + 1) 1
    rw [h1v, Nat.add_mod_mod]
  unfold toricCoordDist openCoordDist zmodToFin
  dsimp only
  by_cases htop : a.val + 1 = m + 1
  · have h0 : (a + 1).val = 0 := by rw [h1, htop, Nat.mod_self]
    split_ifs <;> omega
  · have hs : (a + 1).val = a.val + 1 := by rw [h1, Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1)]
    split_ifs <;> omega

private lemma toricCoordDist_pair_le_one {m : ℕ} {a x y δ : ZMod (m + 1)}
    (hd : toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + δ)) ≤ 1)
    (hx : x = a ∨ x = a + δ) (hy : y = a ∨ y = a + δ) :
    toricCoordDist (m + 1) (zmodToFin x) (zmodToFin y) ≤ 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp only [toricCoordDist_self, Nat.zero_le]
  · exact hd
  · rw [toricCoordDist_comm]
    exact hd
  · simp only [toricCoordDist_self, Nat.zero_le]

/-- Any `ZMod 2` 1-cycle `(h, v)` on `(ZMod (m + 1))²` having an empty `h`-column and an empty
`v`-row is the coboundary of a plaquette potential `p`. -/
private lemma toric_cycle_eq_boundary {m : ℕ}
    (h v : ZMod (m + 1) → ZMod (m + 1) → ZMod 2)
    (hcyc : ∀ i j, h i j + h i (j - 1) + v i j + v (i - 1) j = 0)
    (hj0 : ∃ j₀, ∀ i, h i j₀ = 0) (hi0 : ∃ i₀, ∀ j, v i₀ j = 0) :
    ∃ p : ZMod (m + 1) → ZMod (m + 1) → ZMod 2,
      (∀ i j, h i j = p i j + p (i - 1) j) ∧
      (∀ i j, v i j = p i j + p i (j - 1)) := by
  rcases hj0 with ⟨j₀, hj₀⟩
  rcases hi0 with ⟨i₀, hi₀⟩
  let P : ℕ → ZMod (m + 1) → ZMod 2 := fun k b =>
    ∑ s ∈ Finset.range k, h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) b
  let p : ZMod (m + 1) → ZMod (m + 1) → ZMod 2 := fun a b => P (a - i₀).val b
  have hcol : ∀ b : ZMod (m + 1), ∑ r : ZMod (m + 1), h r b = 0 := fun b => by
    have hind : ∀ t : ℕ, ∑ r, h r (j₀ + (t : ZMod (m + 1))) = 0 := fun t => by
      induction t with
      | zero => simpa only [Nat.cast_zero, add_zero] using Finset.sum_eq_zero fun r _ => hj₀ r
      | succ t ih =>
        let c : ZMod (m + 1) := j₀ + (t : ZMod (m + 1)) + 1
        have htot : ∑ r, (h r c + h r (c - 1) + v r c + v (r - 1) c) = 0 :=
          Finset.sum_eq_zero fun r _ => hcyc r c
        have hv : ∑ r, v (r - 1) c = ∑ r, v r c :=
          Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ => rfl
        simp only [Finset.sum_add_distrib, c, add_sub_cancel_right, ih, add_zero] at htot
        rw [Nat.cast_succ, ← add_assoc]
        rwa [hv, add_assoc, CharTwo.add_self_eq_zero, add_zero] at htot
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hind (b - j₀).val
  have hPfull : ∀ b, P (m + 1) b = 0 := fun b =>
    (Fin.sum_univ_eq_sum_range
        (fun s => h (i₀ + ((s + 1 : ℕ) : ZMod (m + 1))) b) (m + 1)).symm.trans
      ((Fintype.sum_equiv (Equiv.addLeft (i₀ + 1)) _ _ fun s => by
        change h (i₀ + ((s.val + 1 : ℕ) : ZMod (m + 1))) b = h ((i₀ + 1) + s) b
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, add_comm s 1, ← add_assoc]).trans
        (hcol b))
  refine ⟨p, fun a b => ?_, fun a b => ?_⟩
  · set k := ((a - 1) - i₀).val
    have hk : k < m + 1 := ZMod.val_lt _
    have ha : a - i₀ = ((k + 1 : ℕ) : ZMod (m + 1)) := by
      rw [Nat.cast_succ, ZMod.natCast_zmod_val]
      ring
    have hPa : p a b = P (k + 1) b := by
      simp only [p, ha, ZMod.val_natCast]
      by_cases hlt : k + 1 < m + 1
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show k + 1 = m + 1 by omega, Nat.mod_self, hPfull b]
        rfl
    rw [hPa, show P (k + 1) b = p (a - 1) b + h a b by
      simp only [p, P, k, Finset.sum_range_succ, ← ha, add_sub_cancel],
      add_comm (p (a - 1) b), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · have htel : ∀ t : ℕ, P t b + P t (b - 1) = v (i₀ + (t : ZMod (m + 1))) b := fun t => by
      induction t with
      | zero => simp only [P, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero, hi₀]
      | succ t ih =>
        have hc := hcyc (i₀ + ((t + 1 : ℕ) : ZMod (m + 1))) b
        rw [show i₀ + ((t + 1 : ℕ) : ZMod (m + 1)) - 1 = i₀ + (t : ZMod (m + 1)) by
          rw [Nat.cast_succ]
          ring, ← ih] at hc
        simp only [P, Finset.sum_range_succ]
        exact CharTwo.add_eq_zero.mp (by
          rw [← hc]
          ring)
    simpa only [p, ZMod.natCast_zmod_val, add_sub_cancel] using (htel (a - i₀).val).symm

private def tcEquiv (m : ℕ) :
    (ZMod (m + 1) × ZMod (m + 1)) × Fin 2 ≃ Fin ((m + 1) * (m + 1) * 2) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv

private def tcStar (m : ℕ) (i j : ZMod (m + 1)) : PauliVec ((m + 1) * (m + 1) * 2) :=
  pauliUnit false (tcEquiv m ((i, j), 0)) + pauliUnit false (tcEquiv m ((i, j - 1), 0)) +
    (pauliUnit false (tcEquiv m ((i, j), 1)) + pauliUnit false (tcEquiv m ((i - 1, j), 1)))

private def tcPlaq (m : ℕ) (i j : ZMod (m + 1)) : PauliVec ((m + 1) * (m + 1) * 2) :=
  pauliUnit true (tcEquiv m ((i, j), 0)) + pauliUnit true (tcEquiv m ((i + 1, j), 0)) +
    (pauliUnit true (tcEquiv m ((i, j), 1)) + pauliUnit true (tcEquiv m ((i, j + 1), 1)))

private def toricCodeGens (m : ℕ) : Finset (PauliVec ((m + 1) * (m + 1) * 2)) :=
  (Finset.univ.image fun p : ZMod (m + 1) × ZMod (m + 1) => tcStar m p.1 p.2) ∪
    (Finset.univ.image fun p : ZMod (m + 1) × ZMod (m + 1) => tcPlaq m p.1 p.2)

private lemma pauliSymp_tcStar {m : ℕ} (p : PauliVec ((m + 1) * (m + 1) * 2))
    (i j : ZMod (m + 1)) :
    pauliSymp p (tcStar m i j) =
      p.snd (tcEquiv m ((i, j), 0)) + p.snd (tcEquiv m ((i, j - 1), 0)) +
        p.snd (tcEquiv m ((i, j), 1)) + p.snd (tcEquiv m ((i - 1, j), 1)) := by
  simp only [tcStar, pauliSymp_add_right, pauliSymp_pauliUnit, Bool.false_eq_true, ↓reduceIte,
    add_assoc]

private lemma pauliSymp_tcPlaq {m : ℕ} (p : PauliVec ((m + 1) * (m + 1) * 2))
    (i j : ZMod (m + 1)) :
    pauliSymp p (tcPlaq m i j) =
      p.fst (tcEquiv m ((i, j), 0)) + p.fst (tcEquiv m ((i + 1, j), 0)) +
        p.fst (tcEquiv m ((i, j), 1)) + p.fst (tcEquiv m ((i, j + 1), 1)) := by
  simp only [tcPlaq, pauliSymp_add_right, pauliSymp_pauliUnit, ↓reduceIte, add_assoc]

private lemma pauliSymp_tcStar_tcPlaq {m : ℕ} (i j a b : ZMod (m + 1)) :
    pauliSymp (tcStar m i j) (tcPlaq m a b) = 0 := by
  rw [pauliSymp_tcPlaq]
  have h1 : ∀ x y : ZMod (m + 1), (x + 1 = y) ↔ (x = y - 1) := fun _ _ => eq_sub_iff_add_eq.symm
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [tcStar, Prod.fst_add, Pi.add_apply, pauliUnit, Bool.false_eq_true, ↓reduceIte,
    Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.zero_ne_one, h10, and_false,
    and_true, add_zero, zero_add, h1]
  have hcomm : ∀ x y : ZMod (m + 1), (x = y) ↔ (y = x) := fun _ _ => eq_comm
  simp only [hcomm a i, hcomm b j, hcomm a (i - 1), hcomm b (j - 1)]
  set u1 : ZMod 2 := if i = a ∧ j = b then 1 else 0
  set u2 : ZMod 2 := if i = a ∧ j - 1 = b then 1 else 0
  set u3 : ZMod 2 := if i - 1 = a ∧ j = b then 1 else 0
  set u4 : ZMod 2 := if i - 1 = a ∧ j - 1 = b then 1 else 0
  calc (u1 + u2) + (u3 + u4) + (u1 + u3) + (u2 + u4)
      = (u1 + u2 + u3 + u4) + (u1 + u2 + u3 + u4) := by ring
    _ = 0 := CharTwo.add_self_eq_zero _

private lemma tcStar_mem_gens (m : ℕ) (i j : ZMod (m + 1)) :
    tcStar m i j ∈ toricCodeGens m :=
  Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

private lemma tcPlaq_mem_gens (m : ℕ) (i j : ZMod (m + 1)) :
    tcPlaq m i j ∈ toricCodeGens m :=
  Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

private def toricCode (m : ℕ) : StabilizerCode ((m + 1) * (m + 1) * 2) where
  stab := Submodule.span (ZMod 2) (toricCodeGens m : Set (PauliVec ((m + 1) * (m + 1) * 2)))
  isotropic p hp :=
    (mem_sympOrth_span_iff (toricCodeGens m) p).mpr fun g₂ hg₂ => by
      rw [pauliSymp_comm]
      exact (mem_sympOrth_span_iff (toricCodeGens m) g₂).mpr (fun g₁ hg₁ => by
        rw [pauliSymp_comm]
        simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hg₁ hg₂
        rcases hg₁ with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ <;>
          rcases hg₂ with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
        · simp only [tcStar, pauliSymp_add_left, pauliSymp_add_right, pauliSymp_pauliUnit_same,
            add_zero]
        · exact pauliSymp_tcStar_tcPlaq i j a b
        · rw [pauliSymp_comm]
          exact pauliSymp_tcStar_tcPlaq a b i j
        · simp only [tcPlaq, pauliSymp_add_left, pauliSymp_add_right, pauliSymp_pauliUnit_same,
            add_zero]) p hp

private lemma sum_tc_shift {m : ℕ} (isZ : Bool) (c : ZMod (m + 1) → ZMod (m + 1) → ZMod 2)
    (δr δs : ZMod (m + 1)) (b : Fin 2) :
    ∑ r, ∑ s, c r s • pauliUnit isZ (tcEquiv m ((r + δr, s + δs), b)) =
      ∑ r, ∑ s, c (r - δr) (s - δs) • pauliUnit isZ (tcEquiv m ((r, s), b)) := by
  refine Fintype.sum_equiv (Equiv.addRight δr) _ _ fun r => ?_
  refine Fintype.sum_equiv (Equiv.addRight δs) _ _ fun s => ?_
  change c r s • pauliUnit isZ (tcEquiv m ((r + δr, s + δs), b)) =
    c ((r + δr) - δr) ((s + δs) - δs) • pauliUnit isZ (tcEquiv m ((r + δr, s + δs), b))
  rw [add_sub_cancel_right, add_sub_cancel_right]

private lemma sum_tc_coboundary {m : ℕ} (isZ : Bool)
    (c : ZMod (m + 1) → ZMod (m + 1) → ZMod 2)
    (δr0 δs0 δr1 δs1 : ZMod (m + 1))
    (f : Fin ((m + 1) * (m + 1) * 2) → ZMod 2)
    (h0 : ∀ r s, f (tcEquiv m ((r, s), 0)) = c r s + c (r - δr0) (s - δs0))
    (h1 : ∀ r s, f (tcEquiv m ((r, s), 1)) = c r s + c (r - δr1) (s - δs1)) :
    ∑ q, f q • pauliUnit isZ q =
      ∑ r, ∑ s, c r s •
        (pauliUnit isZ (tcEquiv m ((r, s), 0)) + pauliUnit isZ (tcEquiv m ((r + δr0, s + δs0), 0)) +
          (pauliUnit isZ (tcEquiv m ((r, s), 1)) +
            pauliUnit isZ (tcEquiv m ((r + δr1, s + δs1), 1)))) := by
  rw [← Equiv.sum_comp (tcEquiv m), Fintype.sum_prod_type_right, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type, h0, h1, add_smul, smul_add, Finset.sum_add_distrib,
    sum_tc_shift]

private lemma toricCode_hasDistance (m : ℕ) : (toricCode m).HasDistance (m + 1) := by
  intro p hpC hpS
  by_contra hlt
  push Not at hlt
  obtain ⟨cZ, hcZh, hcZv⟩ := toric_cycle_eq_boundary
    (fun i j => p.snd (tcEquiv m ((i, j), 0))) (fun i j => p.snd (tcEquiv m ((i, j), 1)))
    (fun i j => pauliSymp_tcStar p i j ▸ hpC _ (Submodule.subset_span (tcStar_mem_gens m i j)))
    (exists_zero_slice hlt (fun j i => tcEquiv m ((i, j), 0))
      (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).2)
      (fun v => v.snd) (fun _ h => mem_pauliSupp.mpr (Or.inr h)))
    (exists_zero_slice hlt (fun i j => tcEquiv m ((i, j), 1))
      (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).1)
      (fun v => v.snd) (fun _ h => mem_pauliSupp.mpr (Or.inr h)))
  obtain ⟨cX', hcXh', hcXv'⟩ := toric_cycle_eq_boundary
    (fun i j => p.fst (tcEquiv m ((-i, -j), 1))) (fun i j => p.fst (tcEquiv m ((-i, -j), 0)))
    (fun i j => by
      have h := pauliSymp_tcPlaq p (-i) (-j) ▸
        hpC _ (Submodule.subset_span (tcPlaq_mem_gens m (-i) (-j)))
      rw [show -(i - 1) = -i + 1 by ring, show -(j - 1) = -j + 1 by ring]
      calc _ = p.fst (tcEquiv m ((-i, -j), 0)) + p.fst (tcEquiv m ((-i + 1, -j), 0)) +
            p.fst (tcEquiv m ((-i, -j), 1)) + p.fst (tcEquiv m ((-i, -j + 1), 1)) := by ring
        _ = 0 := h)
    (exists_zero_slice hlt (fun j i => tcEquiv m ((-i, -j), 1))
      (fun _ _ _ _ h => neg_inj.mp (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).2)
      (fun v => v.fst) (fun _ h => mem_pauliSupp.mpr (Or.inl h)))
    (exists_zero_slice hlt (fun i j => tcEquiv m ((-i, -j), 0))
      (fun _ _ _ _ h => neg_inj.mp (Prod.mk.inj (Prod.mk.inj (Equiv.injective _ h)).1).1)
      (fun v => v.fst) (fun _ h => mem_pauliSupp.mpr (Or.inl h)))
  let cX : ZMod (m + 1) → ZMod (m + 1) → ZMod 2 := fun i j => cX' (-i) (-j)
  have hpeq : p = (∑ r, ∑ s, cX r s • tcStar m r s) + (∑ r, ∑ s, cZ r s • tcPlaq m r s) := by
    rw [pauliVec_eq_sum_units p]
    congr 1
    · simpa only [tcStar, add_zero, sub_eq_add_neg] using
        sum_tc_coboundary false cX 0 (-1) (-1) 0 p.fst
          (fun r s => by
            simpa only [cX, neg_neg, sub_zero, sub_neg_eq_add, show -s - 1 = -(s + 1) by ring]
              using hcXv' (-r) (-s))
          (fun r s => by
            simpa only [cX, neg_neg, sub_zero, sub_neg_eq_add, show -r - 1 = -(r + 1) by ring]
              using hcXh' (-r) (-s))
    · simpa only [tcPlaq, add_zero] using
        sum_tc_coboundary true cZ 1 0 0 1 p.snd
          (fun r s => by simpa only [sub_zero] using hcZh r s)
          (fun r s => by simpa only [sub_zero] using hcZv r s)
  exact hpS (hpeq ▸ (toricCode m).stab.add_mem
    (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (tcStar_mem_gens m r s)))
    (Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
      (Submodule.subset_span (tcPlaq_mem_gens m r s))))

private lemma toricCode_logicalDim_pos (m : ℕ) : 0 < (toricCode m).logicalDim := by
  let lZ : PauliVec ((m + 1) * (m + 1) * 2) :=
    (0, fun q => if ((tcEquiv m).symm q).1.1 = 0 ∧ ((tcEquiv m).symm q).2 = 0 then 1 else 0)
  let lX : PauliVec ((m + 1) * (m + 1) * 2) :=
    (fun q => if ((tcEquiv m).symm q).1.2 = 0 ∧ ((tcEquiv m).symm q).2 = 0 then 1 else 0, 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlC : lZ ∈ (toricCode m).centralizer :=
    (mem_sympOrth_span_iff _ lZ).mpr fun g hg => by
      simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · rw [pauliSymp_tcStar]
        simp only [lZ, Equiv.symm_apply_apply, h10, and_false, and_true, ↓reduceIte,
          CharTwo.add_self_eq_zero]
      · rw [pauliSymp_tcPlaq]
        simp only [lZ, Pi.zero_apply, add_zero]
  have hlXC : lX ∈ (toricCode m).centralizer :=
    (mem_sympOrth_span_iff _ lX).mpr fun g hg => by
      simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
      · rw [pauliSymp_tcStar]
        simp only [lX, Pi.zero_apply, add_zero]
      · rw [pauliSymp_tcPlaq]
        simp only [lX, Equiv.symm_apply_apply, h10, and_false, and_true, ↓reduceIte,
          CharTwo.add_self_eq_zero]
  have hlnotS : lZ ∉ (toricCode m).stab := fun hmem => by
    have hcomm : pauliSymp lX lZ = 0 := hlXC lZ hmem
    have h1 : pauliSymp lX lZ = 1 := by
      rw [pauliSymp, ← Equiv.sum_comp (tcEquiv m), Fintype.sum_prod_type_right, Fin.sum_univ_two]
      simp only [lX, lZ, Pi.zero_apply, mul_zero, add_zero, Equiv.symm_apply_apply, h10,
        and_false, and_true, ↓reduceIte, Finset.sum_const_zero, Fintype.sum_prod_type, mul_ite,
        mul_one, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ]
    exact one_ne_zero (h1.symm.trans hcomm)
  by_contra h0
  set N : ℕ := (m + 1) * (m + 1) * 2
  have hdimC : Module.finrank (ZMod 2) (toricCode m).centralizer +
      Module.finrank (ZMod 2) (toricCode m).stab = 2 * N :=
    finrank_sympOrth_add_finrank (toricCode m).stab
  have hle : (toricCode m).stab ≤ (toricCode m).centralizer :=
    fun p hp q hq => (toricCode m).isotropic p hp q hq
  have hle_rank := Submodule.finrank_mono hle
  have hld : (toricCode m).logicalDim = N - Module.finrank (ZMod 2) (toricCode m).stab := rfl
  exact hlnotS ((Submodule.eq_of_le_of_finrank_eq hle (by omega)) ▸ hlC)

private def toricCodeLocal2D (m : ℕ) :
    LocalStabilizerCode 2 (m + 1) 1 2 ((m + 1) * (m + 1) * 2) where
  code := toricCode m
  gens := toricCodeGens m
  span_gens := rfl
  pos q := ![zmodToFin ((tcEquiv m).symm q).1.1, zmodToFin ((tcEquiv m).symm q).1.2]
  site_cap x := by
    have hsub : (Finset.univ.filter fun q =>
        (![zmodToFin ((tcEquiv m).symm q).1.1, zmodToFin ((tcEquiv m).symm q).1.2] :
          Fin 2 → Fin (m + 1)) = x) ⊆
        {tcEquiv m ((x 0, x 1), 0), tcEquiv m ((x 0, x 1), 1)} := by
      intro q hq
      have hpos := (Finset.mem_filter.mp hq).2
      have h0 : ((tcEquiv m).symm q).1.1 = x 0 :=
        ZMod.val_injective (m + 1) (congrArg Fin.val (congrFun hpos 0))
      have h1 : ((tcEquiv m).symm q).1.2 = x 1 :=
        ZMod.val_injective (m + 1) (congrArg Fin.val (congrFun hpos 1))
      have hmk : ∀ b : Fin 2, ((tcEquiv m).symm q).2 = b → q = tcEquiv m ((x 0, x 1), b) :=
        fun b hb => (tcEquiv m).symm.injective (by
          rw [Equiv.symm_apply_apply]
          exact Prod.ext (Prod.ext h0 h1) hb)
      have h2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (h2 ((tcEquiv m).symm q).2).imp (hmk 0) (hmk 1)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  local_gens g hg u hu v hv := by
    have hprev : ∀ a : ZMod (m + 1),
        toricCoordDist (m + 1) (zmodToFin a) (zmodToFin (a + (-1))) ≤ 1 := fun a => by
      rw [toricCoordDist_comm]
      have h := toricCoordDist_add_one (a + (-1))
      rwa [show a + (-1) + 1 = a by ring] at h
    rw [toricLinfDist_le_iff]
    have hbox : ∀ (a b : ZMod (m + 1)) {δ : ZMod (m + 1)},
        (∀ c, toricCoordDist (m + 1) (zmodToFin c) (zmodToFin (c + δ)) ≤ 1) →
        (∀ q ∈ pauliSupp g,
          (((tcEquiv m).symm q).1.1 = a ∨ ((tcEquiv m).symm q).1.1 = a + δ) ∧
          (((tcEquiv m).symm q).1.2 = b ∨ ((tcEquiv m).symm q).1.2 = b + δ)) →
        ∀ k : Fin 2, toricCoordDist (m + 1)
          (![zmodToFin ((tcEquiv m).symm u).1.1, zmodToFin ((tcEquiv m).symm u).1.2] k)
          (![zmodToFin ((tcEquiv m).symm v).1.1, zmodToFin ((tcEquiv m).symm v).1.2] k) ≤ 1 := by
      intro a b δ hδ hsupp k
      fin_cases k
      · exact toricCoordDist_pair_le_one (hδ a) (hsupp u hu).1 (hsupp v hv).1
      · exact toricCoordDist_pair_le_one (hδ b) (hsupp u hu).2 (hsupp v hv).2
    simp only [toricCodeGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · exact hbox a b hprev fun q hq => by
        rcases mem_pauliSupp_add4_unit hq with rfl | rfl | rfl | rfl <;>
          simp only [Equiv.symm_apply_apply, sub_eq_add_neg, true_or, or_true, and_self]
    · exact hbox a b toricCoordDist_add_one fun q hq => by
        rcases mem_pauliSupp_add4_unit hq with rfl | rfl | rfl | rfl <;>
          simp only [Equiv.symm_apply_apply, true_or, or_true, and_self]

private lemma card_toricBox_toricCode (m ℓ : ℕ) (hℓ : ℓ ≤ m + 1) :
    ℓ * ℓ * 2 ≤
      ((toricCodeLocal2D m).qubitsIn (toricBox (fun _ => (0 : Fin (m + 1))) ℓ)).card := by
  let f : Fin ℓ × Fin ℓ × Fin 2 → Fin ((m + 1) * (m + 1) * 2) := fun x =>
    tcEquiv m (((x.1.val : ZMod (m + 1)), (x.2.1.val : ZMod (m + 1))), x.2.2)
  have hinj : Function.Injective f := fun x y h => by
    have h1 := Equiv.injective (tcEquiv m) h
    have hx : x.1.val = y.1.val := by
      have hv := congrArg ZMod.val (Prod.mk.inj (Prod.mk.inj h1).1).1
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    have hy : x.2.1.val = y.2.1.val := by
      have hv := congrArg ZMod.val (Prod.mk.inj (Prod.mk.inj h1).1).2
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Prod.ext (Fin.ext hx) (Prod.ext (Fin.ext hy) (Prod.mk.inj h1).2)
  have hsub : Finset.univ.image f ⊆
      (toricCodeLocal2D m).qubitsIn (toricBox (fun _ => (0 : Fin (m + 1))) ℓ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, y, b⟩, _, rfl⟩
    rw [LocalStabilizerCode.mem_qubitsIn, toricBox, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    fin_cases i
    · simp only [f, toricCodeLocal2D, Equiv.symm_apply_apply, zmodToFin, Fin.zero_eta,
        Matrix.cons_val_zero, Fin.val_zero, Nat.sub_zero, Nat.add_mod_right,
        ZMod.val_natCast_of_lt (by omega : x.val < m + 1)]
      exact (Nat.mod_eq_of_lt (by omega)).trans_lt x.isLt
    · simp only [f, toricCodeLocal2D, Equiv.symm_apply_apply, zmodToFin, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_zero, Nat.sub_zero, Nat.add_mod_right,
        ZMod.val_natCast_of_lt (by omega : y.val < m + 1)]
      exact (Nat.mod_eq_of_lt (by omega)).trans_lt y.isLt
  have hcard : ℓ * ℓ * 2 = (Finset.univ : Finset (Fin ℓ × Fin ℓ × Fin 2)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  rw [hcard, ← Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card hsub

/-- Non-degenerate `isCorrectable_toricBox` witness on the 2D `91 × 91` toric stabilizer code
(`logicalDim > 0`, `HasDistance 91`, `ρ = 2`, `r = 1`, `ℓ = 7`, `2 * 5 * 9 = 90 < 91`), where
`|qubitsIn (toricBox o 7)| = 98 ≥ 91 = d` strictly exceeds the `isCorrectable_of_card_lt` regime,
alongside non-correctability of `Finset.univ`. -/
example :
    let C := toricCodeLocal2D 90
    0 < C.code.logicalDim ∧
      C.code.HasDistance 91 ∧
      91 ≤ (C.qubitsIn (toricBox (fun _ => (0 : Fin 91)) 7)).card ∧
      C.code.IsCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 91)) 7)) ∧
      ¬ C.code.IsCorrectable Finset.univ := by
  intro C
  have hk : 0 < C.code.logicalDim := toricCode_logicalDim_pos 90
  have hD : C.code.HasDistance 91 := toricCode_hasDistance 90
  have hcard : 91 ≤ (C.qubitsIn (toricBox (fun _ => (0 : Fin 91)) 7)).card :=
    (by decide : 91 ≤ 7 * 7 * 2).trans (card_toricBox_toricCode 90 7 (by omega))
  exact ⟨hk, hD, hcard, isCorrectable_toricBox C hD (fun _ => 0) 7 (by omega),
    not_isCorrectable_univ C.code hk⟩

/-! ### 3. Parametric 2D `m × m` Bacon–Shor subsystem code (`isBareCorrectable_toricBox`) -/

/-- Any zero-sum linear combination over `ZMod 2` lies in a submodule containing all adjacent
pairs `emb k + emb (k + 1)`. -/
private lemma sum_smul_mem_of_adj_mem {N m : ℕ} {S : Submodule (ZMod 2) (PauliVec N)}
    (emb : Fin m → PauliVec N) (v : Fin m → ZMod 2)
    (hadj : ∀ k : Fin (m - 1), emb ⟨k.val, by omega⟩ + emb ⟨k.val + 1, by omega⟩ ∈ S)
    (hsum : ∑ t : Fin m, v t = 0) :
    ∑ t : Fin m, v t • emb t ∈ S := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, S.zero_mem]
  · let z0 : Fin m := ⟨0, hm⟩
    have hself : ∀ x : PauliVec N, x + x = 0 := fun x => by
      have h2 : ((1 : ZMod 2) + 1) • x = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]
      rwa [add_smul, one_smul] at h2
    have hdiff : ∀ t : ℕ, (ht : t < m) → emb ⟨t, ht⟩ + emb z0 ∈ S := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [hself]
        exact S.zero_mem
      | succ t ih =>
        intro ht
        have hadd := S.add_mem (ih (by omega)) (hadj ⟨t, by omega⟩)
        have heq : emb ⟨t, by omega⟩ + emb z0 + (emb ⟨t, by omega⟩ + emb ⟨t + 1, ht⟩) =
            emb ⟨t + 1, ht⟩ + emb z0 := by
          rw [add_assoc, add_left_comm (emb z0), ← add_assoc, hself, zero_add, add_comm]
        rwa [heq] at hadd
    have hcomb : ∑ t : Fin m, v t • (emb t + emb z0) ∈ S :=
      S.sum_mem fun t _ => S.smul_mem (v t) (hdiff t.val t.isLt)
    simpa only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, zero_smul,
      add_zero] using hcomb

private def bsXGen (m : ℕ) (i : Fin m) (j : Fin (m - 1)) : PauliVec (m * m) :=
  pauliUnit false (finProdFinEquiv (i, ⟨j.val, by omega⟩)) +
    pauliUnit false (finProdFinEquiv (i, ⟨j.val + 1, by omega⟩))

private def bsZGen (m : ℕ) (i : Fin (m - 1)) (j : Fin m) : PauliVec (m * m) :=
  pauliUnit true (finProdFinEquiv (⟨i.val, by omega⟩, j)) +
    pauliUnit true (finProdFinEquiv (⟨i.val + 1, by omega⟩, j))

private def baconShorGens (m : ℕ) : Finset (PauliVec (m * m)) :=
  (Finset.univ.image fun p : Fin m × Fin (m - 1) => bsXGen m p.1 p.2) ∪
    (Finset.univ.image fun p : Fin (m - 1) × Fin m => bsZGen m p.1 p.2)

private def baconShor (m : ℕ) : SubsystemCode (m * m) where
  gauge := Submodule.span (ZMod 2) (baconShorGens m : Set (PauliVec (m * m)))

private lemma bsXGen_mem_gauge (m : ℕ) (i : Fin m) (j : Fin (m - 1)) :
    bsXGen m i j ∈ (baconShor m).gauge :=
  Submodule.subset_span (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun x : Fin m × Fin (m - 1) => bsXGen m x.1 x.2)
      (Finset.mem_univ (i, j))))

private lemma bsZGen_mem_gauge (m : ℕ) (i : Fin (m - 1)) (j : Fin m) :
    bsZGen m i j ∈ (baconShor m).gauge :=
  Submodule.subset_span (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun x : Fin (m - 1) × Fin m => bsZGen m x.1 x.2)
      (Finset.mem_univ (i, j))))

private def bsRowZ (m : ℕ) (i : Fin m) : PauliVec (m * m) :=
  (0, fun q => if (finProdFinEquiv.symm q).1 = i then 1 else 0)

private def bsColX (m : ℕ) (j : Fin m) : PauliVec (m * m) :=
  (fun q => if (finProdFinEquiv.symm q).2 = j then 1 else 0, 0)

private lemma pauliSymp_bsRowZ {m : ℕ} (p : PauliVec (m * m)) (i : Fin m) :
    pauliSymp p (bsRowZ m i) = ∑ j : Fin m, p.fst (finProdFinEquiv (i, j)) := by
  rw [pauliSymp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
  simp only [bsRowZ, Pi.zero_apply, mul_zero, add_zero, Equiv.symm_apply_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma pauliSymp_bsColX {m : ℕ} (p : PauliVec (m * m)) (j : Fin m) :
    pauliSymp p (bsColX m j) = ∑ i : Fin m, p.snd (finProdFinEquiv (i, j)) := by
  rw [pauliSymp, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [bsColX, Pi.zero_apply, mul_zero, zero_add, Equiv.symm_apply_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma bsRowZ_mem_sympOrth_gauge (m : ℕ) (i : Fin m) :
    bsRowZ m i ∈ sympOrth (baconShor m).gauge :=
  (mem_sympOrth_span_iff _ _).mpr fun g hg => by
    simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · simp only [bsXGen, pauliSymp_add_right, pauliSymp_pauliUnit, Bool.false_eq_true, ↓reduceIte,
        bsRowZ, Equiv.symm_apply_apply, CharTwo.add_self_eq_zero]
    · simp only [bsZGen, pauliSymp_add_right, pauliSymp_pauliUnit, ↓reduceIte, bsRowZ,
        Pi.zero_apply, add_zero]

private lemma bsColX_mem_sympOrth_gauge (m : ℕ) (j : Fin m) :
    bsColX m j ∈ sympOrth (baconShor m).gauge :=
  (mem_sympOrth_span_iff _ _).mpr fun g hg => by
    simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
    · simp only [bsXGen, pauliSymp_add_right, pauliSymp_pauliUnit, Bool.false_eq_true, ↓reduceIte,
        bsColX, Pi.zero_apply, add_zero]
    · simp only [bsZGen, pauliSymp_add_right, pauliSymp_pauliUnit, ↓reduceIte, bsColX,
        Equiv.symm_apply_apply, CharTwo.add_self_eq_zero]

private lemma mem_baconShor_gauge_iff (m : ℕ) (p : PauliVec (m * m)) :
    p ∈ (baconShor m).gauge ↔
      (∀ i : Fin m, ∑ j : Fin m, p.fst (finProdFinEquiv (i, j)) = 0) ∧
      (∀ j : Fin m, ∑ i : Fin m, p.snd (finProdFinEquiv (i, j)) = 0) := by
  constructor
  · intro hp
    exact ⟨fun i => by
        rw [← pauliSymp_bsRowZ, pauliSymp_comm]
        exact bsRowZ_mem_sympOrth_gauge m i p hp,
      fun j => by
        rw [← pauliSymp_bsColX, pauliSymp_comm]
        exact bsColX_mem_sympOrth_gauge m j p hp⟩
  · rintro ⟨hX, hZ⟩
    rw [pauliVec_eq_sum_units p]
    refine (baconShor m).gauge.add_mem ?_ ?_
    · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      exact Submodule.sum_mem _ fun i _ =>
        sum_smul_mem_of_adj_mem (fun j => pauliUnit false (finProdFinEquiv (i, j)))
          (fun j => p.fst (finProdFinEquiv (i, j))) (fun k => bsXGen_mem_gauge m i k) (hX i)
    · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
      exact Submodule.sum_mem _ fun j _ =>
        sum_smul_mem_of_adj_mem (fun i => pauliUnit true (finProdFinEquiv (i, j)))
          (fun i => p.snd (finProdFinEquiv (i, j))) (fun k => bsZGen_mem_gauge m k j) (hZ j)

private lemma baconShor_rowZ_pair_mem_stab (m : ℕ) (i₁ i₂ : Fin m) :
    bsRowZ m i₁ + bsRowZ m i₂ ∈ (baconShor m).stab :=
  ⟨(mem_baconShor_gauge_iff m _).mpr
    ⟨fun _ => by simp only [Prod.fst_add, bsRowZ, Pi.add_apply, Pi.zero_apply, add_zero,
        Finset.sum_const_zero],
      fun _ => by simp only [Prod.snd_add, bsRowZ, Pi.add_apply, Equiv.symm_apply_apply,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        CharTwo.add_self_eq_zero]⟩,
    (sympOrth (baconShor m).gauge).add_mem (bsRowZ_mem_sympOrth_gauge m i₁)
      (bsRowZ_mem_sympOrth_gauge m i₂)⟩

private lemma baconShor_colX_pair_mem_stab (m : ℕ) (j₁ j₂ : Fin m) :
    bsColX m j₁ + bsColX m j₂ ∈ (baconShor m).stab :=
  ⟨(mem_baconShor_gauge_iff m _).mpr
    ⟨fun _ => by simp only [Prod.fst_add, bsColX, Pi.add_apply, Equiv.symm_apply_apply,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        CharTwo.add_self_eq_zero],
      fun _ => by simp only [Prod.snd_add, bsColX, Pi.add_apply, Pi.zero_apply, add_zero,
        Finset.sum_const_zero]⟩,
    (sympOrth (baconShor m).gauge).add_mem (bsColX_mem_sympOrth_gauge m j₁)
      (bsColX_mem_sympOrth_gauge m j₂)⟩

private lemma baconShor_hasDistance (m : ℕ) : (baconShor m).HasDistance m := by
  intro p hpD hpnotG
  by_contra hlt
  push Not at hlt
  have hzero : ∀ (S : Fin m → PauliVec (m * m)) (f : Fin m → Fin m → Fin (m * m))
      (proj : PauliVec (m * m) → Fin (m * m) → ZMod 2),
      (∀ a a' b b', f a b = f a' b' → a = a') → (∀ q, proj p q ≠ 0 → q ∈ pauliSupp p) →
      (∀ a b, S a + S b ∈ (baconShor m).stab) → (∀ a, pauliSymp p (S a) = ∑ b, proj p (f a b)) →
      ∀ a₀, ∑ b, proj p (f a₀ b) = 0 := fun S f proj hf hproj hstab hsymp a₀ => by
    obtain ⟨a, ha⟩ := exists_zero_slice hlt f hf proj hproj
    simpa only [pauliSymp_add_right, hsymp a₀, hsymp a, Finset.sum_eq_zero fun b _ => ha b,
      add_zero] using hpD _ (hstab a₀ a)
  exact hpnotG ((mem_baconShor_gauge_iff m p).mpr
    ⟨hzero (bsRowZ m) (fun a b => finProdFinEquiv (a, b)) (fun v => v.fst)
      (fun _ _ _ _ h => (Prod.mk.inj (Equiv.injective _ h)).1)
      (fun _ h => mem_pauliSupp.mpr (Or.inl h)) (baconShor_rowZ_pair_mem_stab m)
      (pauliSymp_bsRowZ p),
     hzero (bsColX m) (fun b a => finProdFinEquiv (a, b)) (fun v => v.snd)
      (fun _ _ _ _ h => (Prod.mk.inj (Equiv.injective _ h)).2)
      (fun _ h => mem_pauliSupp.mpr (Or.inr h)) (baconShor_colX_pair_mem_stab m)
      (pauliSymp_bsColX p)⟩)

private lemma baconShor_logicalDim_pos (m : ℕ) (hm : 0 < m) :
    0 < (baconShor m).logicalDim := by
  let z0 : Fin m := ⟨0, hm⟩
  have hlD : bsColX m z0 ∈ (baconShor m).dressedLogical := fun s hs =>
    bsColX_mem_sympOrth_gauge m z0 s hs.1
  have hlnotG : bsColX m z0 ∉ (baconShor m).gauge := fun hmem => by
    have hrow := ((mem_baconShor_gauge_iff m (bsColX m z0)).mp hmem).1 z0
    simp only [bsColX, Equiv.symm_apply_apply, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hrow
    exact one_ne_zero hrow
  by_contra h0
  have hdim := (baconShor m).two_mul_logicalDim_add_finrank_gauge_add_finrank_stab
  have hdimD : Module.finrank (ZMod 2) (baconShor m).dressedLogical +
      Module.finrank (ZMod 2) (baconShor m).stab = 2 * (m * m) :=
    finrank_sympOrth_add_finrank (baconShor m).stab
  exact hlnotG ((Submodule.eq_of_le_of_finrank_eq
    (baconShor m).gauge_le_dressedLogical (by omega)).ge hlD)

private lemma baconShor_gauge_ne_stab (m : ℕ) (hm : 2 ≤ m) :
    (baconShor m).gauge ≠ (baconShor m).stab := fun h => by
  let gX := bsXGen m ⟨0, by omega⟩ ⟨0, by omega⟩
  let gZ := bsZGen m ⟨0, by omega⟩ ⟨0, by omega⟩
  have hcomm : pauliSymp gX gZ = 0 :=
    (h ▸ bsXGen_mem_gauge m ⟨0, by omega⟩ ⟨0, by omega⟩).2 gZ
      (bsZGen_mem_gauge m ⟨0, by omega⟩ ⟨0, by omega⟩)
  have h1 : pauliSymp gX gZ = 1 := by
    dsimp only [gX, gZ, bsZGen]
    rw [pauliSymp_add_right, pauliSymp_pauliUnit, pauliSymp_pauliUnit]
    simp only [bsXGen, Prod.fst_add, Pi.add_apply, pauliUnit, Bool.false_eq_true, ↓reduceIte,
      Pi.single_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff, zero_add, Nat.zero_ne_one,
      Nat.one_ne_zero, and_false, false_and, add_zero]
  exact one_ne_zero (h1.symm.trans hcomm)

private lemma openLinfDist_of_mem_pair {n m : ℕ} (pos : Fin n → Fin 2 → Fin m)
    {q₁ q₂ u v : Fin n} (hu : u = q₁ ∨ u = q₂) (hv : v = q₁ ∨ v = q₂)
    (hd : ∀ k : Fin 2, openCoordDist (pos q₁ k) (pos q₂ k) ≤ 1) :
    openLinfDist (pos u) (pos v) ≤ 1 := by
  refine Finset.sup_le fun k _ => ?_
  have h := hd k
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  all_goals
    unfold openCoordDist at h ⊢
    split_ifs at h ⊢ <;> omega

private def baconShorLocal2D (m : ℕ) : LocalSubsystemCode 2 m 1 1 (m * m) :=
  LocalSubsystemCode.ofOpenBoundary (baconShor m) (baconShorGens m) rfl
    (fun q => ![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2])
    (fun x => by
      have hsub : (Finset.univ.filter fun q : Fin (m * m) =>
          (![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2] : Fin 2 → Fin m) = x) ⊆
          {finProdFinEquiv (x 0, x 1)} := by
        intro q hq
        have hpos := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_singleton]
        exact finProdFinEquiv.symm.injective (by
          rw [Equiv.symm_apply_apply]
          exact Prod.ext (congrFun hpos 0) (congrFun hpos 1))
      exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl]))
    (fun g hg u hu v hv => by
      simp only [baconShorGens, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
      rcases hg with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩
      · refine openLinfDist_of_mem_pair
          (fun q => ![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2])
          (mem_pauliSupp_add_unit hu) (mem_pauliSupp_add_unit hv) fun k => ?_
        fin_cases k
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Equiv.symm_apply_apply, openCoordDist,
            le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_le]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Equiv.symm_apply_apply,
            openCoordDist, Nat.le_add_right, ↓reduceIte, add_tsub_cancel_left, le_refl]
      · refine openLinfDist_of_mem_pair
          (fun q => ![(finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2])
          (mem_pauliSupp_add_unit hu) (mem_pauliSupp_add_unit hv) fun k => ?_
        fin_cases k
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Equiv.symm_apply_apply, openCoordDist,
            Nat.le_add_right, ↓reduceIte, add_tsub_cancel_left, le_refl]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Equiv.symm_apply_apply,
            openCoordDist, le_refl, ↓reduceIte, Nat.sub_self, Nat.zero_le])

/-- Genuine non-stabilizer witness for the 2×2 Bacon–Shor `[[4, 1, 1, 2]]` code (`baconShor 2`):
`gauge ≠ stab`, `logicalDim > 0`, exact dimension law, even radical codimension, `HasDistance 2`,
subsystem quantum Singleton bound (`logicalDim + 2 * (d - 1) ≤ 4`, strictly loose here since
`k = 1`, `r_gauge = 1`, `1 + 2 = 3 < 4`), and bare cleaning lemma on `{0}`. -/
example :
    (baconShor 2).gauge ≠ (baconShor 2).stab ∧
      0 < (baconShor 2).logicalDim ∧
      2 * (baconShor 2).logicalDim +
        Module.finrank (ZMod 2) (baconShor 2).gauge +
        Module.finrank (ZMod 2) (baconShor 2).stab = 2 * 4 ∧
      Even (Module.finrank (ZMod 2) (baconShor 2).gauge -
        Module.finrank (ZMod 2) (baconShor 2).stab) ∧
      (baconShor 2).HasDistance 2 ∧
      (baconShor 2).logicalDim + 2 * (2 - 1) ≤ 4 ∧
      (∀ p ∈ (baconShor 2).dressedLogical, ∃ g ∈ (baconShor 2).gauge,
        pauliSupp (p + g) ⊆ ({0} : Finset (Fin 4))ᶜ) := by
  have hD : (baconShor 2).HasDistance 2 := baconShor_hasDistance 2
  have hk : 0 < (baconShor 2).logicalDim := baconShor_logicalDim_pos 2 (by omega)
  have h0 : (baconShor 2).IsBareCorrectable {0} :=
    (baconShor 2).isBareCorrectable_of_isCorrectable
      ((baconShor 2).isCorrectable_of_card_lt hD (by decide))
  exact ⟨baconShor_gauge_ne_stab 2 le_rfl, hk,
    (baconShor 2).two_mul_logicalDim_add_finrank_gauge_add_finrank_stab,
    even_finrank_sub_radical (baconShor 2).gauge, hD, (baconShor 2).quantum_singleton_bound hk hD,
    fun _ hp => (baconShor 2).bare_cleaning_lemma h0 hp⟩

/-- 2D subsystem Bravyi–Terhal and Bravyi (2011) tradeoff witnesses on the non-stabilizer
2×2 Bacon–Shor local subsystem code. -/
example :
    let C := baconShorLocal2D 2
    0 < bravyiSubsystemConst 2 1 1 ∧
      2 ≤ 1 * (2 * 1 + 1) * 2 ^ (2 - 1) ∧
      C.code.logicalDim * 2 ≤ bravyiSubsystemConst 2 1 1 * 4 ∧
      (C.code.logicalDim : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) ≤
        ((1 * (2 * 2 * 1 + 1) : ℕ) : ℝ) ^ ((1 : ℝ) / ((2 - 1 : ℕ) : ℝ)) *
          ((8 * 2 * (1 + 1) : ℕ) : ℝ) * (4 : ℝ) := by
  intro C
  have hk : 0 < C.code.logicalDim := baconShor_logicalDim_pos 2 (by omega)
  have hD : C.code.HasDistance 2 := baconShor_hasDistance 2
  exact ⟨by
      dsimp only [bravyiSubsystemConst]
      omega,
    subsystem_bravyi_terhal_distance_bound C hk hD,
    bravyi_subsystem_tradeoff_2d C hD,
    bravyi_subsystem_tradeoff C le_rfl hD⟩

private lemma card_toricBox_baconShor (m ℓ : ℕ) (hm : 0 < m) (hℓ : ℓ ≤ m) :
    ℓ * ℓ ≤ ((baconShorLocal2D m).qubitsIn (toricBox (fun _ => (⟨0, hm⟩ : Fin m)) ℓ)).card := by
  let f : Fin ℓ × Fin ℓ → Fin (m * m) := fun x =>
    finProdFinEquiv (⟨x.1.val, by omega⟩, ⟨x.2.val, by omega⟩)
  have hinj : Function.Injective f := fun x y h => by
    have h1 := Equiv.injective finProdFinEquiv h
    have hx : x.1.val = y.1.val := congrArg (Fin.val (n := m)) (Prod.mk.inj h1).1
    have hy : x.2.val = y.2.val := congrArg (Fin.val (n := m)) (Prod.mk.inj h1).2
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  have hsub : Finset.univ.image f ⊆
      (baconShorLocal2D m).qubitsIn (toricBox (fun _ => (⟨0, hm⟩ : Fin m)) ℓ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, _, rfl⟩
    rw [LocalSubsystemCode.mem_qubitsIn, toricBox, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    fin_cases i
    · simp only [f, baconShorLocal2D, LocalSubsystemCode.ofOpenBoundary, Equiv.symm_apply_apply,
        Fin.zero_eta, Matrix.cons_val_zero, Nat.sub_zero, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt (by omega)).trans_lt x.isLt
    · simp only [f, baconShorLocal2D, LocalSubsystemCode.ofOpenBoundary, Equiv.symm_apply_apply,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.sub_zero, Nat.add_mod_right]
      exact (Nat.mod_eq_of_lt (by omega)).trans_lt y.isLt
  have hcard : ℓ * ℓ = (Finset.univ : Finset (Fin ℓ × Fin ℓ)).card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [hcard, ← Finset.card_image_of_injective _ hinj]
  exact Finset.card_le_card hsub

/-- Direct non-degenerate `isBareCorrectable_toricBox` witness on the non-stabilizer 2D `46 × 46`
Bacon–Shor local subsystem code (`gauge ≠ stab`, `logicalDim > 0`, `HasDistance 46`, `ρ = 1`,
`r = 1`, `ℓ = 7`, `1 * 5 * 9 = 45 < 46`), where `|qubitsIn (toricBox o 7)| = 49 ≥ 46 = d` strictly
exceeds the small-region `isCorrectable_of_card_lt` regime, alongside non-bare-correctability of
`Finset.univ`. -/
example :
    let C := baconShorLocal2D 46
    C.code.gauge ≠ C.code.stab ∧
      0 < C.code.logicalDim ∧
      C.code.HasDistance 46 ∧
      46 ≤ (C.qubitsIn (toricBox (fun _ => (0 : Fin 46)) 7)).card ∧
      C.code.IsBareCorrectable (C.qubitsIn (toricBox (fun _ => (0 : Fin 46)) 7)) ∧
      ¬ C.code.IsBareCorrectable Finset.univ := by
  intro C
  have hne_gs : C.code.gauge ≠ C.code.stab := baconShor_gauge_ne_stab 46 (by omega)
  have hk : 0 < C.code.logicalDim := baconShor_logicalDim_pos 46 (by omega)
  have hD : C.code.HasDistance 46 := baconShor_hasDistance 46
  have hcard : 46 ≤ (C.qubitsIn (toricBox (fun _ => (0 : Fin 46)) 7)).card :=
    (by decide : 46 ≤ 7 * 7).trans (card_toricBox_baconShor 46 7 (by omega) (by omega))
  have hnotUniv : ¬ C.code.IsBareCorrectable Finset.univ := fun hall => by
    have hk0 := C.code.logicalDim_le_card_compl_of_isBareCorrectable hall
    rw [Finset.compl_univ, Finset.card_empty] at hk0
    omega
  exact ⟨hne_gs, hk, hD, hcard, isBareCorrectable_toricBox C hD (fun _ => 0) 7 (by omega), hnotUniv⟩

end CslibFrontierTests.Foundations.Quantum.SubsystemLocality
