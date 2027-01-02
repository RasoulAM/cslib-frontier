/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.BogolyubovRuzsa.LargeSpectrum
public import CslibFrontier.Foundations.Combinatorics.Additive.DiffRep
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelley-Meka Counting Sifting, Characteristic-2 Spectral Positivity, and Subspace Density Increment

This module develops four reusable additive-combinatorial engines, starting in an arbitrary abelian
group and specializing cleanly to exact subspaces of `ι → ZMod 2` (with zero Bohr-set regularity
error):

1. **General abelian weighted pigeonhole and exact counting sifting (`weighted_pigeonhole_le`,
   `weighted_pigeonhole_sq_pair`, `kelley_meka_sifting_counting`)**: over any `[AddCommGroup G]`
   (without finiteness of `G`), the shifted intersection
   `siftedSet A s = {a ∈ A | ∀ i, a - s i ∈ A}` satisfies the exact moment identities
   `∑ s, |siftedSet A s| = |A|^k` and `∑ s, diffRep (siftedSet A s) x = (diffRep A x)^k`
   (`k = m + 1`), yielding a shift tuple `s` whose sifted subset `A'` satisfies
   `|A'| ≥ (1/2) (∑ R_A^-(x)^k) / |A|^k` and difference-average of any nonnegative `f` at most
   twice the `(R_A^-)^k`-weighted average (Kelley and Meka 2023, Proposition 4.1, Lemma 4.2, and
   Remark 4.3).
2. **`𝔽₂^ι` exact-subspace spectral positivity and heavy-pair sifting
   (`corrSubspace_pow_avg_eq_sum_sq`, `corrSubspace_pow_avg_nonneg`,
   `sifting_extract_dense_heavy_subspace`)**: over an exact subspace `W ≤ ι → ZMod 2`, translation
   invariance inside `W` holds with zero boundary error, giving exact spectral positivity for every
   `q : ℕ` and extracting a dense heavy-pair subset `S ⊆ R` from a `p`-th correlation moment bound.
3. **Chang-driven `𝔽₂^ι` subspace density increment (`chang_subspace_rel_codim_le`,
   `subspace_density_increment_of_large_fourier_mass`)**: combines subspace Parseval with
   `chang_finrank_span_largeSpec_le` from `LargeSpectrum.lean` to pass from large Fourier `L²` mass
   of `balIndSubspace W A` on `largeSpecZMod2 T η` to an exact sub-subspace
   `W' = W ⊓ (span(largeSpecZMod2 T η))ᗮ` of relative codimension at most
   `2 ln(1 / τ) / η²` and a coset density increment `α + M / α`.
4. **Iterative subspace density-increment driver (`SubspaceDensityIncrementResult`,
   `exists_subspace_density_increment_or_property`)**: an abstract reusable loop terminating in at
   most `⌊ln(1 / α₀) / ln(1 + δ)⌋` steps whenever each failure of a target property `P W A` yields
   a `(1 + δ)` multiplicative density increment with bounded relative codimension drop `D`.

## Main definitions

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.siftedSet`: shifted intersection
  `{a ∈ A | ∀ i, a - s i ∈ A}`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.densSubspace`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.normIndSubspace`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.balIndSubspace`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.corrSubspace`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.heavyCorrSubspace`: exact-subspace density,
  normalized/balanced indicators, correlation, and heavy correlation set over `ι → ZMod 2`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.fourierCoeffSubspace`: subspace-restricted real
  Fourier coefficients.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.HeavySubspaceSiftingResult`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.SubspaceDensityIncrementResult`: named-field
  witness structures for heavy-pair sifting and iterative density increment.

## Main results

* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.weighted_pigeonhole_le`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.weighted_pigeonhole_sq_pair`: weighted pigeonhole
  (Kelley and Meka 2023, Proposition 4.1).
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.kelley_meka_sifting_counting`: exact counting
  sifting lemma (Kelley and Meka 2023, Lemma 4.2 and Remark 4.3).
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.corrSubspace_pow_avg_eq_sum_sq`,
  `Cslib.Combinatorics.Additive.BogolyubovRuzsa.corrSubspace_pow_avg_nonneg`: exact `𝔽₂^ι`
  subspace spectral positivity.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.sifting_extract_dense_heavy_subspace`: heavy-pair
  sifting extraction on exact `𝔽₂^ι` subspaces.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.subspace_density_increment_of_large_fourier_mass`:
  Chang-driven subspace density increment with relative codimension at most `2 ln(1 / τ) / η²`.
* `Cslib.Combinatorics.Additive.BogolyubovRuzsa.exists_subspace_density_increment_or_property`:
  abstract reusable iterative subspace density-increment driver.

## References

* Z. Kelley and R. Meka, *Strong Bounds for 3-Progressions*, Proc. 64th IEEE FOCS (2023),
  pp. 933-973 (arXiv:2302.05537v6), Proposition 4.1, Lemma 4.2, and Remark 4.3 (pp. 17-20).
* T. Sanders, *On the Bogolyubov-Ruzsa lemma*, Analysis & PDE 5(3):627-655 (2012), Lemma A.4
  (arXiv:1011.0107v2).
* M.-C. Chang, *A polynomial bound in Freiman's theorem*, Duke Math. J. 113(3):399-419 (2002).
* Directly reuses `DiffRep.lean` (by Edward Lockhart and Samuel Schlesinger), `LargeSpectrum.lean`,
  and transitive `Foundations/` modules by Samuel Schlesinger (`ZModTwo`) and Christian
  Reitwiessner and Samuel Schlesinger (`ZModSpace`, `DotProductOrthogonal`).
-/

public section

namespace Cslib.Combinatorics.Additive.BogolyubovRuzsa

open Finset Matrix Module Cslib.BitString
open scoped BigOperators Pointwise

/-! ### General weighted pigeonhole (Kelley-Meka Proposition 4.1) -/

section WeightedPigeonhole

/-- **Weighted pigeonhole principle** (Kelley and Meka 2023, Proposition 4.1): for nonnegative
weights `w` with positive total weight on `Ω`, some `s ∈ Ω` with `0 < w s` attains at most the
`w`-weighted average of `f`. -/
theorem weighted_pigeonhole_le {α : Type*} {Ω : Finset α} {w f : α → ℝ}
    (hw : ∀ s ∈ Ω, 0 ≤ w s) (hW : 0 < ∑ s ∈ Ω, w s) :
    ∃ s ∈ Ω, 0 < w s ∧ f s ≤ (∑ t ∈ Ω, w t * f t) / ∑ t ∈ Ω, w t := by
  set μ := (∑ t ∈ Ω, w t * f t) / ∑ t ∈ Ω, w t
  by_contra h
  push Not at h
  have hlt : ∑ s ∈ Ω, w s * μ < ∑ s ∈ Ω, w s * f s := by
    obtain ⟨s₀, hs₀, hws₀⟩ : ∃ s₀ ∈ Ω, 0 < w s₀ := by
      by_contra h0
      push Not at h0
      have hzero : ∑ s ∈ Ω, w s = 0 :=
        Finset.sum_eq_zero fun s hs => le_antisymm (h0 s hs) (hw s hs)
      linarith
    refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s₀, hs₀, mul_lt_mul_of_pos_left (h s₀ hs₀ hws₀) hws₀⟩
    rcases (hw s hs).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · exact (mul_lt_mul_of_pos_left (h s hs hpos) hpos).le
  rw [← Finset.sum_mul] at hlt
  dsimp only [μ] at hlt
  rw [mul_div_cancel₀ _ hW.ne'] at hlt
  exact lt_irrefl _ hlt

/-- **Two-condition quadratic weighted pigeonhole**: for nonnegative `u, v : α → ℝ` on `Ω` with
`0 < ∑ s ∈ Ω, u s`, there exists `s ∈ Ω` satisfying both `(1/2) * (∑ u² / ∑ u) ≤ u s` and
`v s ≤ 2 * (∑ v / ∑ u²) * u s ^ 2`. -/
theorem weighted_pigeonhole_sq_pair {α : Type*} {Ω : Finset α} {u v : α → ℝ}
    (hu : ∀ s ∈ Ω, 0 ≤ u s) (hv : ∀ s ∈ Ω, 0 ≤ v s) (hS₁ : 0 < ∑ s ∈ Ω, u s) :
    ∃ s ∈ Ω, (1 / 2 : ℝ) * ((∑ t ∈ Ω, u t ^ 2) / ∑ t ∈ Ω, u t) ≤ u s ∧
      v s ≤ 2 * ((∑ t ∈ Ω, v t) / ∑ t ∈ Ω, u t ^ 2) * u s ^ 2 := by
  classical
  set S₁ := ∑ t ∈ Ω, u t
  set S₂ := ∑ t ∈ Ω, u t ^ 2
  set V := ∑ t ∈ Ω, v t
  let Ωp := Ω.filter fun s => 0 < u s
  have hzero (s : α) (hs : s ∈ Ω) (hnot : s ∉ Ωp) : u s = 0 :=
    le_antisymm (not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)) (hu s hs)
  have hsum_u : ∑ s ∈ Ωp, u s = S₁ := Finset.sum_subset (Finset.filter_subset _ _) hzero
  have hsum_u2 : ∑ s ∈ Ωp, u s ^ 2 = S₂ :=
    Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => by
      rw [hzero s hs hnot, zero_pow two_ne_zero]
  have hΩp_ne : Ωp.Nonempty := Finset.nonempty_of_ne_empty fun h => by
    rw [h, Finset.sum_empty] at hsum_u
    linarith
  have hS₂ : 0 < S₂ := by
    obtain ⟨s₀, hs₀⟩ := hΩp_ne
    rw [← hsum_u2]
    exact lt_of_lt_of_le (sq_pos_of_pos (Finset.mem_filter.mp hs₀).2)
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) hs₀)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun s hs => hv s hs
  have hsum_v : ∑ s ∈ Ωp, v s ≤ V :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ => hv s hs
  let c : ℝ := if 0 < V then S₂ / V else 0
  let X : α → ℝ := fun s => 2 * u s ^ 2 - (S₂ / S₁) * u s - c * v s
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    split_ifs <;> positivity
  have hsum_X : 0 ≤ ∑ s ∈ Ωp, X s := by
    simp only [X, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_u, hsum_u2]
    rw [div_mul_cancel₀ _ hS₁.ne']
    have hc_le : c * ∑ s ∈ Ωp, v s ≤ S₂ := by
      dsimp only [c]
      split_ifs with hVpos
      · have hle := mul_le_mul_of_nonneg_left hsum_v (div_nonneg hS₂.le hVpos.le)
        rwa [div_mul_cancel₀ _ hVpos.ne'] at hle
      · simpa only [zero_mul] using hS₂.le
    linarith
  obtain ⟨s, hs, hXs⟩ : ∃ s ∈ Ωp, 0 ≤ X s := by
    by_contra h
    push Not at h
    linarith [show ∑ s ∈ Ωp, X s < 0 by
      simpa only [Finset.sum_const_zero] using Finset.sum_lt_sum_of_nonempty hΩp_ne h]
  obtain ⟨hsΩ, hus⟩ := Finset.mem_filter.mp hs
  dsimp only [X] at hXs
  have hv_nn : 0 ≤ c * v s := mul_nonneg hc_nn (hv s hsΩ)
  have hu_ge : (1 / 2 : ℝ) * (S₂ / S₁) ≤ u s := by nlinarith
  have hv_le : v s ≤ 2 * (V / S₂) * u s ^ 2 := by
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · have hvs0 : v s = 0 := le_antisymm
        ((Finset.single_le_sum (fun t ht => hv t ht) hsΩ).trans hV0.symm.le) (hv s hsΩ)
      rw [hvs0, ← hV0, zero_div, mul_zero, zero_mul]
    · have h1 : (S₂ / V) * v s ≤ 2 * u s ^ 2 := by
        rw [show c = S₂ / V by simp [c, hVpos]] at hXs
        nlinarith [show (0 : ℝ) ≤ (S₂ / S₁) * u s by positivity]
      have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hVpos.le hS₂.le)
      have hcancel : (V / S₂) * ((S₂ / V) * v s) = v s := by field_simp
      linarith
  exact ⟨s, hsΩ, hu_ge, hv_le⟩

end WeightedPigeonhole

/-! ### Exact counting sifting lemma in arbitrary abelian groups (Kelley-Meka Lemma 4.2) -/

section CountingSifting

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Shifted intersection `A ∩ (A + s 0) ∩ ... ∩ (A + s (m - 1)) = {a ∈ A | ∀ i, a - s i ∈ A}`. -/
def siftedSet (A : Finset G) {m : ℕ} (s : Fin m → G) : Finset G :=
  A.filter fun a => ∀ i : Fin m, a - s i ∈ A

/-- Defining filter equation for `siftedSet`. -/
theorem siftedSet_eq_filter (A : Finset G) {m : ℕ} (s : Fin m → G) :
    siftedSet A s = A.filter fun a => ∀ i : Fin m, a - s i ∈ A := by
  rfl

/-- Membership characterization for `siftedSet`. -/
@[simp, scoped grind =]
theorem mem_siftedSet {A : Finset G} {m : ℕ} {s : Fin m → G} {a : G} :
    a ∈ siftedSet A s ↔ a ∈ A ∧ ∀ i : Fin m, a - s i ∈ A := by
  simp [siftedSet_eq_filter]

/-- `siftedSet A s` is always a subset of `A`. -/
theorem siftedSet_subset (A : Finset G) {m : ℕ} (s : Fin m → G) :
    siftedSet A s ⊆ A := fun _ ha => (mem_siftedSet.mp ha).1

/-- Exact first-moment identity for `siftedSet`: summing `|siftedSet A s|` over `(A - A)^m`
equals `|A| ^ (m + 1)`. -/
theorem sum_siftedSet_card (A : Finset G) (m : ℕ) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin m => A - A), (siftedSet A s).card = A.card ^ (m + 1) := by
  set Ω := Fintype.piFinset (fun _ : Fin m => A - A)
  have hswap : ∑ s ∈ Ω, (siftedSet A s).card =
      ∑ a ∈ A, (Ω.filter fun s => ∀ i : Fin m, a - s i ∈ A).card := by
    simp only [siftedSet_eq_filter, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber (a : G) (ha : a ∈ A) :
      (Ω.filter fun s => ∀ i : Fin m, a - s i ∈ A).card = A.card ^ m := by
    let e : (Fin m → G) → (Fin m → G) := fun s i => a - s i
    refine (Finset.card_bij (t := Fintype.piFinset fun _ : Fin m => A)
      (fun s _ => e s) ?_ ?_ ?_).trans ?_
    · intro s hs
      exact Fintype.mem_piFinset.mpr fun i => (Finset.mem_filter.mp hs).2 i
    · intro s₁ _ s₂ _ h
      funext i
      exact sub_right_injective (congrFun h i)
    · intro t ht
      refine ⟨fun i => a - t i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        fun i => ?_⟩, funext fun i => sub_sub_cancel a (t i)⟩
      · exact Finset.mem_sub.mpr ⟨a, ha, t i, Fintype.mem_piFinset.mp ht i, rfl⟩
      · rw [sub_sub_cancel]
        exact Fintype.mem_piFinset.mp ht i
    · rw [Fintype.card_piFinset_const]
  calc ∑ a ∈ A, (Ω.filter fun s => ∀ i : Fin m, a - s i ∈ A).card
      = ∑ _a ∈ A, A.card ^ m := Finset.sum_congr rfl hfiber
    _ = A.card ^ (m + 1) := by rw [Finset.sum_const, smul_eq_mul, pow_succ']

/-- Exact difference-representation moment identity (Kelley and Meka 2023, Lemma 4.2):
`∑ s ∈ (A - A)^m, diffRep (siftedSet A s) x = (diffRep A x) ^ (m + 1)`. -/
theorem sum_siftedSet_diffRep (A : Finset G) (m : ℕ) (x : G) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin m => A - A), diffRep (siftedSet A s) x =
      diffRep A x ^ (m + 1) := by
  set Ω := Fintype.piFinset (fun _ : Fin m => A - A)
  set P := (A ×ˢ A).filter fun p => p.1 - p.2 = x
  have hrep (s : Fin m → G) : diffRep (siftedSet A s) x =
      (P.filter fun p => ∀ i : Fin m, p.1 - s i ∈ A ∧ p.2 - s i ∈ A).card := by
    rw [diffRep_eq_card]
    congr 1
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_product, mem_siftedSet, forall_and]
    tauto
  have hswap : ∑ s ∈ Ω, diffRep (siftedSet A s) x =
      ∑ p ∈ P, (Ω.filter fun s => ∀ i : Fin m, p.1 - s i ∈ A ∧ p.2 - s i ∈ A).card := by
    simp_rw [hrep, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hfiber (p : G × G) (hp : p ∈ P) :
      (Ω.filter fun s => ∀ i : Fin m, p.1 - s i ∈ A ∧ p.2 - s i ∈ A).card = P.card ^ m := by
    obtain ⟨hpA, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpA
    refine (Finset.card_bij (t := Fintype.piFinset fun _ : Fin m => P)
      (fun s _ i => (p.1 - s i, p.2 - s i)) ?_ ?_ ?_).trans ?_
    · intro s hs
      have hsi := (Finset.mem_filter.mp hs).2
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr (hsi i), ?_⟩
      rw [sub_sub_sub_cancel_right, hpx]
    · intro s₁ _ s₂ _ h
      funext i
      exact sub_right_injective (congrArg Prod.fst (congrFun h i))
    · intro q hq
      have hq1 (i : Fin m) : p.1 - (p.2 - (q i).2) = (q i).1 := by
        have hqi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).2
        rw [← hpx] at hqi
        rw [eq_add_of_sub_eq hqi.symm]
        abel
      refine ⟨fun i => p.2 - (q i).2, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        fun i => ?_⟩, funext fun i => Prod.ext (hq1 i) (sub_sub_cancel p.2 (q i).2)⟩
      · have hqi := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)
        exact Finset.mem_sub.mpr ⟨p.2, hp2, (q i).2, (Finset.mem_product.mp hqi.1).2, rfl⟩
      · rw [hq1 i, sub_sub_cancel]
        exact Finset.mem_product.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq i)).1
    · rw [Fintype.card_piFinset_const]
  calc ∑ p ∈ P, (Ω.filter fun s => ∀ i : Fin m, p.1 - s i ∈ A ∧ p.2 - s i ∈ A).card
      = ∑ _p ∈ P, P.card ^ m := Finset.sum_congr rfl hfiber
    _ = diffRep A x ^ (m + 1) := by rw [Finset.sum_const, smul_eq_mul, pow_succ', diffRep_eq_card]

/-- **Exact counting sifting lemma** (Kelley and Meka 2023, Lemma 4.2 and Remark 4.3): for any
nonempty `A : Finset G`, `m : ℕ` (`k = m + 1`), and `f : G → ℝ` nonnegative on `A - A`, there
exists `s : Fin m → G` (with `s i ∈ A - A`) such that `A' = siftedSet A s` is nonempty,
`|A'| ≥ (1 / 2) * (∑ x ∈ A - A, R_A^-(x)^k) / |A|^k`, and the average of `f` over `A' - A'` is at
most twice the `(R_A^-)^k`-weighted average of `f` on `A - A`. -/
theorem kelley_meka_sifting_counting {A : Finset G} (hA : A.Nonempty) (m : ℕ)
    {f : G → ℝ} (hf : ∀ x ∈ A - A, 0 ≤ f x) :
    ∃ s : Fin m → G, (∀ i, s i ∈ A - A) ∧
      let A' := siftedSet A s
      A'.Nonempty ∧
      (1 / 2 : ℝ) * (∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1)) / (A.card : ℝ) ^ (m + 1) ≤
        (A'.card : ℝ) ∧
      (𝔼 a ∈ A', 𝔼 b ∈ A', f (a - b)) ≤
        2 * (∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1) * f x) /
          (∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1)) := by
  set Ω := Fintype.piFinset (fun _ : Fin m => A - A)
  let u : (Fin m → G) → ℝ := fun s => ((siftedSet A s).card : ℝ)
  let v : (Fin m → G) → ℝ := fun s => ∑ a ∈ siftedSet A s, ∑ b ∈ siftedSet A s, f (a - b)
  have hS₁ : ∑ s ∈ Ω, u s = (A.card : ℝ) ^ (m + 1) := by
    simp only [u]
    exact_mod_cast sum_siftedSet_card A m
  have hS₂ : ∑ s ∈ Ω, u s ^ 2 = ∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1) := by
    have hsq (s : Fin m → G) : u s ^ 2 = ∑ x ∈ A - A, (diffRep (siftedSet A s) x : ℝ) := by
      have hsub := Finset.sub_subset_sub (siftedSet_subset A s) (siftedSet_subset A s)
      rw [← Finset.sum_subset hsub fun x _ hx => by simp [diffRep_eq_zero_of_not_mem_sub hx]]
      simp only [u]
      exact_mod_cast (sum_diffRep_eq_card_sq (siftedSet A s)).symm
    simp_rw [hsq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by exact_mod_cast sum_siftedSet_diffRep A m x
  have hV : ∑ s ∈ Ω, v s = ∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1) * f x := by
    have hvs (s : Fin m → G) : v s = ∑ x ∈ A - A, (diffRep (siftedSet A s) x : ℝ) * f x := by
      have hsub := Finset.sub_subset_sub (siftedSet_subset A s) (siftedSet_subset A s)
      rw [← Finset.sum_subset hsub fun x _ hx => by simp [diffRep_eq_zero_of_not_mem_sub hx]]
      exact (sum_diffRep_mul_eq_double_sum (siftedSet A s) f).symm
    simp_rw [hvs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_siftedSet_diffRep A m x
  have hS₁_pos : 0 < ∑ s ∈ Ω, u s := by
    rw [hS₁]
    exact pow_pos (Nat.cast_pos.mpr hA.card_pos) _
  have hv_nn : ∀ s ∈ Ω, 0 ≤ v s := fun s _ =>
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      hf (a - b) (Finset.mem_sub.mpr ⟨a, siftedSet_subset A s ha, b, siftedSet_subset A s hb, rfl⟩)
  obtain ⟨s, hsΩ, hu_ge, hv_le⟩ := weighted_pigeonhole_sq_pair (u := u) (v := v)
    (fun _ _ => Nat.cast_nonneg _) hv_nn hS₁_pos
  rw [hS₁, hS₂] at hu_ge
  rw [hS₂, hV] at hv_le
  have hS₂_pos : 0 < ∑ x ∈ A - A, (diffRep A x : ℝ) ^ (m + 1) := by
    have ⟨a, ha⟩ := hA
    have h0 : (0 : G) ∈ A - A := Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩
    have hpos : 0 < (diffRep A 0 : ℝ) ^ (m + 1) := by
      rw [diffRep_zero]
      exact pow_pos (Nat.cast_pos.mpr hA.card_pos) _
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun x => (diffRep A x : ℝ) ^ (m + 1)) (fun _ _ => by positivity) h0)
  have hcard_pos : 0 < ((siftedSet A s).card : ℝ) := lt_of_lt_of_le (by positivity) hu_ge
  refine ⟨s, Fintype.mem_piFinset.mp hsΩ, Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos), ?_, ?_⟩
  · simpa only [mul_div_assoc] using hu_ge
  · have havg : (𝔼 a ∈ siftedSet A s, 𝔼 b ∈ siftedSet A s, f (a - b)) =
        v s / ((siftedSet A s).card : ℝ) ^ 2 := by
      simp only [v, Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul, sq]
      ring
    rw [havg, div_le_iff₀ (sq_pos_of_pos hcard_pos), mul_div_assoc]
    exact hv_le

end CountingSifting

/-! ### Exact `𝔽₂^ι` subspace correlation, spectral positivity, and heavy-pair sifting -/

section SubspaceSifting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative density `|A| / |W|` of a finite set `A` with respect to a `ZMod 2`-subspace `W`. -/
noncomputable def densSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) : ℝ :=
  (A.card : ℝ) / ((subspaceFinset W).card : ℝ)

/-- Defining equation for `densSubspace`. -/
theorem densSubspace_eq (W : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset (ι → ZMod 2)) :
    densSubspace W A = (A.card : ℝ) / ((subspaceFinset W).card : ℝ) := by
  rfl

/-- Subspace density is nonnegative. -/
theorem densSubspace_nonneg (W : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset (ι → ZMod 2)) :
    0 ≤ densSubspace W A := by
  rw [densSubspace_eq]
  positivity

/-- A subset of `W` has subspace density at most `1`. -/
theorem densSubspace_le_one {W : Submodule (ZMod 2) (ι → ZMod 2)} {A : Finset (ι → ZMod 2)}
    (hA : A ⊆ subspaceFinset W) : densSubspace W A ≤ 1 := by
  rw [densSubspace_eq, div_le_one (Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos)]
  exact_mod_cast Finset.card_le_card hA

/-- A nonempty set has positive subspace density. -/
theorem densSubspace_pos (W : Submodule (ZMod 2) (ι → ZMod 2)) {A : Finset (ι → ZMod 2)}
    (hA : A.Nonempty) : 0 < densSubspace W A := by
  rw [densSubspace_eq]
  exact div_pos (Nat.cast_pos.mpr hA.card_pos)
    (Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos)

/-- Normalized indicator `(densSubspace W A)⁻¹ * 1_A` on `ι → ZMod 2`. -/
noncomputable def normIndSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (x : ι → ZMod 2) : ℝ :=
  if x ∈ A then (densSubspace W A)⁻¹ else 0

/-- Defining equation for `normIndSubspace`. -/
@[simp, scoped grind =]
theorem normIndSubspace_apply (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (x : ι → ZMod 2) :
    normIndSubspace W A x = if x ∈ A then (densSubspace W A)⁻¹ else 0 := by
  rfl

/-- Balanced indicator `1_A - densSubspace W A` on `ι → ZMod 2`. -/
noncomputable def balIndSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (x : ι → ZMod 2) : ℝ :=
  (if x ∈ A then (1 : ℝ) else 0) - densSubspace W A

/-- Defining equation for `balIndSubspace`. -/
@[simp, scoped grind =]
theorem balIndSubspace_apply (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (x : ι → ZMod 2) :
    balIndSubspace W A x = (if x ∈ A then (1 : ℝ) else 0) - densSubspace W A := by
  rfl

/-- Subspace-normalized correlation `(f ∘_W g)(z) = 𝔼 u ∈ W, f (u + z) * g u`. -/
noncomputable def corrSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f g : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) : ℝ :=
  𝔼 u ∈ subspaceFinset W, f (u + z) * g u

/-- Defining equation for `corrSubspace`. -/
theorem corrSubspace_apply (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f g : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) :
    corrSubspace W f g z = 𝔼 u ∈ subspaceFinset W, f (u + z) * g u := by
  rfl

/-- Exact characteristic-2 subspace correlation identity: for `r, r' ∈ W`, shifting `u ↦ u + r'`
inside `W` gives `(g ∘_W g)(r + r') = 𝔼 y ∈ W, g (y + r) * g (y + r')` with zero boundary error.
-/
theorem corrSubspace_add_eq_expect (W : Submodule (ZMod 2) (ι → ZMod 2))
    (g : (ι → ZMod 2) → ℝ) {r r' : ι → ZMod 2} (hr' : r' ∈ W) :
    corrSubspace W g g (r + r') = 𝔼 y ∈ subspaceFinset W, g (y + r) * g (y + r') := by
  rw [corrSubspace_apply]
  have hchar2 (x : ι → ZMod 2) : x + r' + r' = x := by
    funext i
    have := CharTwo.add_self_eq_zero (r' i)
    simp only [Pi.add_apply, add_assoc, this, add_zero]
  refine Finset.expect_nbij' (· + r') (· + r')
    (fun y hy => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hy) hr'))
    (fun y hy => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp hy) hr'))
    (fun y _ => hchar2 y) (fun y _ => hchar2 y) fun y _ => ?_
  have h1 : y + (r + r') = y + r' + r := by abel
  rw [h1, hchar2 y]

/-- **Exact `𝔽₂^ι` subspace spectral positivity identity**: for any `R ⊆ W`, `g : (ι → ZMod 2) → ℝ`,
and `q : ℕ`, `𝔼_{r, r' ∈ R} (g ∘_W g)(r + r') ^ q = 𝔼_{y ∈ W^q} (𝔼_{r ∈ R} ∏ j, g (y j + r))²`.
-/
theorem corrSubspace_pow_avg_eq_sum_sq {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {R : Finset (ι → ZMod 2)} (hR : R ⊆ subspaceFinset W) (g : (ι → ZMod 2) → ℝ) (q : ℕ) :
    (𝔼 r ∈ R, 𝔼 r' ∈ R, (corrSubspace W g g (r + r')) ^ q) =
      𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
        (𝔼 r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
  have hexp (r : ι → ZMod 2) (r' : ι → ZMod 2) (hr' : r' ∈ R) :
      (corrSubspace W g g (r + r')) ^ q =
        𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
          (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) := by
    rw [corrSubspace_add_eq_expect W g (mem_subspaceFinset.mp (hR hr')),
      Finset.expect_eq_sum_div_card, div_pow, Finset.expect_eq_sum_div_card,
      Fintype.card_piFinset_const, Nat.cast_pow]
    congr 1
    rw [show (∑ y ∈ subspaceFinset W, g (y + r) * g (y + r')) ^ q =
        ∏ _j : Fin q, ∑ y ∈ subspaceFinset W, g (y + r) * g (y + r') by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib
  calc (𝔼 r ∈ R, 𝔼 r' ∈ R, (corrSubspace W g g (r + r')) ^ q)
      = 𝔼 r ∈ R, 𝔼 r' ∈ R, 𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
          (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) :=
        Finset.expect_congr rfl fun r _ => Finset.expect_congr rfl fun r' hr' => hexp r r' hr'
    _ = 𝔼 r ∈ R, 𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
          𝔼 r' ∈ R, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) :=
        Finset.expect_congr rfl fun _ _ => Finset.expect_comm _ _ _
    _ = 𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
          𝔼 r ∈ R, 𝔼 r' ∈ R, (∏ j : Fin q, g (y j + r)) * (∏ j : Fin q, g (y j + r')) :=
        Finset.expect_comm _ _ _
    _ = 𝔼 y ∈ Fintype.piFinset (fun _ : Fin q => subspaceFinset W),
          (𝔼 r ∈ R, ∏ j : Fin q, g (y j + r)) ^ 2 := by
        refine Finset.expect_congr rfl fun y _ => ?_
        simp_rw [← Finset.mul_expect, ← Finset.expect_mul, sq]

/-- **Exact `𝔽₂^ι` subspace spectral positivity**: for every `R ⊆ W`, `g`, and `q : ℕ` (odd or
even), `0 ≤ 𝔼_{r, r' ∈ R} (g ∘_W g)(r + r') ^ q`. -/
theorem corrSubspace_pow_avg_nonneg {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {R : Finset (ι → ZMod 2)} (hR : R ⊆ subspaceFinset W) (g : (ι → ZMod 2) → ℝ) (q : ℕ) :
    0 ≤ 𝔼 r ∈ R, 𝔼 r' ∈ R, (corrSubspace W g g (r + r')) ^ q := by
  rw [corrSubspace_pow_avg_eq_sum_sq hR g q]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

open scoped Classical in
/-- Heavy correlation set `{z ∈ W | θ < (normIndSubspace W A ∘_W normIndSubspace W A)(z)}`. -/
noncomputable def heavyCorrSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (θ : ℝ) : Finset (ι → ZMod 2) :=
  (subspaceFinset W).filter fun z =>
    θ < corrSubspace W (normIndSubspace W A) (normIndSubspace W A) z

/-- Defining filter equation for `heavyCorrSubspace`. -/
theorem heavyCorrSubspace_eq_filter (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (θ : ℝ)
    [DecidablePred fun z => θ < corrSubspace W (normIndSubspace W A) (normIndSubspace W A) z] :
    heavyCorrSubspace W A θ = (subspaceFinset W).filter fun z =>
      θ < corrSubspace W (normIndSubspace W A) (normIndSubspace W A) z := by
  ext z
  simp only [heavyCorrSubspace, Finset.mem_filter]

/-- Membership characterization for `heavyCorrSubspace`. -/
@[simp, scoped grind =]
theorem mem_heavyCorrSubspace {W : Submodule (ZMod 2) (ι → ZMod 2)} {A : Finset (ι → ZMod 2)}
    {θ : ℝ} {z : ι → ZMod 2} :
    z ∈ heavyCorrSubspace W A θ ↔
      z ∈ W ∧ θ < corrSubspace W (normIndSubspace W A) (normIndSubspace W A) z := by
  classical
  simp only [heavyCorrSubspace, Finset.mem_filter, mem_subspaceFinset]

/-- Scaled self-correlation of `normIndSubspace W A` equals the pair-intersection expectation over
`W`. -/
theorem densSubspace_sq_mul_corrSubspace_normInd {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : Finset (ι → ZMod 2)} {r r' : ι → ZMod 2} (hr' : r' ∈ W) :
    densSubspace W A ^ 2 *
        corrSubspace W (normIndSubspace W A) (normIndSubspace W A) (r + r') =
      𝔼 u ∈ subspaceFinset W, if u + r ∈ A ∧ u + r' ∈ A then (1 : ℝ) else 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp [densSubspace_eq]
  · have hα : densSubspace W A ≠ 0 := (densSubspace_pos W hA_ne).ne'
    rw [corrSubspace_add_eq_expect W _ hr', Finset.mul_expect]
    refine Finset.expect_congr rfl fun u _ => ?_
    simp only [normIndSubspace_apply]
    by_cases h1 : u + r ∈ A <;> by_cases h2 : u + r' ∈ A <;> simp [h1, h2]
    field_simp

/-- Exact weighted-pair sifting expectation on a subspace `W`: averaging over `y ∈ W^p` for
`S(y) = {r ∈ R | ∀ j, y j + r ∈ A}` gives `α^(2p) * 𝔼_{r, r' ∈ R} Ψ(r + r') * corr(r + r')^p`. -/
theorem sifting_subspace_weight_expect {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {A R : Finset (ι → ZMod 2)} (hR : R ⊆ subspaceFinset W)
    (p : ℕ) (Ψ : (ι → ZMod 2) → ℝ) :
    let S_of : (Fin p → ι → ZMod 2) → Finset (ι → ZMod 2) :=
      fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A
    𝔼 y ∈ Fintype.piFinset (fun _ : Fin p => subspaceFinset W),
        ((1 / (R.card : ℝ) ^ 2) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, Ψ (s + s')) =
      densSubspace W A ^ (2 * p) * 𝔼 r ∈ R, 𝔼 r' ∈ R,
        Ψ (r + r') * (corrSubspace W (normIndSubspace W A) (normIndSubspace W A) (r + r')) ^ p := by
  classical
  dsimp only
  set α := densSubspace W A
  set Y := Fintype.piFinset (fun _ : Fin p => subspaceFinset W)
  let S_of : (Fin p → ι → ZMod 2) → Finset (ι → ZMod 2) :=
    fun y => R.filter fun r => ∀ j : Fin p, y j + r ∈ A
  have hpair (r r' : ι → ZMod 2) (hr : r ∈ R) (hr' : r' ∈ R) :
      (𝔼 y ∈ Y, if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) =
        α ^ (2 * p) *
          (corrSubspace W (normIndSubspace W A) (normIndSubspace W A) (r + r')) ^ p := by
    rw [show α ^ (2 * p) = (α ^ 2) ^ p by rw [pow_mul], ← mul_pow,
      densSubspace_sq_mul_corrSubspace_normInd (mem_subspaceFinset.mp (hR hr')),
      Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, div_pow,
      show (Y.card : ℝ) = ((subspaceFinset W).card : ℝ) ^ p by
        simp only [Y, Fintype.card_piFinset_const, Nat.cast_pow]]
    congr 1
    rw [show (∑ u ∈ subspaceFinset W, if u + r ∈ A ∧ u + r' ∈ A then (1 : ℝ) else 0) ^ p =
        ∏ _j : Fin p, ∑ u ∈ subspaceFinset W, if u + r ∈ A ∧ u + r' ∈ A then (1 : ℝ) else 0 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_boole]
    simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_implies, hr, hr',
      true_and, forall_and]
  have hinner (y : Fin p → ι → ZMod 2) :
      ∑ s ∈ S_of y, ∑ s' ∈ S_of y, Ψ (s + s') =
        ∑ r ∈ R, ∑ r' ∈ R, (if r ∈ S_of y ∧ r' ∈ S_of y then (1 : ℝ) else 0) * Ψ (r + r') := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_product']
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨Finset.filter_subset _ _ h1, Finset.filter_subset _ _ h2⟩, h1, h2⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  rw [Finset.expect_congr rfl fun y _ => congrArg ((1 / (R.card : ℝ) ^ 2) * ·) (hinner y),
    ← Finset.mul_expect, Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm, ← Finset.expect_mul]
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => by
    rw [hpair r r' hr hr']]
  simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv, sq, mul_inv,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

/-- Named-field witness structure returned by `sifting_extract_dense_heavy_subspace`: a nonempty
subset `subset ⊆ R` with dense cardinality and more than `(1 - δ)` of its difference pairs landing
in `heavyCorrSubspace W A θ₁`. -/
structure HeavySubspaceSiftingResult (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A R : Finset (ι → ZMod 2)) (θ₁ θ₂ δ : ℝ) (p : ℕ) where
  /-- Extracted dense subset of `R`. -/
  subset : Finset (ι → ZMod 2)
  /-- Containment `subset ⊆ R`. -/
  subset_le : subset ⊆ R
  /-- Nonemptiness of `subset`. -/
  nonempty : subset.Nonempty
  /-- Squared relative density bound `(1 / 2) * (α² θ₂) ^ p < (|subset| / |R|)²`. -/
  density_sq_gt :
    (1 / 2 : ℝ) * (densSubspace W A ^ 2 * θ₂) ^ p < ((subset.card : ℝ) / (R.card : ℝ)) ^ 2
  /-- Fraction of pairs `(s, s') ∈ subset²` whose sum lies in `heavyCorrSubspace W A θ₁`. -/
  heavy_pair_avg_gt :
    1 - δ < 𝔼 s ∈ subset, 𝔼 s' ∈ subset,
      if s + s' ∈ heavyCorrSubspace W A θ₁ then (1 : ℝ) else 0

/-- Linear density consequence of `HeavySubspaceSiftingResult.density_sq_gt` when `1 ≤ θ₂`. -/
theorem HeavySubspaceSiftingResult.density_gt_of_one_le
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {A R : Finset (ι → ZMod 2)} {θ₁ θ₂ δ : ℝ} {p : ℕ}
    (res : HeavySubspaceSiftingResult W A R θ₁ θ₂ δ p) (hθ₂ : 1 ≤ θ₂) :
    (1 / 2 : ℝ) * densSubspace W A ^ p < (res.subset.card : ℝ) / (R.card : ℝ) := by
  have hα := densSubspace_nonneg W A
  have hlb : ((1 / 2 : ℝ) * densSubspace W A ^ p) ^ 2 ≤
      (1 / 2 : ℝ) * (densSubspace W A ^ 2 * θ₂) ^ p := by
    rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, mul_pow]
    have h1 : (1 : ℝ) ≤ θ₂ ^ p := one_le_pow₀ hθ₂
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    nlinarith [pow_nonneg (sq_nonneg (densSubspace W A)) p]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_le_of_lt hlb res.density_sq_gt)

/-- Self-correlation of `normIndSubspace W A` is everywhere nonnegative. -/
theorem corrSubspace_normIndSubspace_nonneg (W : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (z : ι → ZMod 2) :
    0 ≤ corrSubspace W (normIndSubspace W A) (normIndSubspace W A) z := by
  have hα := densSubspace_nonneg W A
  exact Finset.expect_nonneg fun _ _ => mul_nonneg
    (by simp only [normIndSubspace_apply]; split_ifs <;> positivity)
    (by simp only [normIndSubspace_apply]; split_ifs <;> positivity)

/-- **Exact-subspace heavy-pair sifting extraction**: from a `p`-th correlation moment lower bound
`θ₂ ^ p ≤ 𝔼_{r, r' ∈ R} (normIndSubspace W A ∘_W normIndSubspace W A)(r + r') ^ p` with
`2 * θ₁ ^ p < δ * θ₂ ^ p`, extracts a nonempty `HeavySubspaceSiftingResult W A R θ₁ θ₂ δ p`. -/
theorem sifting_extract_dense_heavy_subspace {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {A R : Finset (ι → ZMod 2)} (hA_ne : A.Nonempty) (hR : R ⊆ subspaceFinset W)
    {θ₁ θ₂ δ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂) {p : ℕ}
    (hgap : 2 * θ₁ ^ p < δ * θ₂ ^ p)
    (hLp : θ₂ ^ p ≤ 𝔼 r ∈ R, 𝔼 r' ∈ R,
      (corrSubspace W (normIndSubspace W A) (normIndSubspace W A) (r + r')) ^ p) :
    Nonempty (HeavySubspaceSiftingResult W A R θ₁ θ₂ δ p) := by
  classical
  set α := densSubspace W A
  set Y := Fintype.piFinset (fun _ : Fin p => subspaceFinset W)
  set H := heavyCorrSubspace W A θ₁
  set c := corrSubspace W (normIndSubspace W A) (normIndSubspace W A)
  let S_of (y : Fin p → ι → ZMod 2) := R.filter fun r => ∀ j : Fin p, y j + r ∈ A
  let Ψ (z : ι → ZMod 2) : ℝ := (if z ∈ H then (1 : ℝ) else 0) - (1 - δ)
  have hα_pos : 0 < α := densSubspace_pos W hA_ne
  have hR_ne : R.Nonempty := Finset.nonempty_of_ne_empty fun hR0 => by
    rw [hR0, Finset.expect_empty] at hLp
    linarith [pow_pos hθ₂ p]
  have hδ : 0 < δ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hgap) (pow_pos hθ₂ p).le
  have hE : (1 / 2 : ℝ) * δ * (α ^ (2 * p) * θ₂ ^ p) <
      𝔼 y ∈ Y, (1 / (R.card : ℝ) ^ 2) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, Ψ (s + s') := by
    rw [sifting_subspace_weight_expect hR p Ψ]
    have hpt (r r' : ι → ZMod 2) (hr : r ∈ R) (hr' : r' ∈ R) :
        δ * c (r + r') ^ p - θ₁ ^ p ≤ Ψ (r + r') * c (r + r') ^ p := by
      dsimp only [Ψ]
      split_ifs with hm
      · linarith [pow_nonneg hθ₁ p]
      · have := pow_le_pow_left₀ (corrSubspace_normIndSubspace_nonneg W A _) (not_lt.mp fun h =>
          hm (mem_heavyCorrSubspace.mpr
            ⟨W.add_mem (mem_subspaceFinset.mp (hR hr)) (mem_subspaceFinset.mp (hR hr')), h⟩)) p
        linarith
    have havg : δ * θ₂ ^ p - θ₁ ^ p ≤ 𝔼 r ∈ R, 𝔼 r' ∈ R, Ψ (r + r') * c (r + r') ^ p := by
      refine le_trans ?_ (Finset.expect_le_expect fun r hr =>
        Finset.expect_le_expect fun r' hr' => hpt r r' hr hr')
      simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_const hR_ne]
      linarith [mul_le_mul_of_nonneg_left hLp hδ.le]
    nlinarith [pow_pos hα_pos (2 * p)]
  obtain ⟨y₀, _, hXy₀⟩ : ∃ y ∈ Y, (1 / 2 : ℝ) * δ * (α ^ (2 * p) * θ₂ ^ p) <
      (1 / (R.card : ℝ) ^ 2) * ∑ s ∈ S_of y, ∑ s' ∈ S_of y, Ψ (s + s') := by
    by_contra h
    push Not at h
    linarith [Finset.expect_le (Fintype.piFinset_nonempty.mpr fun _ => subspaceFinset_nonempty W) h]
  set S := S_of y₀
  have hdens_sq : (1 / 2 : ℝ) * (α ^ 2 * θ₂) ^ p < ((S.card : ℝ) / (R.card : ℝ)) ^ 2 := by
    have hsum_le : ∑ s ∈ S, ∑ s' ∈ S, Ψ (s + s') ≤ (S.card : ℝ) * ((S.card : ℝ) * δ) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := S) fun s _ =>
        Finset.sum_le_sum (s := S) fun s' _ => show Ψ (s + s') ≤ δ by grind
    have hbd := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (R.card : ℝ) ^ 2)
    refine lt_of_mul_lt_mul_left ?_ hδ.le
    rw [div_pow, mul_pow, ← pow_mul]
    linarith [show (1 / (R.card : ℝ) ^ 2) * ((S.card : ℝ) * ((S.card : ℝ) * δ)) =
      δ * ((S.card : ℝ) ^ 2 / (R.card : ℝ) ^ 2) by ring]
  have hS_ne : S.Nonempty := Finset.nonempty_of_ne_empty fun h0 => by
    simp only [h0, Finset.card_empty, Nat.cast_zero, zero_div, zero_pow two_ne_zero] at hdens_sq
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) * (α ^ 2 * θ₂) ^ p by positivity]
  have hheavy : 1 - δ < 𝔼 s ∈ S, 𝔼 s' ∈ S, if s + s' ∈ H then (1 : ℝ) else 0 := by
    have hpos : 0 < 𝔼 s ∈ S, 𝔼 s' ∈ S, Ψ (s + s') := by
      have hsum_pos := pos_of_mul_pos_right (lt_trans (by positivity) hXy₀) (by positivity)
      have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
      simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
      positivity
    simp only [Ψ, Finset.expect_sub_distrib, Finset.expect_const hS_ne] at hpos
    linarith
  exact ⟨⟨S, Finset.filter_subset _ _, hS_ne, hdens_sq, hheavy⟩⟩

end SubspaceSifting

/-! ### Chang-driven `𝔽₂^ι` subspace density increment -/

section SubspaceDensityIncrement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Subspace-restricted real Fourier coefficient `f̂_W(r) = 𝔼 x ∈ W, f x * (-1) ^ (r ⬝ᵥ x)`. -/
noncomputable def fourierCoeffSubspace (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) : ℝ :=
  𝔼 x ∈ subspaceFinset W, f x * zmod2Char r x

/-- Defining equation for `fourierCoeffSubspace`. -/
theorem fourierCoeffSubspace_apply (W : Submodule (ZMod 2) (ι → ZMod 2))
    (f : (ι → ZMod 2) → ℝ) (r : ι → ZMod 2) :
    fourierCoeffSubspace W f r = 𝔼 x ∈ subspaceFinset W, f x * zmod2Char r x := by
  rfl

/-- **Subspace Parseval identity** on `W ≤ ι → ZMod 2`:
`|Wᗮ|⁻¹ * ∑ r, f̂_W(r)² = 𝔼 x ∈ W, f x ^ 2`. -/
theorem subspace_parseval (W : Submodule (ZMod 2) (ι → ZMod 2)) (f : (ι → ZMod 2) → ℝ) :
    ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r ^ 2 =
      𝔼 x ∈ subspaceFinset W, f x ^ 2 := by
  classical
  let g : (ι → ZMod 2) → ℝ := fun x => if x ∈ W then f x else 0
  have hfc (r : ι → ZMod 2) :
      fourierCoeffZMod2 g r =
        (((subspaceFinset W).card : ℝ) / (2 : ℝ) ^ Fintype.card ι) *
          fourierCoeffSubspace W f r := by
    rw [fourierCoeffZMod2_apply, fourierCoeffSubspace_apply, Fintype.expect_eq_sum_div_card,
      Finset.expect_eq_sum_div_card, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    have hsum : ∑ x : ι → ZMod 2, g x * zmod2Char r x =
        ∑ x ∈ subspaceFinset W, f x * zmod2Char r x := by
      simp [g, subspaceFinset_eq_filter, Finset.sum_filter]
    have hWpos : (0 : ℝ) < ((subspaceFinset W).card : ℝ) :=
      Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos
    rw [hsum]
    field_simp
  have hEsq : 𝔼 x : ι → ZMod 2, g x ^ 2 =
      (((subspaceFinset W).card : ℝ) / (2 : ℝ) ^ Fintype.card ι) *
        𝔼 x ∈ subspaceFinset W, f x ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_fun,
      ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    have hsum : ∑ x : ι → ZMod 2, g x ^ 2 = ∑ x ∈ subspaceFinset W, f x ^ 2 := by
      simp [g, subspaceFinset_eq_filter, Finset.sum_filter]
    have hWpos : (0 : ℝ) < ((subspaceFinset W).card : ℝ) :=
      Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos
    rw [hsum]
    field_simp
  have hcard : ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ) *
      ((subspaceFinset W).card : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [card_subspaceFinset, card_subspaceFinset, ← Nat.cast_mul, ← pow_add,
      Cslib.BitString.finrank_orthogonal_add_finrank, Nat.cast_pow, Nat.cast_ofNat]
  have hp := expect_sq_eq_sum_fourierCoeffZMod2_sq g
  rw [hEsq] at hp
  simp_rw [hfc, mul_pow, ← Finset.mul_sum] at hp
  have hWpos : (0 : ℝ) < ((subspaceFinset W).card : ℝ) :=
    Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos
  have hOpos : (0 : ℝ) < ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ) :=
    Nat.cast_pos.mpr (subspaceFinset_nonempty _).card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  have hratio : ((subspaceFinset W).card : ℝ) / (2 : ℝ) ^ Fintype.card ι =
      ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ := by
    rw [div_eq_iff h2pos.ne', ← hcard]
    field_simp
  rw [hratio] at hp
  have hmul : ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
      (𝔼 x ∈ subspaceFinset W, f x ^ 2) =
      ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
      (((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r : ι → ZMod 2, fourierCoeffSubspace W f r ^ 2) := by
    rw [hp, sq, mul_assoc]
  exact (mul_left_cancel₀ (inv_ne_zero hOpos.ne') hmul).symm

/-- **Coset-average `L²` energy identity**: for any sub-subspace `W' ≤ W` and any `f`,
`𝔼 a ∈ W, (𝔼 v ∈ W', f (a + v))² = |Wᗮ|⁻¹ * ∑ r ∈ W'ᗮ, f̂_W(r)²`. -/
theorem expect_coset_avg_sq_eq_sum_fourierCoeffSubspace
    {W W' : Submodule (ZMod 2) (ι → ZMod 2)} (hle : W' ≤ W) (f : (ι → ZMod 2) → ℝ) :
    𝔼 a ∈ subspaceFinset W, (𝔼 v ∈ subspaceFinset W', f (a + v)) ^ 2 =
      ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
        ∑ r ∈ subspaceFinset (Cslib.BitString.orthogonal W'), fourierCoeffSubspace W f r ^ 2 := by
  classical
  let h : (ι → ZMod 2) → ℝ := fun a => 𝔼 v ∈ subspaceFinset W', f (a + v)
  have hfc (r : ι → ZMod 2) :
      fourierCoeffSubspace W h r =
        if r ∈ Cslib.BitString.orthogonal W' then fourierCoeffSubspace W f r else 0 := by
    rw [fourierCoeffSubspace_apply]
    simp_rw [h, Finset.expect_mul]
    rw [Finset.expect_comm]
    have hshift (v : ι → ZMod 2) (hv : v ∈ subspaceFinset W') :
        𝔼 a ∈ subspaceFinset W, f (a + v) * zmod2Char r a =
          zmod2Char r v * fourierCoeffSubspace W f r := by
      have hvW : v ∈ W := hle (mem_subspaceFinset.mp hv)
      have hchar2 (a : ι → ZMod 2) : a + v + v = a := by
        funext i
        have := CharTwo.add_self_eq_zero (v i)
        simp only [Pi.add_apply, add_assoc, this, add_zero]
      rw [fourierCoeffSubspace_apply, Finset.mul_expect]
      refine Finset.expect_nbij' (· + v) (· + v) ?_ ?_ (fun a _ => hchar2 a)
        (fun a _ => hchar2 a) fun a _ => ?_
      · exact fun a ha => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp ha) hvW)
      · exact fun a ha => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp ha) hvW)
      · rw [zmod2Char_add_right]
        have hsq := zmod2Char_mul_self r v
        calc f (a + v) * zmod2Char r a
            = f (a + v) * (zmod2Char r a * (zmod2Char r v * zmod2Char r v)) := by rw [hsq, mul_one]
          _ = zmod2Char r v * (f (a + v) * (zmod2Char r a * zmod2Char r v)) := by ring
    rw [Finset.expect_congr rfl hshift, ← Finset.expect_mul, expect_zmod2Char_subspace]
    split_ifs <;> simp
  rw [← subspace_parseval W h]
  congr 1
  simp_rw [hfc, ite_pow, zero_pow two_ne_zero]
  rw [subspaceFinset_eq_filter, Finset.sum_filter]

/-- **Relative codimension Chang bound inside a subspace `W`**: for nonempty `T ⊆ W` of relative
density `τ = |T| / |W|` and `η > 0`, the sub-subspace
`W' = W ⊓ (span(largeSpecZMod2 T η))ᗮ` has relative codimension at most `2 ln(1 / τ) / η²`.
-/
theorem chang_subspace_rel_codim_le {W : Submodule (ZMod 2) (ι → ZMod 2)}
    {T : Finset (ι → ZMod 2)} (hT : T ⊆ subspaceFinset W) (hT_ne : T.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    let W' := W ⊓ Cslib.BitString.orthogonal
      (Submodule.span (ZMod 2) (largeSpecZMod2 T η : Set (ι → ZMod 2)))
    ((Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' : ℕ) : ℝ) ≤
      2 * Real.log (densSubspace W T)⁻¹ / η ^ 2 := by
  classical
  dsimp only
  set m := Module.finrank (ZMod 2) W
  set L := Submodule.span (ZMod 2) (largeSpecZMod2 T η : Set (ι → ZMod 2))
  let b : Module.Basis (Fin m) (ZMod 2) W := Module.finBasis (ZMod 2) W
  let ιW : (Fin m → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) :=
    W.subtype.comp b.equivFun.symm.toLinearMap
  have hιW_inj : Function.Injective ιW :=
    Subtype.val_injective.comp b.equivFun.symm.injective
  have hιW_mem (u : Fin m → ZMod 2) : ιW u ∈ W := (b.equivFun.symm u).property
  let π (r : ι → ZMod 2) (j : Fin m) : ZMod 2 := r ⬝ᵥ (b j).val
  have hadj (r : ι → ZMod 2) (u : Fin m → ZMod 2) : π r ⬝ᵥ u = r ⬝ᵥ ιW u := by
    have hcomb : ιW u = ∑ j : Fin m, u j • (b j).val := by
      change (b.equivFun.symm u).val = _
      rw [b.equivFun_symm_apply, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hcomb, dotProduct_sum, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp only [π, dotProduct_smul, smul_eq_mul, mul_comm]
  let T₀ : Finset (Fin m → ZMod 2) := Finset.univ.filter fun u => ιW u ∈ T
  have hT₀_img : T₀.image ιW = T := by
    ext x
    simp only [T₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx => ?_⟩
    refine ⟨b.equivFun ⟨x, mem_subspaceFinset.mp (hT hx)⟩, ?_, ?_⟩ <;>
      simp only [ιW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype, hx]
  have hT₀_card : T₀.card = T.card := by
    rw [← hT₀_img, Finset.card_image_of_injective _ hιW_inj]
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (hT₀_card ▸ hT_ne.card_pos)
  have hspec_map (r : ι → ZMod 2) (hr : r ∈ largeSpecZMod2 T η) :
      π r ∈ largeSpecZMod2 T₀ η := by
    rw [mem_largeSpecZMod2] at hr
    rw [mem_largeSpecZMod2, hT₀_card]
    refine ⟨hT₀_ne, hr.2.trans_eq (congrArg abs ?_)⟩
    rw [← hT₀_img, Finset.sum_image (fun _ _ _ _ h => hιW_inj h)]
    exact Finset.sum_congr rfl fun u _ => by rw [zmod2Char_apply, zmod2Char_apply, hadj]
  set L₀ := Submodule.span (ZMod 2) (largeSpecZMod2 T₀ η : Set (Fin m → ZMod 2))
  have hmap_le : (Cslib.BitString.orthogonal L₀).map ιW ≤ W ⊓ Cslib.BitString.orthogonal L := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hιW_mem u, mem_orthogonal_span_finset.mpr fun r hr => ?_⟩
    rw [← hadj r u]
    exact mem_orthogonal_span_finset.mp hu (π r) (hspec_map r hr)
  have hfin_ge : Module.finrank (ZMod 2) (Cslib.BitString.orthogonal L₀) ≤
      Module.finrank (ZMod 2) ↥(W ⊓ Cslib.BitString.orthogonal L) := by
    rw [(Submodule.equivMapOfInjective ιW hιW_inj (Cslib.BitString.orthogonal L₀)).finrank_eq]
    exact Submodule.finrank_mono hmap_le
  have horth₀ := Cslib.BitString.finrank_orthogonal_add_finrank L₀
  rw [Fintype.card_fin] at horth₀
  have hcodim_nat : m - Module.finrank (ZMod 2) ↥(W ⊓ Cslib.BitString.orthogonal L) ≤
      Module.finrank (ZMod 2) L₀ := by omega
  have hchang := chang_finrank_span_largeSpec_le hT₀_ne hη
  rw [Fintype.card_fin, hT₀_card, show (T.card : ℝ) / (2 : ℝ) ^ m = densSubspace W T by
    rw [densSubspace_eq, card_subspaceFinset, Nat.cast_pow, Nat.cast_ofNat]] at hchang
  exact (Nat.cast_le.mpr hcodim_nat).trans hchang

/-- Translated-slice density of `A` on a subspace `W'` equals the expectation of `1_A(a + v)` over
`v ∈ W'`. -/
theorem densSubspace_vadd_inter_eq_expect (W' : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Finset (ι → ZMod 2)) (a : ι → ZMod 2) :
    densSubspace W' ((a +ᵥ A) ∩ subspaceFinset W') =
      𝔼 v ∈ subspaceFinset W', if a + v ∈ A then (1 : ℝ) else 0 := by
  classical
  rw [densSubspace_eq, Finset.expect_eq_sum_div_card, Finset.sum_boole]
  congr 1
  norm_cast
  congr 1
  ext v
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_vadd_finset]
  have hchar (x : ι → ZMod 2) : a + (a + x) = x := by
    funext i
    have := CharTwo.add_self_eq_zero (a i)
    simp only [Pi.add_apply, ← add_assoc, this, zero_add]
  refine ⟨?_, fun ⟨hv, hav⟩ => ⟨⟨a + v, hav, by simpa [vadd_eq_add] using hchar v⟩, hv⟩⟩
  rintro ⟨⟨u, hu, rfl⟩, hv⟩
  exact ⟨hv, by simpa only [vadd_eq_add, hchar u] using hu⟩

/-- Averaging the translated-slice density of `A ⊆ W` on `W' ≤ W` over `a ∈ W` recovers
`densSubspace W A`. -/
theorem expect_densSubspace_vadd_inter {W W' : Submodule (ZMod 2) (ι → ZMod 2)}
    (hle : W' ≤ W) {A : Finset (ι → ZMod 2)} (hA : A ⊆ subspaceFinset W) :
    𝔼 a ∈ subspaceFinset W, densSubspace W' ((a +ᵥ A) ∩ subspaceFinset W') =
      densSubspace W A := by
  classical
  simp_rw [densSubspace_vadd_inter_eq_expect]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl fun v hv => ?_).trans
    (Finset.expect_const (subspaceFinset_nonempty W') _)
  have hvW : v ∈ W := hle (mem_subspaceFinset.mp hv)
  have hchar2 (a : ι → ZMod 2) : a + v + v = a := by
    funext i
    have := CharTwo.add_self_eq_zero (v i)
    simp only [Pi.add_apply, add_assoc, this, add_zero]
  have htr : (𝔼 a ∈ subspaceFinset W, if a + v ∈ A then (1 : ℝ) else 0) =
      𝔼 a ∈ subspaceFinset W, if a ∈ A then (1 : ℝ) else 0 :=
    Finset.expect_nbij' (· + v) (· + v)
      (fun a ha => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp ha) hvW))
      (fun a ha => mem_subspaceFinset.mpr (W.add_mem (mem_subspaceFinset.mp ha) hvW))
      (fun a _ => hchar2 a) (fun a _ => hchar2 a) (fun _ _ => rfl)
  rw [htr, Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hA, densSubspace_eq]

/-- **Chang-driven `𝔽₂^ι` subspace density increment**: if `A, T ⊆ W` are nonempty and the
balanced indicator `balIndSubspace W A` puts Fourier `L²` mass at least `M` onto
`largeSpecZMod2 T η`, then `W' = W ⊓ (span(largeSpecZMod2 T η))ᗮ` satisfies
`codim_W(W') ≤ 2 ln(1 / τ) / η²` and some translate `a ∈ W` gives density at
least `densSubspace W A + M / densSubspace W A` on `W'`. -/
theorem subspace_density_increment_of_large_fourier_mass
    {W : Submodule (ZMod 2) (ι → ZMod 2)} {A T : Finset (ι → ZMod 2)}
    (hA : A ⊆ subspaceFinset W) (hA_ne : A.Nonempty)
    (hT : T ⊆ subspaceFinset W) (hT_ne : T.Nonempty) {η M : ℝ} (hη : 0 < η)
    (hmass : M ≤ ((subspaceFinset (Cslib.BitString.orthogonal W)).card : ℝ)⁻¹ *
      ∑ r ∈ largeSpecZMod2 T η, fourierCoeffSubspace W (balIndSubspace W A) r ^ 2) :
    let W' := W ⊓ Cslib.BitString.orthogonal
      (Submodule.span (ZMod 2) (largeSpecZMod2 T η : Set (ι → ZMod 2)))
    W' ≤ W ∧
      ((Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' : ℕ) : ℝ) ≤
        2 * Real.log (densSubspace W T)⁻¹ / η ^ 2 ∧
      ∃ a ∈ W, densSubspace W A + M / densSubspace W A ≤
        densSubspace W' ((a +ᵥ A) ∩ subspaceFinset W') := by
  classical
  dsimp only
  set W' := W ⊓ Cslib.BitString.orthogonal
    (Submodule.span (ZMod 2) (largeSpecZMod2 T η : Set (ι → ZMod 2)))
  set α := densSubspace W A
  let d (a : ι → ZMod 2) : ℝ := densSubspace W' ((a +ᵥ A) ∩ subspaceFinset W')
  have hα_pos : 0 < α := densSubspace_pos W hA_ne
  have hle : W' ≤ W := inf_le_left
  have hcodim : ((Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' : ℕ) : ℝ) ≤
      2 * Real.log (densSubspace W T)⁻¹ / η ^ 2 :=
    chang_subspace_rel_codim_le hT hT_ne hη
  have hspec_orth : largeSpecZMod2 T η ⊆ subspaceFinset (Cslib.BitString.orthogonal W') := by
    intro r hr
    refine mem_subspaceFinset.mpr (Cslib.BitString.mem_orthogonal.mpr fun x hx => ?_)
    rw [dotProduct_comm]
    exact mem_orthogonal_span_finset.mp hx.2 r hr
  have hvar : M ≤ 𝔼 a ∈ subspaceFinset W, (d a - α) ^ 2 := by
    have hpt (a : ι → ZMod 2) : 𝔼 v ∈ subspaceFinset W', balIndSubspace W A (a + v) = d a - α := by
      simp only [balIndSubspace_apply, Finset.expect_sub_distrib,
        Finset.expect_const (subspaceFinset_nonempty W'), ← densSubspace_vadd_inter_eq_expect, d, α]
    simp_rw [← hpt]
    rw [expect_coset_avg_sq_eq_sum_fourierCoeffSubspace hle]
    exact hmass.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hspec_orth fun _ _ _ => sq_nonneg _)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hd_mean : 𝔼 a ∈ subspaceFinset W, d a = α := expect_densSubspace_vadd_inter hle hA
  have hdsq : α ^ 2 + M ≤ 𝔼 a ∈ subspaceFinset W, d a ^ 2 := by
    have hident : 𝔼 a ∈ subspaceFinset W, (d a - α) ^ 2 =
        (𝔼 a ∈ subspaceFinset W, d a ^ 2) - α ^ 2 := by
      have hexp (a : ι → ZMod 2) : (d a - α) ^ 2 = d a ^ 2 - 2 * α * d a + α ^ 2 := by ring
      simp_rw [hexp, Finset.expect_add_distrib, Finset.expect_sub_distrib,
        ← Finset.mul_expect, Finset.expect_const (subspaceFinset_nonempty W), hd_mean]
      ring
    linarith [hvar, hident]
  refine ⟨hle, hcodim, ?_⟩
  have hWpos : (0 : ℝ) < ((subspaceFinset W).card : ℝ) :=
    Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos
  have hsum_d : ∑ x ∈ subspaceFinset W, d x = α * ((subspaceFinset W).card : ℝ) := by
    rw [Finset.expect_eq_sum_div_card] at hd_mean
    exact (div_eq_iff hWpos.ne').mp hd_mean
  obtain ⟨a, ha, _, hle_neg⟩ := weighted_pigeonhole_le (Ω := subspaceFinset W) (w := d)
    (f := fun x => -d x) (fun _ _ => densSubspace_nonneg W' _) (by rw [hsum_d]; positivity)
  refine ⟨a, mem_subspaceFinset.mp ha, ?_⟩
  have hsum_neg : ∑ x ∈ subspaceFinset W, d x * (-d x) = -(∑ x ∈ subspaceFinset W, d x ^ 2) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← sq]
  rw [hsum_neg, hsum_d, neg_div, neg_le_neg_iff] at hle_neg
  have hsum_sq : (α + M / α) * (α * ((subspaceFinset W).card : ℝ)) ≤
      ∑ x ∈ subspaceFinset W, d x ^ 2 := by
    rw [Finset.expect_eq_sum_div_card, le_div_iff₀ hWpos] at hdsq
    have hmul : (α + M / α) * (α * ((subspaceFinset W).card : ℝ)) =
        (α ^ 2 + M) * ((subspaceFinset W).card : ℝ) := by field_simp
    linarith
  exact ((le_div_iff₀ (by positivity)).mpr hsum_sq).trans hle_neg

end SubspaceDensityIncrement

/-! ### Abstract reusable iterative subspace density-increment driver -/

section IterativeDriver

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Named-field result structure for iterative subspace density increment over `ι → ZMod 2`. -/
structure SubspaceDensityIncrementResult (W₀ : Submodule (ZMod 2) (ι → ZMod 2))
    (Inv P : Submodule (ZMod 2) (ι → ZMod 2) → Finset (ι → ZMod 2) → Prop)
    (α₀ δ : ℝ) (D : ℕ) where
  /-- Terminal subspace `subspace ≤ W₀`. -/
  subspace : Submodule (ZMod 2) (ι → ZMod 2)
  /-- Terminal subset `subset ⊆ subspaceFinset subspace`. -/
  subset : Finset (ι → ZMod 2)
  /-- Number of density-increment iterations taken before `P` held. -/
  steps : ℕ
  /-- Subspace containment `subspace ≤ W₀`. -/
  subspace_le : subspace ≤ W₀
  /-- Carrier containment `subset ⊆ subspaceFinset subspace`. -/
  subset_sub : subset ⊆ subspaceFinset subspace
  /-- Preserved caller invariant (e.g., translated-slice lineage from `A₀`). -/
  inv : Inv subspace subset
  /-- Target property attained at termination. -/
  prop : P subspace subset
  /-- Exponential density growth `(1 + δ) ^ steps * α₀ ≤ densSubspace subspace subset`. -/
  density_ge : (1 + δ) ^ steps * α₀ ≤ densSubspace subspace subset
  /-- Natural-number relative codimension bound `finrank W₀ - finrank subspace ≤ steps * D`. -/
  codim_le : Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) subspace ≤ steps * D
  /-- Logarithmic iteration bound `steps ≤ ln(1 / α₀) / ln(1 + δ)`. -/
  steps_le : (steps : ℝ) ≤ Real.log α₀⁻¹ / Real.log (1 + δ)

/-- Real-valued relative codimension bound derived from `SubspaceDensityIncrementResult`. -/
theorem SubspaceDensityIncrementResult.codim_real_le
    {W₀ : Submodule (ZMod 2) (ι → ZMod 2)}
    {Inv P : Submodule (ZMod 2) (ι → ZMod 2) → Finset (ι → ZMod 2) → Prop}
    {α₀ δ : ℝ} {D : ℕ} (r : SubspaceDensityIncrementResult W₀ Inv P α₀ δ D) :
    ((Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) r.subspace : ℕ) : ℝ) ≤
      (Real.log α₀⁻¹ / Real.log (1 + δ)) * (D : ℝ) := by
  have h1 : ((Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) r.subspace : ℕ) : ℝ) ≤
      (r.steps : ℝ) * (D : ℝ) := by exact_mod_cast r.codim_le
  exact h1.trans (mul_le_mul_of_nonneg_right r.steps_le (Nat.cast_nonneg D))

/-- **Abstract reusable iterative subspace density-increment driver**: starting from nonempty
`A₀ ⊆ W₀` satisfying `Inv W₀ A₀`, if every failure of `P W A` yields a sub-subspace `W' ≤ W` of
relative codimension at most `D` and subset `A' ⊆ W'` preserving `Inv` with density multiplied by
at least `(1 + δ)` (`δ > 0`), then `P W A` holds after at most `⌊ln(1 / α₀) / ln(1 + δ)⌋` steps.
-/
theorem exists_subspace_density_increment_or_property
    {W₀ : Submodule (ZMod 2) (ι → ZMod 2)} {A₀ : Finset (ι → ZMod 2)}
    (Inv P : Submodule (ZMod 2) (ι → ZMod 2) → Finset (ι → ZMod 2) → Prop)
    {δ : ℝ} (hδ : 0 < δ) (D : ℕ)
    (hA₀_sub : A₀ ⊆ subspaceFinset W₀) (hA₀_ne : A₀.Nonempty) (hInv₀ : Inv W₀ A₀)
    (hstep : ∀ W A, W ≤ W₀ → A ⊆ subspaceFinset W → Inv W A →
      densSubspace W₀ A₀ ≤ densSubspace W A → ¬ P W A →
      ∃ W' A', W' ≤ W ∧ A' ⊆ subspaceFinset W' ∧ Inv W' A' ∧
        Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) W' ≤ D ∧
        (1 + δ) * densSubspace W A ≤ densSubspace W' A') :
    Nonempty (SubspaceDensityIncrementResult W₀ Inv P (densSubspace W₀ A₀) δ D) := by
  set α₀ := densSubspace W₀ A₀
  have hα₀_pos : 0 < α₀ := densSubspace_pos W₀ hA₀_ne
  have hα₀_le1 : α₀ ≤ 1 := densSubspace_le_one hA₀_sub
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hratio_nn : 0 ≤ Real.log α₀⁻¹ / Real.log (1 + δ) :=
    div_nonneg (Real.log_nonneg ((one_le_inv₀ hα₀_pos).mpr hα₀_le1)) hlog_pos.le
  set K := Nat.floor (Real.log α₀⁻¹ / Real.log (1 + δ))
  have hK_strict : 1 < (1 + δ) ^ (K + 1) * α₀ := by
    have hlt : Real.log α₀⁻¹ / Real.log (1 + δ) < ((K + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (Real.log α₀⁻¹ / Real.log (1 + δ))
    have hlog_lt : Real.log α₀⁻¹ < Real.log ((1 + δ) ^ (K + 1)) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlog_pos).mp hlt
    have hinv_lt : α₀⁻¹ < (1 + δ) ^ (K + 1) :=
      (Real.log_lt_log_iff (inv_pos.mpr hα₀_pos) (by positivity)).mp hlog_lt
    have hmul := mul_lt_mul_of_pos_right hinv_lt hα₀_pos
    rwa [inv_mul_cancel₀ hα₀_pos.ne'] at hmul
  suffices hgo : ∀ rem k (W : Submodule (ZMod 2) (ι → ZMod 2)) (A : Finset (ι → ZMod 2)),
      k + rem = K + 1 → W ≤ W₀ → A ⊆ subspaceFinset W → Inv W A →
      (1 + δ) ^ k * α₀ ≤ densSubspace W A →
      Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) W ≤ k * D →
      Nonempty (SubspaceDensityIncrementResult W₀ Inv P α₀ δ D) by
    exact hgo (K + 1) 0 W₀ A₀ (zero_add _) le_rfl hA₀_sub hInv₀ (by simp [α₀]) (by simp)
  intro rem
  induction rem with
  | zero =>
    intro k W A hsum _ hA_sub _ hdens _
    have hk : k = K + 1 := by omega
    rw [hk] at hdens
    linarith [densSubspace_le_one hA_sub]
  | succ rem ih =>
    intro k W A hsum hW hA_sub hInv hdens hcodim
    by_cases hP : P W A
    · have hk_le : (k : ℝ) ≤ Real.log α₀⁻¹ / Real.log (1 + δ) :=
        (Nat.cast_le.mpr (by omega : k ≤ K)).trans (Nat.floor_le hratio_nn)
      exact ⟨⟨W, A, k, hW, hA_sub, hInv, hP, hdens, hcodim, hk_le⟩⟩
    · have hpow : (1 : ℝ) ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
      have hdens₀ : α₀ ≤ densSubspace W A := by nlinarith
      obtain ⟨W', A', hW', hA'_sub, hInv', hdrop, hinc⟩ := hstep W A hW hA_sub hInv hdens₀ hP
      have hdens' : (1 + δ) ^ (k + 1) * α₀ ≤ densSubspace W' A' := by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hdens (by linarith)).trans hinc
      have hcodim' : Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) W' ≤ (k + 1) * D := by
        have hmono := Submodule.finrank_mono hW'
        have hmono0 := Submodule.finrank_mono hW
        have hsum_sub : Module.finrank (ZMod 2) W₀ - Module.finrank (ZMod 2) W' ≤ k * D + D := by
          omega
        linarith [show (k + 1) * D = k * D + D by ring]
      exact ih (k + 1) W' A' (by omega) (hW'.trans hW) hA'_sub hInv' hdens' hcodim'

end IterativeDriver

/-! ### Non-vacuity and boundary witnesses -/

-- Non-vacuity witness for `kelley_meka_sifting_counting` on `A = {0, 1} ⊆ ZMod 2` with `m = 1`:
-- produces a shift `s` with nonempty `siftedSet A s`.
private example :
    let A : Finset (ZMod 2) := Finset.univ
    ∃ s : Fin 1 → ZMod 2, (siftedSet A s).Nonempty := by
  intro A
  obtain ⟨s, _, hne, _, _⟩ := kelley_meka_sifting_counting (A := A) (Finset.univ_nonempty) 1
    (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  exact ⟨s, hne⟩

-- Non-vacuity witness for `exists_subspace_density_increment_or_property` on `Fin 1 → ZMod 2`:
-- starting from `A₀ = {0}` (`α₀ = 1 / 2`), one step increments to `W' = ⊥`, `A' = {0}` (`α' = 1`).
private example :
    Nonempty (SubspaceDensityIncrementResult
      (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2))
      (fun W A => (0 : Fin 1 → ZMod 2) ∈ A ∧ A ⊆ subspaceFinset W)
      (fun W A => densSubspace W A = 1)
      (densSubspace (⊤ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) {0}) 1 1) := by
  refine exists_subspace_density_increment_or_property _ _ (by norm_num) 1
    (fun _ _ => by simp) (Finset.singleton_nonempty 0) ⟨Finset.mem_singleton_self 0, by simp⟩
    fun W A _ hA_sub hInv _ hnot => ?_
  refine ⟨⊥, {0}, bot_le, fun x hx => by simp [Finset.mem_singleton.mp hx],
    ⟨Finset.mem_singleton_self 0, fun x hx => by simp [Finset.mem_singleton.mp hx]⟩, ?_, ?_⟩
  · have hW : Module.finrank (ZMod 2) W ≤ 1 := by simpa using Submodule.finrank_le W
    omega
  · have h1 : densSubspace (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) {0} = 1 := by
      rw [densSubspace_eq, card_subspaceFinset, finrank_bot]
      norm_num
    have hcard : A.card < (subspaceFinset W).card :=
      lt_of_le_of_ne (Finset.card_le_card hA_sub) fun heq => hnot (by
        rw [densSubspace_eq, heq, div_self
          (Nat.cast_ne_zero.mpr (subspaceFinset_nonempty W).card_pos.ne')])
    have hWcard : (subspaceFinset W).card = 2 ^ Module.finrank (ZMod 2) W := card_subspaceFinset W
    have hWdim : Module.finrank (ZMod 2) W ≤ 1 := by simpa using Submodule.finrank_le W
    have hApos : 0 < A.card := Finset.card_pos.mpr ⟨0, hInv.1⟩
    have hA_le : 2 * A.card ≤ (subspaceFinset W).card := by
      have hdim1 : Module.finrank (ZMod 2) W = 1 := by
        by_contra hne
        have h0 : Module.finrank (ZMod 2) W = 0 := by omega
        rw [hWcard, h0, pow_zero] at hcard
        omega
      rw [hWcard, hdim1] at hcard ⊢
      omega
    have hlt : densSubspace W A ≤ 1 / 2 := by
      rw [densSubspace_eq, div_le_div_iff₀ (Nat.cast_pos.mpr (subspaceFinset_nonempty W).card_pos)
        zero_lt_two]
      have hcast : (2 : ℝ) * (A.card : ℝ) ≤ ((subspaceFinset W).card : ℝ) := by exact_mod_cast hA_le
      linarith
    rw [h1]
    linarith

end Cslib.Combinatorics.Additive.BogolyubovRuzsa
