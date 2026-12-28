/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.LeftShifting
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.SetFamily.HiltonMilnerGreeneKleitmanAndBaranyai.ErdosKoRado
import CslibFrontier.Foundations.Data.Nat.Choose.Vandermonde
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Katona's (1964) Intersecting Shadow and `t`-Intersecting Set-Family Theorems

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proofs of Katona's (1964) Theorem 2
(exact binomial-ratio `t`-intersecting shadow bound for all `k - t ≤ ℓ ≤ k` and its unweighted
shadow corollary) and Katona's (1964) Theorem 1 (exact maximum size of a `t`-intersecting family
in `𝒫(Fin n)` for both parities of `n + t`, with matching extremal families).

## Main definitions

* `Cslib.Combinatorics.ExtremalSetFamily.katonaBound`: Katona's exact maximum size of a
  `t`-intersecting family in `𝒫(Fin n)`.
* `Cslib.Combinatorics.ExtremalSetFamily.katonaExtremalFamily`: matching extremal `t`-intersecting
  family on `Fin n` for both parities of `n + t`.

## Main results

* `Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_binomial_ratio_le`: sharp binomial-ratio
  `t`-intersecting shadow theorem `𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card *
  (2 * k - t).choose k`.
* `Cslib.Combinatorics.ExtremalSetFamily.katona_shadow_card_le`: unweighted shadow corollary
  `𝒢.card ≤ (layerShadow ℓ 𝒢).card`.
* `Cslib.Combinatorics.ExtremalSetFamily.katona_t_intersecting_theorem`: exact `t`-intersecting
  theorem for all `1 ≤ t ≤ n` and both parities of `n + t`.

## Implementation notes

The shadow theorem (`katona_shadow_binomial_ratio_le`) inducts on `n + k`: small ground sets
`n ≤ 2 * k - t` are handled by direct double counting (`katona_shadow_small_n`), and larger `n`
compresses `𝒢` via `exists_shifted_family`, splits at `Fin.last m`, and combines the two sections
using binomial ratio monotonicity (`choose_katona_ratio_mono`). Katona's Theorem 1 then pushes all
layers below `(n + t - 1) / 2` upward via complemented shadows (`katona_push_bottom_layers`) and
applies Erdős–Ko–Rado to the middle layer when `n + t` is odd.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.ExtremalSetFamily

open Finset
open LeftShifting
open Splitting
open scoped BigOperators

/-- Katona's exact maximum cardinality of a `t`-intersecting family in `𝒫(Fin n)` (`1 ≤ t ≤ n`). -/
@[expose] def katonaBound (n t : ℕ) : ℕ :=
  if (n + t) % 2 = 0 then
    ∑ i ∈ Finset.Icc ((n + t) / 2) n, n.choose i
  else
    2 * ∑ i ∈ Finset.Icc ((n + t - 1) / 2) (n - 1), (n - 1).choose i

/-- Matching extremal `t`-intersecting family on `Fin n` for both parities of `n + t`. -/
@[expose] def katonaExtremalFamily (n t : ℕ) : Finset (Finset (Fin n)) :=
  if (n + t) % 2 = 0 then
    univ.filter (fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card)
  else
    univ.filter (fun A : Finset (Fin n) =>
      (n + t - 1) / 2 ≤ (A.filter (fun x : Fin n => 1 ≤ x.val)).card)

section BinomialHelpers

private lemma choose_two_step_mul {N r : ℕ} (hr1 : 1 ≤ r) (hrN : r < N) :
    N * (N - 1) * (N - 2).choose (r - 1) = r * (N - r) * N.choose r := by
  set j := r - 1
  set q := N - r - 1
  have hr_eq : r = j + 1 := by omega
  have hN_eq : N = j + q + 2 := by omega
  have hN1 : N - 1 = j + q + 1 := by omega
  have hN2 : N - 2 = j + q := by omega
  have hNr : N - r = q + 1 := by omega
  rw [hN1, hN2, hNr, hr_eq, hN_eq]
  have hA : (j + q + 2) * (j + q + 1).choose j = (j + q + 2).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq (j + q + 1) j
  have hB : (j + q + 1) * (j + q).choose j = (j + q + 1).choose j * (q + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (j + q) q
    have hs1 : (j + q).choose q = (j + q).choose j := Nat.choose_symm_add.symm
    have hs2 : (j + q + 1).choose (q + 1) = (j + q + 1).choose j := by
      have hcomm : j + q + 1 = j + (q + 1) := by omega
      rw [hcomm]
      exact Nat.choose_symm_add.symm
    rw [hs1, hs2] at h1
    exact h1
  calc (j + q + 2) * (j + q + 1) * (j + q).choose j
      = (j + q + 2) * ((j + q + 1) * (j + q).choose j) := by ring
    _ = (j + q + 2) * ((j + q + 1).choose j * (q + 1)) := by rw [hB]
    _ = ((j + q + 2) * (j + q + 1).choose j) * (q + 1) := by ring
    _ = ((j + q + 2).choose (j + 1) * (j + 1)) * (q + 1) := by rw [hA]
    _ = (j + 1) * (q + 1) * (j + q + 2).choose (j + 1) := by ring

private lemma choose_katona_ratio_mono {k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t + 1 ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k) :
    (2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1) ≤
      (2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1) := by
  set N := 2 * k - t
  have hN2 : 2 * (k - 1) - t = N - 2 := by omega
  rw [hN2]
  have hℓ_id := choose_two_step_mul (N := N) (r := ℓ) (by omega) (by omega)
  have hk_id := choose_two_step_mul (N := N) (r := k) (by omega) (by omega)
  have hquad : k * (N - k) ≤ ℓ * (N - ℓ) := by
    set a := k - t
    set b := ℓ - (k - t)
    set c := k - ℓ
    have hk_eq : k = a + b + c := by omega
    have hℓ_eq : ℓ = a + b := by omega
    have hNk : N - k = a := by omega
    have hNℓ : N - ℓ = a + c := by omega
    rw [hNk, hNℓ, hk_eq, hℓ_eq]
    nlinarith
  have hmul : N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1)) ≤
      N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by
    calc N * (N - 1) * (N.choose ℓ * (N - 2).choose (k - 1))
        = N.choose ℓ * (N * (N - 1) * (N - 2).choose (k - 1)) := by ring
      _ = N.choose ℓ * (k * (N - k) * N.choose k) := by rw [hk_id]
      _ = k * (N - k) * (N.choose ℓ * N.choose k) := by ring
      _ ≤ ℓ * (N - ℓ) * (N.choose ℓ * N.choose k) := Nat.mul_le_mul_right _ hquad
      _ = N.choose k * (ℓ * (N - ℓ) * N.choose ℓ) := by ring
      _ = N.choose k * (N * (N - 1) * (N - 2).choose (ℓ - 1)) := by rw [← hℓ_id]
      _ = N * (N - 1) * (N.choose k * (N - 2).choose (ℓ - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))

private lemma choose_le_choose_of_symm_Icc {N a b : ℕ} (hab : a ≤ b) (hb : a + b ≤ N) :
    N.choose a ≤ N.choose b := by
  have hhalf : ∀ c : ℕ, a ≤ c → 2 * c ≤ N → N.choose a ≤ N.choose c := by
    intro c hac hc
    obtain ⟨d, rfl⟩ : ∃ d, c = a + d := ⟨c - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega) (by omega)).trans
        (Cslib.ForMathlib.Nat.choose_le_choose_succ (by omega))
  by_cases h2b : 2 * b ≤ N
  · exact hhalf b hab h2b
  · rw [← Nat.choose_symm (by omega : b ≤ N)]
    exact hhalf (N - b) (by omega) (by omega)

end BinomialHelpers

section ShadowHelpers

/-- Double-counting proof of Katona's shadow binomial-ratio bound in the small-universe regime
`k ≤ n ≤ 2 * k - t`. -/
private lemma katona_shadow_small_n {n k t ℓ : ℕ} (htk : t ≤ k)
    (hℓ2 : ℓ ≤ k) (hn_small : n ≤ 2 * k - t)
    {𝒢 : Finset (Finset (Fin n))} (hu : 𝒢 ⊆ univ.powersetCard k) :
    𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k := by
  set Sh := layerShadow ℓ 𝒢
  -- Double-count subset incidences `(A, E) ∈ 𝒢 × Sh` (`E ⊆ A`) via `Finset.card_mul_le_card_mul`.
  have hdc : 𝒢.card * k.choose ℓ ≤ Sh.card * (n - ℓ).choose (k - ℓ) := by
    refine Finset.card_mul_le_card_mul (fun A E => E ⊆ A) ?_ ?_
    · intro A hA
      have heq : Sh.bipartiteAbove (fun A E => E ⊆ A) A = A.powersetCard ℓ := by
        ext E
        simp only [Finset.mem_bipartiteAbove, Finset.mem_powersetCard, Sh, layerShadow,
          Finset.mem_biUnion]
        exact ⟨fun ⟨⟨_, _, _, hEℓ⟩, hEA⟩ => ⟨hEA, hEℓ⟩, fun ⟨hEA, hEℓ⟩ => ⟨⟨A, hA, hEA, hEℓ⟩, hEA⟩⟩
      rw [heq, Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hu hA)).right]
    · intro E hE
      obtain ⟨_, _, hEA₀⟩ := Finset.mem_biUnion.mp hE
      have hEℓ : E.card = ℓ := (Finset.mem_powersetCard.mp hEA₀).right
      have hle : (𝒢.bipartiteBelow (fun A E => E ⊆ A) E).card ≤
          ((univ \ E).powersetCard (k - ℓ)).card := by
        refine Finset.card_le_card_of_injOn (fun A => A \ E) ?_ ?_
        · intro A hA
          simp only [Finset.mem_coe, Finset.mem_bipartiteBelow] at hA
          have hAk : A.card = k := (Finset.mem_powersetCard.mp (hu hA.left)).right
          refine Finset.mem_powersetCard.mpr
            ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) (Finset.Subset.refl E), ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.right, hAk, hEℓ]
        · intro A₁ h₁ A₂ h₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_bipartiteBelow] at h₁ h₂
          rw [← Finset.sdiff_union_of_subset h₁.right,
            ← Finset.sdiff_union_of_subset h₂.right, heq]
      rwa [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hEℓ] at hle
  -- Combine via `Nat.choose_mul` and cancel `(2 * k - t - ℓ).choose (k - ℓ) > 0`.
  have hcle : (n - ℓ).choose (k - ℓ) ≤ (2 * k - t - ℓ).choose (k - ℓ) :=
    Nat.choose_le_choose _ (by omega)
  have hiden : (2 * k - t).choose k * k.choose ℓ =
      (2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ) :=
    Nat.choose_mul hℓ2
  have hcpos : 0 < (2 * k - t - ℓ).choose (k - ℓ) := Nat.choose_pos (by omega)
  have hmul : (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ) ≤
      (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by
    calc (𝒢.card * (2 * k - t).choose ℓ) * (2 * k - t - ℓ).choose (k - ℓ)
        = 𝒢.card * ((2 * k - t).choose ℓ * (2 * k - t - ℓ).choose (k - ℓ)) := by ring
      _ = (2 * k - t).choose k * (𝒢.card * k.choose ℓ) := by
          rw [← hiden]
          ring
      _ ≤ (2 * k - t).choose k * (Sh.card * (n - ℓ).choose (k - ℓ)) :=
          Nat.mul_le_mul_left _ hdc
      _ ≤ (2 * k - t).choose k * (Sh.card * (2 * k - t - ℓ).choose (k - ℓ)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcle)
      _ = (Sh.card * (2 * k - t).choose k) * (2 * k - t - ℓ).choose (k - ℓ) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hcpos

end ShadowHelpers

/-- **Katona's (1964, Theorem 2) Intersecting Shadow Theorem:** every `t`-intersecting `k`-uniform
family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k` satisfies the sharp binomial-ratio
shadow bound `𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k`
(sharp on `univ.powersetCard k` for `n = 2 * k - t`). -/
theorem katona_shadow_binomial_ratio_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k := by
  suffices ∀ s : ℕ, ∀ n k ℓ : ℕ, n + k ≤ s → t ≤ k → k - t ≤ ℓ → ℓ ≤ k →
      ∀ {𝒢 : Finset (Finset (Fin n))}, 𝒢 ⊆ univ.powersetCard k → IsTIntersecting t 𝒢 →
      𝒢.card * (2 * k - t).choose ℓ ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k from
    this (n + k) n k ℓ le_rfl htk hℓ1 hℓ2 hunif hinter
  intro s
  induction s with
  | zero =>
    intro n k ℓ hs htk' _ _
    omega
  | succ s ih =>
    intro n k ℓ hs htk' hℓ1' hℓ2' 𝒢 hu hi
    -- Base `k = t`: `𝒢` has at most `1` element; if `A ∈ 𝒢`, `A.powersetCard ℓ ⊆ layerShadow ℓ 𝒢`.
    by_cases hkt : k = t
    · subst hkt
      rw [show 2 * k - k = k by omega, Nat.choose_self, mul_one]
      have hsub1 : 𝒢.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB => by
        have hAk := (Finset.mem_powersetCard.mp (hu hA)).right
        have hBk := (Finset.mem_powersetCard.mp (hu hB)).right
        have hcap := hi A hA B hB
        exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
      rcases 𝒢.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
      · simp
      · have hsh_ge : k.choose ℓ ≤ (layerShadow ℓ 𝒢).card := by
          simpa [Finset.card_powersetCard, (Finset.mem_powersetCard.mp (hu hA)).right] using
            Finset.card_le_card (s := A.powersetCard ℓ) (t := layerShadow ℓ 𝒢)
              (fun E hE => Finset.mem_biUnion.mpr ⟨A, hA, hE⟩)
        exact (Nat.mul_le_mul_right _ hsub1).trans ((one_mul _).le.trans hsh_ge)
    · -- Case `n ≤ 2 * k - t`: direct double counting.
      by_cases hn_small : n ≤ 2 * k - t
      · exact katona_shadow_small_n htk' hℓ2' hn_small hu
      · -- Inductive step: `1 ≤ t < k`, `1 ≤ ℓ`, and `n = m + 1 ≥ 2 * k - t + 1`.
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨𝒢', hc', hu', hi', hsh_le, hsh⟩ := exists_shifted_family hu hi ℓ
        rw [← hc']
        refine le_trans ?_ (Nat.mul_le_mul_right _ hsh_le)
        let 𝒢0 := splitZero 𝒢'
        let 𝒢1 := splitOne 𝒢'
        have hIH0 := ih m k ℓ (by omega) htk' hℓ1' hℓ2' (splitZero_subset_powersetCard hu')
          (splitZero_isTIntersecting hi')
        have hIH1_raw := ih m (k - 1) (ℓ - 1) (by omega) (by omega) (by omega) (by omega)
          (splitOne_subset_powersetCard hu')
          (splitOne_isTIntersecting_of_shifted (by omega) hu' hi' hsh)
        have hIH1 : 𝒢1.card * (2 * k - t).choose ℓ ≤
            (layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k := by
          have hmono := choose_katona_ratio_mono ht (by omega) hℓ1' hℓ2'
          refine Nat.le_of_mul_le_mul_right (c := (2 * (k - 1) - t).choose (ℓ - 1)) ?_
            (Nat.choose_pos (by omega))
          calc (𝒢1.card * (2 * k - t).choose ℓ) * (2 * (k - 1) - t).choose (ℓ - 1)
              = (𝒢1.card * (2 * (k - 1) - t).choose (ℓ - 1)) * (2 * k - t).choose ℓ := by ring
            _ ≤ ((layerShadow (ℓ - 1) 𝒢1).card * (2 * (k - 1) - t).choose (k - 1)) *
                  (2 * k - t).choose ℓ := Nat.mul_le_mul_right _ hIH1_raw
            _ = (layerShadow (ℓ - 1) 𝒢1).card *
                  ((2 * k - t).choose ℓ * (2 * (k - 1) - t).choose (k - 1)) := by ring
            _ ≤ (layerShadow (ℓ - 1) 𝒢1).card *
                  ((2 * k - t).choose k * (2 * (k - 1) - t).choose (ℓ - 1)) :=
                Nat.mul_le_mul_left _ hmono
            _ = ((layerShadow (ℓ - 1) 𝒢1).card * (2 * k - t).choose k) *
                  (2 * (k - 1) - t).choose (ℓ - 1) := by ring
        -- Partition `layerShadow ℓ 𝒢'` into sets avoiding and containing `Fin.last m`.
        let Sh0 := (layerShadow ℓ 𝒢0).image fun E => E.map (Fin.castSuccEmb (n := m))
        let Sh1 := (layerShadow (ℓ - 1) 𝒢1).image fun E =>
          insert (Fin.last m) (E.map (Fin.castSuccEmb (n := m)))
        have hdisj : Disjoint Sh0 Sh1 := Finset.disjoint_left.mpr fun _ h0 h1 => by
          obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h1
          exact absurd (hEq ▸ Finset.mem_insert_self _ _) (by simp [Fin.castSucc_ne_last])
        have hsub : Sh0 ∪ Sh1 ⊆ layerShadow ℓ 𝒢' := Finset.union_subset
          (fun _ hS => by
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₀, hA₀, hEA₀⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₀
            exact Finset.mem_biUnion.mpr ⟨A₀.map (Fin.castSuccEmb (n := m)),
              mem_splitZero_iff.mp hA₀, Finset.mem_powersetCard.mpr
                ⟨Finset.map_subset_map.mpr hsubE, by rw [Finset.card_map, hcardE]⟩⟩)
          (fun _ hS => by
            obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hS
            obtain ⟨A₁, hA₁, hEA₁⟩ := Finset.mem_biUnion.mp hE
            obtain ⟨hsubE, hcardE⟩ := Finset.mem_powersetCard.mp hEA₁
            exact Finset.mem_biUnion.mpr
              ⟨insert (Fin.last m) (A₁.map (Fin.castSuccEmb (n := m))),
              mem_splitOne_iff.mp hA₁, Finset.mem_powersetCard.mpr
                ⟨Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hsubE), by
                  rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
                    Finset.card_map, hcardE]
                  omega⟩⟩)
        have hc0 : Sh0.card = (layerShadow ℓ 𝒢0).card :=
          Finset.card_image_of_injective _ (Finset.map_injective _)
        have hc1 : Sh1.card = (layerShadow (ℓ - 1) 𝒢1).card :=
          Finset.card_image_of_injective _ fun _ _ heq => Finset.ext fun i => by
            simpa [Fin.castSucc_ne_last] using Finset.ext_iff.mp heq i.castSucc
        calc 𝒢'.card * (2 * k - t).choose ℓ
            = 𝒢0.card * (2 * k - t).choose ℓ + 𝒢1.card * (2 * k - t).choose ℓ := by
                rw [← card_splitZero_add_splitOne, Nat.add_mul]
          _ ≤ ((layerShadow ℓ 𝒢0).card + (layerShadow (ℓ - 1) 𝒢1).card) *
                (2 * k - t).choose k := by
                rw [Nat.add_mul]
                exact Nat.add_le_add hIH0 hIH1
          _ = (Sh0 ∪ Sh1).card * (2 * k - t).choose k := by
                rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
          _ ≤ (layerShadow ℓ 𝒢').card * (2 * k - t).choose k :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hsub)

/-- **Unweighted Shadow Corollary of Katona's (1964, Theorem 2) Intersecting Shadow Theorem:**
every `t`-intersecting `k`-uniform family `𝒢` on `Fin n` with `1 ≤ t ≤ k` and `k - t ≤ ℓ ≤ k`
satisfies `𝒢.card ≤ (layerShadow ℓ 𝒢).card` (derived from `katona_shadow_binomial_ratio_le` via
unimodality `(2 * k - t).choose k ≤ (2 * k - t).choose ℓ`; at `t = 1, ℓ = k - 1` this gives the
classical intersecting shadow bound `𝒢.card ≤ (layerShadow (k - 1) 𝒢).card`). -/
theorem katona_shadow_card_le {n k t ℓ : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hℓ1 : k - t ≤ ℓ) (hℓ2 : ℓ ≤ k)
    {𝒢 : Finset (Finset (Fin n))} (hunif : 𝒢 ⊆ univ.powersetCard k)
    (hinter : IsTIntersecting t 𝒢) :
    𝒢.card ≤ (layerShadow ℓ 𝒢).card := by
  have hratio := katona_shadow_binomial_ratio_le ht htk hℓ1 hℓ2 hunif hinter
  have hcle : (2 * k - t).choose k ≤ (2 * k - t).choose ℓ := by
    have hsymm : (2 * k - t).choose k = (2 * k - t).choose (k - t) := by
      have heq : 2 * k - t - k = k - t := by omega
      rw [← heq, Nat.choose_symm (by omega)]
    rw [hsymm]
    exact choose_le_choose_of_symm_Icc hℓ1 (by omega)
  have hcpos : 0 < (2 * k - t).choose k := Nat.choose_pos (by omega)
  have hmul : 𝒢.card * (2 * k - t).choose k ≤ (layerShadow ℓ 𝒢).card * (2 * k - t).choose k :=
    (Nat.mul_le_mul_left _ hcle).trans hratio
  exact Nat.le_of_mul_le_mul_right hmul hcpos

section KatonaTheoremHelpers

/-- Iteratively pushes all sets of size `< (n + t - 1) / 2` upward via complemented shadows without
shrinking `ℱ` or breaking the `t`-intersecting property. -/
private lemma katona_push_bottom_layers {n t : ℕ} (ht : 1 ≤ t) :
    ∀ d : ℕ, ∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ →
      (∀ A ∈ ℱ, n + t - 1 - 2 * A.card ≤ d) →
      ∃ ℱ' : Finset (Finset (Fin n)),
        ℱ.card ≤ ℱ'.card ∧ IsTIntersecting t ℱ' ∧
        ∀ A ∈ ℱ', n + t - 1 ≤ 2 * A.card := by
  intro d
  induction d with
  | zero =>
    intro ℱ hi hd
    exact ⟨ℱ, le_rfl, hi, fun A hA => by
      have h0 := hd A hA
      omega⟩
  | succ d ih =>
    intro ℱ hi hd
    by_cases hdone : ∀ A ∈ ℱ, n + t - 1 ≤ 2 * A.card
    · exact ⟨ℱ, le_rfl, hi, hdone⟩
    · -- Pick a smallest-cardinality layer `k` with `2 * k < n + t - 1` and push it up.
      push Not at hdone
      obtain ⟨A₀, hA₀, hA₀lt⟩ := hdone
      obtain ⟨A_min, hA_min, hmin⟩ := ℱ.exists_min_image Finset.card ⟨A₀, hA₀⟩
      set k := A_min.card
      have hk_small : 2 * k < n + t - 1 := by
        have := hmin A₀ hA₀
        omega
      have htk : t ≤ k := by simpa only [Finset.inter_self] using hi A_min hA_min A_min hA_min
      let ℱ_k := ℱ.filter fun A => A.card = k
      let Sh := layerShadow (k - t + 1) ℱ_k
      let 𝒞_k := Sh.image fun E => univ \ E
      have hℱ_k_unif : ℱ_k ⊆ univ.powersetCard k := fun _ hA =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).right⟩
      have hℱ_k_inter : IsTIntersecting t ℱ_k := fun A hA B hB =>
        hi A (Finset.mem_filter.mp hA).left B (Finset.mem_filter.mp hB).left
      -- Katona's shadow inequality guarantees `|ℱ_k| ≤ |𝒞_k|`.
      have h𝒞_card : ℱ_k.card ≤ 𝒞_k.card := by
        rw [show 𝒞_k = Sh.image compl from rfl, Finset.card_image_of_injective _ compl_injective]
        exact katona_shadow_card_le ht htk (by omega) (by omega) hℱ_k_unif hℱ_k_inter
      -- Complementing `(k - t + 1)`-shadow sets makes `𝒞_k` disjoint from `ℱ \ ℱ_k`.
      have hdisj : Disjoint (ℱ \ ℱ_k) 𝒞_k := Finset.disjoint_right.mpr fun _ hB hBℱ => by
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨A, hA, hEA⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨hEAsub, hEcard⟩ := Finset.mem_powersetCard.mp hEA
        have hAk := (Finset.mem_filter.mp hA).right
        have hcap := hi A (Finset.mem_filter.mp hA).left (univ \ E) (Finset.mem_sdiff.mp hBℱ).left
        have hcap_eq : A ∩ (univ \ E) = A \ E := by
          ext x
          simp
        rw [hcap_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr hEAsub, hAk, hEcard] at hcap
        omega
      let ℱ₁ := (ℱ \ ℱ_k) ∪ 𝒞_k
      have hℱ₁_card : ℱ.card ≤ ℱ₁.card := by
        have hsub : ℱ_k ⊆ ℱ := Finset.filter_subset _ _
        dsimp only [ℱ₁]
        finset_card
      have h𝒞_size {C : Finset (Fin n)} (hC : C ∈ 𝒞_k) : C.card = n - (k - t + 1) := by
        obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨_, _, hEA⟩ := Finset.mem_biUnion.mp hE
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hEA).right]
      have hrem_ge {A : Finset (Fin n)} (hA : A ∈ ℱ \ ℱ_k) : k + 1 ≤ A.card := by
        have hAℱ := (Finset.mem_sdiff.mp hA).left
        have hA_ne : A.card ≠ k := fun h =>
          (Finset.mem_sdiff.mp hA).right (Finset.mem_filter.mpr ⟨hAℱ, h⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (hmin A hAℱ) hA_ne.symm)
      have hinter_sum {A B : Finset (Fin n)} (hsum : n + t ≤ A.card + B.card) :
          t ≤ (A ∩ B).card := by
        have hu := Finset.card_union_add_card_inter A B
        have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
        omega
      -- Verify `ℱ₁` stays `t`-intersecting and decreases the max deficit `n + t - 1 - 2|A|`.
      have hℱ₁_inter : IsTIntersecting t ℱ₁ := fun A hA B hB => by
        rcases Finset.mem_union.mp hA with hA1 | hA2 <;>
          rcases Finset.mem_union.mp hB with hB1 | hB2
        · exact hi A (Finset.mem_sdiff.mp hA1).left B (Finset.mem_sdiff.mp hB1).left
        · exact hinter_sum (by
            have h1 := hrem_ge hA1
            have h2 := h𝒞_size hB2
            omega)
        · exact hinter_sum (by
            have h1 := h𝒞_size hA2
            have h2 := hrem_ge hB1
            omega)
        · exact hinter_sum (by
            have h1 := h𝒞_size hA2
            have h2 := h𝒞_size hB2
            omega)
      have hℱ₁_d : ∀ A ∈ ℱ₁, n + t - 1 - 2 * A.card ≤ d := fun A hA => by
        rcases Finset.mem_union.mp hA with hA1 | hA2
        · have h1 := hrem_ge hA1
          have h2 := hd A_min hA_min
          omega
        · rw [h𝒞_size hA2]
          omega
      obtain ⟨ℱ', hle', hi', hge'⟩ := ih ℱ₁ hℱ₁_inter hℱ₁_d
      exact ⟨ℱ', hℱ₁_card.trans hle', hi', hge'⟩

/-- Cardinality of `{A : Finset (Fin m) | s ≤ A.card}` equals `∑ i ∈ Icc s m, m.choose i`. -/
private lemma card_filter_card_ge (m s : ℕ) :
    (univ.filter fun A : Finset (Fin m) => s ≤ A.card).card =
      ∑ i ∈ Finset.Icc s m, m.choose i := by
  have hbi : univ.filter (fun A : Finset (Fin m) => s ≤ A.card) =
      (Finset.Icc s m).biUnion fun i => univ.powersetCard i := by
    ext A
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h => ⟨A.card, ⟨h, by simpa using Finset.card_le_univ A⟩, rfl⟩,
      fun ⟨_, ⟨h1, _⟩, h2⟩ => h2 ▸ h1⟩
  have hdisj : (Finset.Icc s m : Set ℕ).PairwiseDisjoint
      (fun i => (univ : Finset (Fin m)).powersetCard i) :=
    fun i _ j _ hij => Finset.disjoint_left.mpr fun A h1 h2 =>
      hij ((Finset.mem_powersetCard.mp h1).right.symm.trans (Finset.mem_powersetCard.mp h2).right)
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Pascal telescope for the odd-parity Katona upper bound:
`(n - 1).choose r + ∑ i ∈ Icc (r + 1) n, n.choose i = 2 * ∑ j ∈ Icc r (n - 1), (n - 1).choose j`. -/
private lemma katona_pascal_sum {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n - 1) :
    (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, n.choose i =
      2 * ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
  have hterm : ∀ i ∈ Finset.Icc (r + 1) n,
      n.choose i = (n - 1).choose (i - 1) + (n - 1).choose i := fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    exact choose_pascal_pred (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hshift : ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose (i - 1) =
      ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ h₁ i₂ h₂ heq
      have h1 := (Finset.mem_Icc.mp h₁).left
      have h2 := (Finset.mem_Icc.mp h₂).left
      omega
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have htail : (n - 1).choose r + ∑ i ∈ Finset.Icc (r + 1) n, (n - 1).choose i =
      ∑ j ∈ Finset.Icc r (n - 1), (n - 1).choose j := by
    have htop : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hsplit_top : Finset.Icc (r + 1) n = insert n (Finset.Icc (r + 1) (n - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_n : n ∉ Finset.Icc (r + 1) (n - 1) :=
      fun h => absurd (Finset.mem_Icc.mp h).right (by omega)
    rw [hsplit_top, Finset.sum_insert hnot_n, htop, zero_add]
    have hsplit_bot : Finset.Icc r (n - 1) = insert r (Finset.Icc (r + 1) (n - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_r : r ∉ Finset.Icc (r + 1) (n - 1) := by simp
    rw [hsplit_bot, Finset.sum_insert hnot_r]
  rw [hshift]
  linarith

/-- Exact cardinality of `katonaExtremalFamily n t` equals `katonaBound n t` for both parities. -/
private lemma card_katonaExtremalFamily {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (katonaExtremalFamily n t).card = katonaBound n t := by
  dsimp only [katonaExtremalFamily, katonaBound]
  split_ifs with heven
  · exact card_filter_card_ge n ((n + t) / 2)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set r := (m + 1 + t - 1) / 2
    let tail (A : Finset (Fin (m + 1))) : Finset (Fin m) := univ.filter fun y => y.succ ∈ A
    let e0 : Finset (Fin (m + 1)) ≃ Bool × Finset (Fin m) :=
      { toFun := fun A => (decide ((0 : Fin (m + 1)) ∈ A), tail A)
        invFun := fun p =>
          if p.fst then insert 0 (p.snd.map (Fin.succEmb m)) else p.snd.map (Fin.succEmb m)
        left_inv := fun A => Finset.ext fun x => Fin.cases
          (by by_cases h : (0 : Fin (m + 1)) ∈ A <;> simp [h])
          (fun y => by by_cases h : (0 : Fin (m + 1)) ∈ A <;> simp [tail, h]) x
        right_inv := fun ⟨b, T⟩ => Prod.ext
          (by cases b <;> simp)
          (Finset.ext fun y => by cases b <;> simp [tail]) }
    have htail_card (A : Finset (Fin (m + 1))) :
        (tail A).card = (A.filter fun x : Fin (m + 1) => 1 ≤ x.val).card := by
      have heq : (tail A).map (Fin.succEmb m) = A.filter fun x : Fin (m + 1) => 1 ≤ x.val := by
        ext x
        refine Fin.cases (by simp) (fun y => ?_) x
        simp [tail]
      rw [← heq, Finset.card_map]
    let S_tail := univ.filter fun T : Finset (Fin m) => r ≤ T.card
    have hbij : (univ.filter fun A : Finset (Fin (m + 1)) =>
        r ≤ (A.filter fun x : Fin (m + 1) => 1 ≤ x.val).card).card =
        ((univ : Finset Bool) ×ˢ S_tail).card := by
      refine Finset.card_bij (fun A _ => e0 A) ?_ (fun _ _ _ _ h => e0.injective h) ?_
      · intro A hA
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (htail_card A).symm ▸ (Finset.mem_filter.mp hA).right⟩⟩
      · intro p hp
        refine ⟨e0.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e0.apply_symm_apply p⟩
        have hT : r ≤ p.snd.card := (Finset.mem_filter.mp (Finset.mem_product.mp hp).right).right
        have htail_symm : tail (e0.symm p) = p.snd := congrArg Prod.snd (e0.apply_symm_apply p)
        rwa [← htail_card, htail_symm]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.add_sub_cancel,
      card_filter_card_ge m r]

end KatonaTheoremHelpers

/-- **Katona's (1964) Exact `t`-Intersecting Theorem (`1 ≤ t ≤ n`, both parities):** every
`t`-intersecting family `ℱ ⊆ 𝒫(Fin n)` has size at most `katonaBound n t`, attained by
`katonaExtremalFamily n t`. -/
theorem katona_t_intersecting_theorem {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    (∀ ℱ : Finset (Finset (Fin n)), IsTIntersecting t ℱ → ℱ.card ≤ katonaBound n t) ∧
    IsTIntersecting t (katonaExtremalFamily n t) ∧
    (katonaExtremalFamily n t).card = katonaBound n t := by
  refine ⟨?_, ?_, ?_⟩
  · -- Phase 1: Upper bound.
    intro ℱ hi
    obtain ⟨ℱ', hle', hi', hge'⟩ :=
      katona_push_bottom_layers ht (n + t - 1) ℱ hi (fun A _ => Nat.sub_le _ _)
    refine hle'.trans ?_
    dsimp only [katonaBound]
    split_ifs with heven
    · -- Even `n + t = 2 * s`.
      have hsub : ℱ' ⊆ univ.filter fun A : Finset (Fin n) => (n + t) / 2 ≤ A.card := by
        intro A hA
        have h := hge' A hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (card_filter_card_ge n ((n + t) / 2)))
    · -- Odd `n + t = 2 * r + 1`: bound layer `r` via EKR on complements and layers `≥ r + 1`.
      set r := (n + t - 1) / 2
      have hpart :=
        (Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun A => A.card = r)).symm
      let ℱ_r := ℱ'.filter fun A => A.card = r
      let 𝒞_r := ℱ_r.image fun A => univ \ A
      have hinj_c : Function.Injective (fun A : Finset (Fin n) => univ \ A) := fun A B h => by
        ext x
        have hx := Finset.ext_iff.mp h x
        simpa [not_iff_not] using hx
      have h𝒞_r_unif : 𝒞_r ⊆ univ.powersetCard (n - r) := fun C hC => by
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_filter.mp hA).right]
      have h𝒞_r_inter : IsTIntersecting 1 𝒞_r := fun C₁ h1 C₂ h2 => by
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h2
        have hc1 : A₁.card = r := (Finset.mem_filter.mp hA₁).right
        have hc2 : A₂.card = r := (Finset.mem_filter.mp hA₂).right
        have hcap := hi' A₁ (Finset.mem_filter.mp hA₁).left A₂ (Finset.mem_filter.mp hA₂).left
        finset_card [hcap, hc1, hc2]
      have hℱ_r_le : ℱ_r.card ≤ (n - 1).choose r := by
        have hekr := erdos_ko_rado_card_le (n := n) (k := n - r) (by omega) (by omega)
          h𝒞_r_unif h𝒞_r_inter
        rw [Finset.card_image_of_injective _ hinj_c] at hekr
        have hsym : (n - 1).choose (n - r - 1) = (n - 1).choose r := by
          have h1 : n - 1 - (n - r - 1) = r := by omega
          conv_rhs => rw [← h1]
          exact (Nat.choose_symm (by omega)).symm
        rwa [hsym] at hekr
      have hhi_sub : ℱ'.filter (fun A => ¬ A.card = r) ⊆
          univ.filter fun A : Finset (Fin n) => r + 1 ≤ A.card := fun A hA => by
        obtain ⟨hAℱ, hne⟩ := Finset.mem_filter.mp hA
        have h := hge' A hAℱ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hhi_le : (ℱ'.filter fun A => ¬ A.card = r).card ≤
          ∑ i ∈ Finset.Icc (r + 1) n, n.choose i :=
        (Finset.card_le_card hhi_sub).trans (le_of_eq (card_filter_card_ge n (r + 1)))
      have hpascal := katona_pascal_sum (n := n) (r := r) (by omega) (by omega)
      dsimp only [ℱ_r] at hℱ_r_le
      omega
  · -- Phase 2: `IsTIntersecting t (katonaExtremalFamily n t)`.
    dsimp only [katonaExtremalFamily]
    split_ifs with heven
    · intro A hA B hB
      have hAc : (n + t) / 2 ≤ A.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t) / 2 ≤ B.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A B
      have hle : (A ∪ B).card ≤ n := by simpa using Finset.card_le_univ (A ∪ B)
      omega
    · intro A hA B hB
      let A' := A.filter fun x : Fin n => 1 ≤ x.val
      let B' := B.filter fun x : Fin n => 1 ≤ x.val
      have hAc : (n + t - 1) / 2 ≤ A'.card := (Finset.mem_filter.mp hA).right
      have hBc : (n + t - 1) / 2 ≤ B'.card := (Finset.mem_filter.mp hB).right
      have hu := Finset.card_union_add_card_inter A' B'
      have hsub : A' ∪ B' ⊆ univ.erase ⟨0, by omega⟩ := fun x hx => by
        have h1 : 1 ≤ x.val := by
          rcases Finset.mem_union.mp hx with h | h
          · exact (Finset.mem_filter.mp h).right
          · exact (Finset.mem_filter.mp h).right
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ x⟩
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      have hle : (A' ∪ B').card ≤ n - 1 := by
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
      have hcap_le : (A' ∩ B').card ≤ (A ∩ B).card :=
        Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      omega
  · -- Phase 3: `(katonaExtremalFamily n t).card = katonaBound n t`.
    exact card_katonaExtremalFamily ht htn

end Cslib.Combinatorics.ExtremalSetFamily
