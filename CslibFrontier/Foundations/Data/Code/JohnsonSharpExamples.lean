/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Griesmer
public import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Combinatorics.LineCode.Line
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.LinearCombination

/-!
# The Johnson expression for punctured families of equidistant codewords

Removing zero from a simplex code or from a shortened first-order Reed–Muller code
gives equality in the polynomial of Roth's Proposition 4.11 at the common weight.
That relative weight exceeds the proposition's radius ceiling. The second root
of the polynomial determines whether an integral radius can give equality below
the ceiling.
-/

public section

namespace Cslib.Code

open Finset

private theorem johnson_eq_of_mul {q n M d : ℝ}
    (hq : 1 < q) (hn : 0 < n) (hM : 0 < M)
    (h : q * d * M = (q - 1) * n * (M + 1)) :
    (d / n * (1 - 1 / M) = 2 * (d / n) - q / (q - 1) * (d / n) ^ 2) ∧
      (q - 1) / q < d / n := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 1 := sub_pos.mpr hq
  have hθ : d / n = (q - 1) / q * (1 + 1 / M) := by
    field_simp [hq₀.ne', hn.ne', hM.ne']
    linear_combination h
  constructor
  · rw [hθ]
    field_simp [hq₀.ne', hq₁.ne', hM.ne']
    ring
  · rw [hθ]
    linarith [mul_pos (div_pos hq₁ hq₀) (one_div_pos.mpr hM)]

private theorem johnson_reflected_root {q n M d e : ℝ}
    (hq : 1 < q) (hn : 0 < n) (hM : 0 < M)
    (h : q * d * M = (q - 1) * n * (M + 1))
    (he : e / n ≤ (q - 1) / q)
    (heq : d / n * (1 - 1 / M) = 2 * (e / n) - q / (q - 1) * (e / n) ^ 2) :
    q * (e + d) = 2 * (q - 1) * n := by
  have ⟨hd, hlarge⟩ := johnson_eq_of_mul hq hn hM h
  have hfactor : (e - d) * (q * (e + d) - 2 * (q - 1) * n) = 0 := by
    have hh := heq.symm.trans hd
    field_simp [hn.ne', sub_ne_zero.mpr hq.ne'] at hh
    linear_combination -hh
  have hne : e ≠ d := by
    rintro rfl
    exact (not_lt_of_ge he) hlarge
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne))

private theorem johnson_simplex_parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) :
    let q : ℝ := Fintype.card F
    let n : ℝ := Fintype.card (SimplexPoint F k)
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d : ℝ := Fintype.card F ^ (k - 1)
    1 < q ∧ 0 < n ∧ 0 < M ∧ (q - 1) * n = M ∧ q * d = M + 1 := by
  let q := Fintype.card F
  let N := Fintype.card (SimplexPoint F k)
  let M := Fintype.card {x : Fin k → F // x ≠ 0}
  let d := q ^ (k - 1)
  have hq : 1 < q := Fintype.one_lt_card
  have hp : q * d = q ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  have hM : M = q ^ k - 1 := Cslib.LineCode.card_subtype_ne_zero
  have hM₀ : 0 < M := by
    rw [hM]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ hq hk.ne')
  have hN : N * (q - 1) = M := (card_simplexPoint_mul F k).trans hM.symm
  have hN₀ : 0 < N := by
    by_contra! hN'
    rw [Nat.eq_zero_of_le_zero hN', zero_mul] at hN
    omega
  have hNc := congrArg (fun a : ℕ => (a : ℝ)) hN
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hNc
  refine ⟨Nat.one_lt_cast.mpr hq, Nat.cast_pos.mpr hN₀, Nat.cast_pos.mpr hM₀,
    ?_, ?_⟩
  · simpa only [Nat.cast_one, mul_comm] using hNc
  · change (q : ℝ) * (q : ℝ) ^ (k - 1) = (M : ℝ) + 1
    exact_mod_cast (show q * d = M + 1 by rw [hp, hM, Nat.sub_add_cancel (by omega)])

private theorem hammingDist_simplexEncode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {x y : Fin k → F} (hxy : x ≠ y) :
    hammingDist (simplexEncode F k x) (simplexEncode F k y) = Fintype.card F ^ (k - 1) := by
  rw [← ForMathlib.hammingNorm_sub, ← map_sub, hammingNorm_simplexEncode (sub_ne_zero.mpr hxy)]

/-- The nonzero simplex codewords have common Hamming weight and common pairwise distance.
They give equality in the Johnson polynomial at their common weight, which is strictly above
the radius ceiling of Roth's Proposition 4.11. [Roth2006], Problem 4.24(1), p. 128. -/
theorem simplex_nonzero_johnson_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) :
    let q : ℝ := Fintype.card F
    let n : ℝ := Fintype.card (SimplexPoint F k)
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d := Fintype.card F ^ (k - 1)
    (∀ x : {x : Fin k → F // x ≠ 0}, hammingNorm (simplexEncode F k x.val) = d) ∧
    (∀ x y : {x : Fin k → F // x ≠ 0}, x ≠ y →
      hammingDist (simplexEncode F k x.val) (simplexEncode F k y.val) = d) ∧
    ((d : ℝ) / n * (1 - 1 / M) = 2 * (d / n) - q / (q - 1) * (d / n) ^ 2) ∧
    (q - 1) / q < d / n := by
  obtain ⟨hq, hn, hM, hN, hd⟩ := johnson_simplex_parameters F hk
  have heq := johnson_eq_of_mul hq hn hM (by rw [hd, hN, mul_comm])
  push_cast
  exact ⟨fun x => hammingNorm_simplexEncode x.prop,
    fun _ _ hxy => hammingDist_simplexEncode (fun h => hxy (Subtype.ext h)), heq⟩

/-- Over an alphabet with more than two elements, no integer radius within the
ceiling in Proposition 4.11 yields equality for the nonzero simplex codewords. -/
theorem simplex_nonzero_johnson_ne_of_radius (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k e : ℕ} (hk : 0 < k) (hq₂ : 2 < Fintype.card F) :
    let q : ℝ := Fintype.card F
    let n : ℝ := Fintype.card (SimplexPoint F k)
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d : ℝ := Fintype.card F ^ (k - 1)
    (e : ℝ) / n ≤ (q - 1) / q →
    d / n * (1 - 1 / M) ≠ 2 * (e / n) - q / (q - 1) * (e / n) ^ 2 := by
  dsimp only
  intro he heq
  obtain ⟨hq, hn, hM, hN, hd⟩ := johnson_simplex_parameters F hk
  have hf := johnson_reflected_root hq hn hM (by rw [hd, hN, mul_comm]) he heq
  let q : ℝ := Fintype.card F
  let d : ℕ := Fintype.card F ^ (k - 1)
  have hgap : q * e + 2 = q * d := by
    simp only [d, q, Nat.cast_pow]
    linear_combination hf - 2 * hd + 2 * hN
  have hq₂' : (2 : ℝ) < q := Nat.ofNat_lt_cast.mpr hq₂
  have hq₀ : 0 < q := by linarith
  have hed : e < d := by
    by_contra! hde
    have hde' : (d : ℝ) ≤ e := by exact_mod_cast hde
    linarith [mul_le_mul_of_nonneg_left hde' hq₀.le]
  have hde : (e : ℝ) + 1 ≤ d := by exact_mod_cast hed
  nlinarith [mul_le_mul_of_nonneg_left hde hq₀.le]

private theorem hammingDist_one_eq_card_sub_hammingNorm {I F : Type*}
    [Fintype I] [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 2) (w : I → F) :
    hammingDist w (fun _ => 1) = Fintype.card I - hammingNorm w := by
  obtain ⟨a, _, hu⟩ := (Nat.card_eq_two_iff' (0 : F)).mp (Fintype.card_eq_nat_card ▸ hq)
  have hz (b : F) : b ≠ 1 ↔ b = 0 := by
    constructor
    · intro hb
      by_contra hb₀
      exact hb ((hu b hb₀).trans (hu 1 one_ne_zero).symm)
    · rintro rfl
      exact zero_ne_one
  change #{i : I | w i ≠ 1} = _ - #{i : I | w i ≠ 0}
  simp only [hz]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => w i = 0)
  rw [Finset.card_univ] at hc
  change #{i : I | w i = 0} + #{i : I | w i ≠ 0} = Fintype.card I at hc
  exact Nat.eq_sub_of_add_eq hc

private theorem johnson_binary_eq_of_params {n M d e : ℝ}
    (hn : 0 < n) (hM : 0 < M) (hnM : n = M) (hd : 2 * d = M + 1) (he : e = n - d) :
    e / n ≤ (2 - 1) / 2 ∧
      d / n * (1 - 1 / M) = 2 * (e / n) - 2 / (2 - 1) * (e / n) ^ 2 := by
  have hdM : d / n * (1 - 1 / M) = 2 * (d / n) - 2 / (2 - 1) * (d / n) ^ 2 :=
    (johnson_eq_of_mul (q := 2) (by norm_num) hn hM (by rw [hd, hnM, mul_comm]; ring)).1
  constructor
  · rw [div_le_iff₀ hn, he]
    linarith
  · rw [hdM, he]
    field_simp [hn.ne']
    ring

/-- For a binary field, the all-ones center gives exact Johnson equality at
radius equal to the length minus the common weight of the nonzero simplex codewords. -/
theorem simplex_nonzero_johnson_binary (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) (hq : Fintype.card F = 2) :
    let n := Fintype.card (SimplexPoint F k)
    let M := Fintype.card {x : Fin k → F // x ≠ 0}
    let d := Fintype.card F ^ (k - 1)
    let e := n - d
    (∀ x : {x : Fin k → F // x ≠ 0},
      hammingDist (simplexEncode F k x.val) (fun _ => 1) = e) ∧
    (e : ℝ) / n ≤ (2 - 1) / 2 ∧
    (d : ℝ) / n * (1 - 1 / M) = 2 * (e / (n : ℝ)) - 2 / (2 - 1) * (e / (n : ℝ)) ^ 2 := by
  obtain ⟨_, hn, hM, hN, hd⟩ := johnson_simplex_parameters F hk
  let n := Fintype.card (SimplexPoint F k)
  let M := Fintype.card {x : Fin k → F // x ≠ 0}
  let d := Fintype.card F ^ (k - 1)
  have hqR : (Fintype.card F : ℝ) = 2 := by exact_mod_cast hq
  have hnM : (n : ℝ) = M := by rw [hqR] at hN; linarith
  have hd' : (2 : ℝ) * d = (M : ℝ) + 1 := by
    dsimp only [d]
    rw [Nat.cast_pow, ← hqR, hd]
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.mp hn)
  have hdn : d ≤ n := by
    exact_mod_cast (show (d : ℝ) ≤ n by linarith)
  refine ⟨fun x => ?_, johnson_binary_eq_of_params hn hM hnM hd' ?_⟩
  · rw [hammingDist_one_eq_card_sub_hammingNorm hq, hammingNorm_simplexEncode x.prop]
  · exact Nat.cast_sub hdn

private theorem johnson_shortenedFirstOrder_parameters (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] {k : ℕ} (hk : 0 < k) :
    let q : ℝ := Fintype.card F
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d : ℝ := ((Fintype.card F ^ (k - 1) * (Fintype.card F - 1) : ℕ) : ℝ)
    1 < q ∧ 0 < M ∧ q * d = (q - 1) * (M + 1) := by
  obtain ⟨hq, _, hM, _, hd⟩ := johnson_simplex_parameters F hk
  have hq₁ : 1 ≤ Fintype.card F := Fintype.card_pos
  refine ⟨hq, hM, ?_⟩
  push_cast [Nat.cast_sub hq₁]
  linear_combination ((Fintype.card F : ℝ) - 1) * hd

private theorem hammingDist_shortenedFirstOrderEncode {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {k : ℕ} {x y : Fin k → F} (hxy : x ≠ y) :
    hammingDist (shortenedFirstOrderEncode F k x) (shortenedFirstOrderEncode F k y) =
      Fintype.card F ^ (k - 1) * (Fintype.card F - 1) := by
  rw [← ForMathlib.hammingNorm_sub, ← map_sub,
    hammingNorm_shortenedFirstOrderEncode (sub_ne_zero.mpr hxy)]

/-- The nonzero shortened first-order Reed–Muller codewords have common Hamming weight
and common pairwise distance. Their common weight gives equality in the Johnson
polynomial and exceeds the radius ceiling of Proposition 4.11.
[Roth2006], Problem 4.24(2), p. 128. -/
theorem shortenedFirstOrder_nonzero_johnson_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) :
    let q : ℝ := Fintype.card F
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d := Fintype.card F ^ (k - 1) * (Fintype.card F - 1)
    (∀ x : {x : Fin k → F // x ≠ 0},
      hammingNorm (shortenedFirstOrderEncode F k x.val) = d) ∧
    (∀ x y : {x : Fin k → F // x ≠ 0}, x ≠ y →
      hammingDist (shortenedFirstOrderEncode F k x.val)
        (shortenedFirstOrderEncode F k y.val) = d) ∧
    ((d : ℝ) / M * (1 - 1 / M) = 2 * (d / M) - q / (q - 1) * (d / M) ^ 2) ∧
    (q - 1) / q < d / M := by
  obtain ⟨hq, hM, hd⟩ := johnson_shortenedFirstOrder_parameters F hk
  have h := johnson_eq_of_mul hq hM hM (by rw [hd]; ring)
  exact ⟨fun x => hammingNorm_shortenedFirstOrderEncode x.prop,
    fun _ _ hxy => hammingDist_shortenedFirstOrderEncode (fun h => hxy (Subtype.ext h)), h⟩

/-- Over an alphabet with more than two elements, no integer radius within the
ceiling gives exact Johnson equality for the nonzero shortened first-order
Reed–Muller codewords. -/
theorem shortenedFirstOrder_nonzero_johnson_ne_of_radius (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] {k e : ℕ} (hk : 0 < k) (hq₂ : 2 < Fintype.card F) :
    let q : ℝ := Fintype.card F
    let M : ℝ := Fintype.card {x : Fin k → F // x ≠ 0}
    let d : ℝ := ((Fintype.card F ^ (k - 1) * (Fintype.card F - 1) : ℕ) : ℝ)
    (e : ℝ) / M ≤ (q - 1) / q →
    d / M * (1 - 1 / M) ≠ 2 * (e / M) - q / (q - 1) * (e / M) ^ 2 := by
  dsimp only
  intro he heq
  obtain ⟨hq, hM, hd⟩ := johnson_shortenedFirstOrder_parameters F hk
  have hf := johnson_reflected_root hq hM hM (by rw [hd]; ring) he heq
  let q : ℝ := Fintype.card F
  let d : ℕ := Fintype.card F ^ (k - 1) * (Fintype.card F - 1)
  have hgap : q * e + 2 * (q - 1) = q * d := by
    dsimp only [q, d]
    linear_combination hf - 2 * hd
  have hq₂' : (2 : ℝ) < q := Nat.ofNat_lt_cast.mpr hq₂
  have hq₀ : 0 < q := by linarith
  have hed : e + 1 < d := by
    by_contra! hde
    have hde' : (d : ℝ) ≤ e + 1 := by exact_mod_cast hde
    nlinarith [mul_le_mul_of_nonneg_left hde' hq₀.le]
  have hde : (e : ℝ) + 2 ≤ d := by exact_mod_cast (show e + 2 ≤ d by omega)
  nlinarith [mul_le_mul_of_nonneg_left hde hq₀.le]

/-- For a binary field, the all-ones center gives exact Johnson equality at the
length minus the common weight of the nonzero shortened first-order Reed–Muller codewords. -/
theorem shortenedFirstOrder_nonzero_johnson_binary (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] {k : ℕ} (hk : 0 < k) (hq : Fintype.card F = 2) :
    let M := Fintype.card {x : Fin k → F // x ≠ 0}
    let d := Fintype.card F ^ (k - 1) * (Fintype.card F - 1)
    let e := M - d
    (∀ x : {x : Fin k → F // x ≠ 0},
      hammingDist (shortenedFirstOrderEncode F k x.val) (fun _ => 1) = e) ∧
    (e : ℝ) / M ≤ (2 - 1) / 2 ∧
    (d : ℝ) / M * (1 - 1 / M) = 2 * (e / (M : ℝ)) - 2 / (2 - 1) * (e / (M : ℝ)) ^ 2 := by
  obtain ⟨_, hM, hd⟩ := johnson_shortenedFirstOrder_parameters F hk
  let M := Fintype.card {x : Fin k → F // x ≠ 0}
  let d := Fintype.card F ^ (k - 1) * (Fintype.card F - 1)
  have hqR : (Fintype.card F : ℝ) = 2 := by exact_mod_cast hq
  have hd' : (2 : ℝ) * d = (M : ℝ) + 1 := by
    rw [hqR] at hd
    linarith only [hd]
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.cast_pos.mp hM)
  have hdM : d ≤ M := by
    exact_mod_cast (show (d : ℝ) ≤ M by linarith)
  refine ⟨fun x => ?_, johnson_binary_eq_of_params hM hM rfl hd' ?_⟩
  · rw [hammingDist_one_eq_card_sub_hammingNorm hq,
      hammingNorm_shortenedFirstOrderEncode x.prop]
  · exact Nat.cast_sub hdM

end Cslib.Code
