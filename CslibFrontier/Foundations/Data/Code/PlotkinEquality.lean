/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Griesmer
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Foundations.Data.Code.GriesmerReedMuller
import CslibFrontier.Foundations.Data.Code.LinearWeight
import CslibFrontier.Foundations.Data.Code.Plotkin
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Equality in the Plotkin bound

The Plotkin bound controls relative distance in terms of code and alphabet size.
Equality forces all distances between distinct words to coincide and places
a divisibility condition on the size of the code. For linear codes the
divisibility condition determines the possible lengths.
-/

public section

namespace Cslib.Code

open Finset

section Alphabet

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- The Plotkin bound on relative distance, [Roth2006], Chapter 4,
Problem 4.23(4), p. 128. -/
theorem relative_distance_le_plotkin {C : Finset (ι → α)} {d : ℕ}
    (hC : 1 < C.card) (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α))) :
    (d : ℝ) / Fintype.card ι ≤
      (1 - 1 / (Fintype.card α : ℝ)) / (1 - 1 / (C.card : ℝ)) := by
  classical
  obtain ⟨x, _, y, _, hxy⟩ := one_lt_card.mp hC
  obtain ⟨i, _⟩ := Function.ne_iff.mp hxy
  let : Nonempty ι := ⟨i⟩
  let : Nonempty α := ⟨x i⟩
  have hupper := card_mul_sum_sum_hammingDist_add_le (T := (univ : Finset ι)) (C := C)
    (fun _ _ _ _ i hi => (hi (mem_univ i)).elim)
  rw [card_univ] at hupper
  have hlow := card_mul_card_sub_one_mul_le_sum_sum_hammingDist hd
  have h := (Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card α) hlow) _).trans hupper
  let q : ℝ := Fintype.card α
  let M : ℝ := C.card
  let n : ℝ := Fintype.card ι
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast Fintype.card_pos (α := α)
  have hM : 1 < M := by
    dsimp only [M]
    exact_mod_cast hC
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := ι)
  have hcleared : q * (M * (M - 1) * d) + n * M ^ 2 ≤ q * (n * M ^ 2) := by
    have h' : (↑(Fintype.card α * (C.card * (C.card - 1) * d) +
        Fintype.card ι * C.card ^ 2 : ℕ) : ℝ) ≤
          ↑(Fintype.card α * (Fintype.card ι * C.card ^ 2)) := Nat.cast_le.mpr h
    push_cast [Nat.cast_sub hC.le] at h'
    exact h'
  have hineq : q * (M - 1) * d ≤ (q - 1) * n * M := by
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans hM)).mp
    nlinarith only [hcleared]
  have hM' : 0 < M - 1 := sub_pos.mpr hM
  change (d : ℝ) / n ≤ (1 - 1 / q) / (1 - 1 / M)
  rw [show (1 - 1 / q) / (1 - 1 / M) = (q - 1) * M / (q * (M - 1)) by
    have hM'' : 1 - 1 / M ≠ 0 :=
      (sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans hM)).mpr (by simpa using hM))).ne'
    field_simp [hq.ne', (zero_lt_one.trans hM).ne', hM'.ne', hM'']]
  apply (div_le_div_iff₀ hn (mul_pos hq hM')).mpr
  nlinarith only [hineq]

omit [DecidableEq α] in
/-- If the Plotkin bound is achieved with at least two codewords, the number of
other codewords divides the length times the number of other symbols,
[Roth2006], Chapter 4, Problem 4.23(6), p. 128. -/
theorem card_sub_one_dvd_of_plotkin_eq {C : Finset (ι → α)} {d : ℕ}
    (hC : 1 < C.card)
    (hEq : Fintype.card α * (C.card - 1) * d =
      (Fintype.card α - 1) * Fintype.card ι * C.card) :
    C.card - 1 ∣ Fintype.card ι * (Fintype.card α - 1) := by
  have hcoprime : Nat.Coprime (C.card - 1) C.card :=
    (Nat.coprime_self_sub_left (Nat.one_le_of_lt hC)).mpr (Nat.coprime_one_left _)
  apply hcoprime.dvd_of_dvd_mul_right
  refine ⟨Fintype.card α * d, ?_⟩
  calc
    Fintype.card ι * (Fintype.card α - 1) * C.card =
        (Fintype.card α - 1) * Fintype.card ι * C.card := by ring
    _ = Fintype.card α * (C.card - 1) * d := hEq.symm
    _ = (C.card - 1) * (Fintype.card α * d) := by ring

omit [DecidableEq α] in
/-- A code that meets the Plotkin bound has at most
`1 + n * (q - 1)` words, [Roth2006], Chapter 4, Problem 4.23(6), p. 128. -/
theorem card_le_of_plotkin_eq {C : Finset (ι → α)} {d : ℕ}
    (hEq : Fintype.card α * (C.card - 1) * d =
      (Fintype.card α - 1) * Fintype.card ι * C.card) :
    C.card ≤ 1 + Fintype.card ι * (Fintype.card α - 1) := by
  classical
  rcases le_or_gt C.card 1 with hC | hC
  · exact hC.trans (Nat.le_add_right _ _)
  have hnq : 1 < Fintype.card α ^ Fintype.card ι := by
    rw [← Fintype.card_fun]
    exact hC.trans_le (card_le_univ C)
  have hn : 0 < Fintype.card ι := by
    by_contra! h
    simp [show Fintype.card ι = 0 by omega] at hnq
  have hq : 0 < Fintype.card α - 1 := by
    by_contra! h
    exact hnq.not_ge (by simpa only [one_pow] using
      Nat.pow_le_pow_left (show Fintype.card α ≤ 1 by omega) (Fintype.card ι))
  have hle := Nat.le_of_dvd (Nat.mul_pos hn hq) (card_sub_one_dvd_of_plotkin_eq hC hEq)
  omega

/-- The repetition code over an alphabet of size at least two has distance `n`
and achieves the Plotkin bound, [Roth2006], Chapter 4, Problem 4.23(5a), p. 128. -/
theorem plotkin_eq_constantCode [Nonempty ι] [Nontrivial α] :
    let C := open scoped Classical in univ.image (fun a : α => fun _ : ι => a)
    minDist (C : Set (ι → α)) = Fintype.card ι ∧
      Fintype.card α * (C.card - 1) * Fintype.card ι =
        (Fintype.card α - 1) * Fintype.card ι * C.card := by
  classical
  let f : α → (ι → α) := fun a _ => a
  have hf : Function.Injective f := fun _ _ h => congrFun h (Classical.arbitrary ι)
  have hcard : (univ.image f).card = Fintype.card α := by
    rw [card_image_of_injective _ hf, card_univ]
  have hd (a b : α) (hab : a ≠ b) : hammingDist (f a) (f b) = Fintype.card ι := by
    simp [hammingDist, f, hab]
  change minDist (↑(univ.image f) : Set (ι → α)) = _ ∧ _
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne α
    simpa only [hd a b hab] using
      minDist_le_hammingDist (mem_image_of_mem f (mem_univ a))
        (mem_image_of_mem f (mem_univ b)) (fun he => hab (hf he))
  · refine le_minDist_iff.mpr fun x hx y hy hxy => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [hd a b (fun he => hxy (congrArg f he))]
  · rw [hcard]
    ring

/-- A code meeting the Plotkin bound is equidistant,
[Roth2006], Chapter 4, Problem 4.23(9), p. 128. -/
theorem hammingDist_eq_of_plotkin_eq {C : Finset (ι → α)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α)))
    (hEq : Fintype.card α * (C.card - 1) * d =
      (Fintype.card α - 1) * Fintype.card ι * C.card)
    {x y : ι → α} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    hammingDist x y = d := by
  classical
  obtain ⟨i, _⟩ := Function.ne_iff.mp hxy
  let : Nonempty α := ⟨x i⟩
  have hle : d ≤ hammingDist x y := Nat.cast_le.mp (le_minDist_iff.mp hd x hx y hy hxy)
  by_contra! hne
  have hlt := lt_of_le_of_ne hle hne.symm
  have hstrict : (∑ x' ∈ C, ∑ y' ∈ C, if x' = y' then 0 else d) <
      ∑ x' ∈ C, ∑ y' ∈ C, hammingDist x' y' := by
    have hpair (x' y' : ι → α) (hx' : x' ∈ C) (hy' : y' ∈ C) :
        (if x' = y' then 0 else d) ≤ hammingDist x' y' := by
      by_cases h : x' = y'
      · simp [h]
      · rw [ite_eq_right h]
        exact Nat.cast_le.mp (le_minDist_iff.mp hd x' hx' y' hy' h)
    refine sum_lt_sum (fun x' hx' => sum_le_sum (fun y' hy' => hpair x' y' hx' hy')) ⟨x, hx, ?_⟩
    refine sum_lt_sum (fun y' hy' => hpair x y' hx hy') ⟨y, hy, ?_⟩
    rwa [ite_eq_right hxy]
  have hsum (x' : ι → α) (hx' : x' ∈ C) :
      (∑ y' ∈ C, if x' = y' then 0 else d) = (C.card - 1) * d := by
    rw [← sum_erase_add _ _ hx', ite_eq_left rfl, add_zero, sum_congr rfl fun y' hy' =>
      ite_eq_right (ne_of_mem_erase hy').symm, sum_const, smul_eq_mul, card_erase_of_mem hx']
  rw [sum_congr rfl hsum, sum_const, smul_eq_mul] at hstrict
  have hupper := card_mul_sum_sum_hammingDist_add_le (T := (univ : Finset ι)) (C := C)
    (fun _ _ _ _ i hi => (hi (mem_univ i)).elim)
  rw [card_univ] at hupper
  have hq : 0 < Fintype.card α := Fintype.card_pos
  have he : Fintype.card α * (C.card * ((C.card - 1) * d)) + Fintype.card ι * C.card ^ 2 =
      Fintype.card α * (Fintype.card ι * C.card ^ 2) := by
    zify [show 1 ≤ Fintype.card α from hq] at hEq ⊢
    linear_combination (C.card : ℤ) * hEq
  have hsl := Nat.mul_lt_mul_of_pos_left hstrict hq
  omega

end Alphabet

/-- A linear code of positive dimension meeting the Plotkin bound has length
a multiple of the projective simplex length, [Roth2006], Chapter 4,
Problem 4.23(7), p. 128. -/
private theorem simplex_length_dvd_of_plotkin_eq {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) {d : ℕ}
    (hk : 0 < Module.finrank F C)
    (hEq : Fintype.card F * (Fintype.card F ^ Module.finrank F C - 1) * d =
      (Fintype.card F - 1) * Fintype.card ι * Fintype.card F ^ Module.finrank F C) :
    Fintype.card (SimplexPoint F (Module.finrank F C)) ∣ Fintype.card ι := by
  classical
  let S := (univ : Finset (ι → F)).filter (· ∈ C)
  have hcard : S.card = Fintype.card F ^ Module.finrank F C := by
    rw [← Fintype.card_subtype]
    exact Module.card_eq_pow_finrank (K := F)
  have hS : 1 < S.card := by
    rw [hcard]
    exact one_lt_pow₀ Fintype.one_lt_card hk.ne'
  have h := card_sub_one_dvd_of_plotkin_eq hS (by rw [hcard]; exact hEq)
  rw [hcard, ← card_simplexPoint_mul] at h
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card) h

/-- A positive-dimensional linear code meeting the Plotkin bound has length
a positive integer times the projective simplex length, [Roth2006], Chapter 4,
Problem 4.23(7), p. 128. -/
theorem exists_length_eq_mul_of_plotkin_eq {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) {d : ℕ}
    (hEq : Fintype.card F * (Fintype.card F ^ Module.finrank F C - 1) * d =
      (Fintype.card F - 1) * Fintype.card ι * Fintype.card F ^ Module.finrank F C) :
    ∃ l : ℕ, 0 < l ∧
      Fintype.card ι = l * Fintype.card (SimplexPoint F (Module.finrank F C)) := by
  classical
  rcases (Module.finrank F C).eq_zero_or_pos with h0 | hk
  · have hq : Fintype.card F - 1 ≠ 0 := (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
    rw [h0, pow_zero, Nat.sub_self, mul_zero, zero_mul, mul_one, eq_comm, mul_eq_zero] at hEq
    exact ⟨1, one_pos, by rw [h0, card_simplexPoint, range_zero, sum_empty, mul_zero,
      hEq.resolve_left hq]⟩
  obtain ⟨l, hl⟩ := simplex_length_dvd_of_plotkin_eq C hk hEq
  have hlength := C.finrank_le
  rw [Module.finrank_pi_fintype] at hlength
  simp only [Module.finrank_self, sum_const, smul_eq_mul, mul_one, card_univ] at hlength
  have hl' : 0 < l := by
    by_contra! hn
    simp [show l = 0 by omega] at hl
    omega
  exact ⟨l, hl', hl.trans (mul_comm _ _)⟩

/-- A full-support equidistant linear code attains the Plotkin bound,
[Roth2006], Chapter 4, Problem 4.23(10), p. 128. -/
theorem plotkin_eq_of_fullSupport_of_equidistant {ι F : Type*} [Fintype ι]
    [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) [Fintype C] {d : ℕ}
    (hC : ∀ i, ∃ c : C, c.val i ≠ 0)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y = d) :
    Fintype.card F * (Fintype.card C - 1) * d =
      (Fintype.card F - 1) * Fintype.card ι * Fintype.card C := by
  classical
  have hd' (c : C) (hc : c ≠ 0) : hammingNorm c.val = d := by
    rw [← hammingDist_zero_right]
    exact hd _ c.property 0 C.zero_mem (fun h => hc (Subtype.ext h))
  have hsum : ∑ c : C, hammingNorm c.val = (Fintype.card C - 1) * d := by
    rw [← sum_erase_add _ _ (mem_univ (0 : C)), show hammingNorm (0 : C).val = 0 from
      hammingNorm_zero, add_zero, sum_congr rfl (fun _ hc => hd' _ (ne_of_mem_erase hc)),
      sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
  calc
    Fintype.card F * (Fintype.card C - 1) * d =
        Fintype.card F * ∑ c : C, hammingNorm c.val := by rw [hsum, mul_assoc]
    _ = _ := (card_mul_sum_hammingNorm_of_fullSupport C hC).trans (by ring)

private theorem plotkin_eq_simplexParameters {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 0 < k) :
    Fintype.card F * (Fintype.card F ^ k - 1) * Fintype.card F ^ (k - 1) =
      (Fintype.card F - 1) * Fintype.card (SimplexPoint F k) * Fintype.card F ^ k := by
  have hp : Fintype.card F * Fintype.card F ^ (k - 1) = Fintype.card F ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  conv_lhs =>
    rw [mul_right_comm, hp, ← card_simplexPoint_mul]
  ring

/-- The simplex code achieves the Plotkin bound, [Roth2006], Chapter 4,
Problem 4.23(5b), p. 128. -/
theorem plotkin_eq_simplexCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 0 < k) :
    let C := simplexCode F k
    ∃ d : ℕ, minDist (C : Set (SimplexPoint F k → F)) = d ∧
      Fintype.card F * (Nat.card C - 1) * d =
        (Fintype.card F - 1) * Fintype.card (SimplexPoint F k) * Nat.card C := by
  exact ⟨_, minDist_simplexCode hk, by
    rw [Module.natCard_eq_pow_finrank (K := F), finrank_simplexCode, Nat.card_eq_fintype_card]
    exact plotkin_eq_simplexParameters (F := F) hk⟩

/-- The first-order Reed–Muller code shortened at zero achieves the Plotkin
bound, [Roth2006], Chapter 4, Problem 4.23(5c), p. 128. -/
theorem plotkin_eq_shorten_reedMuller_firstOrder (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 0 < k) :
    let C := shortenLinear (reedMuller F k 1)
      (Function.Embedding.subtype fun x : Fin k → F => x ≠ 0)
    ∃ d : ℕ, minDist (C : Set ({x : Fin k → F // x ≠ 0} → F)) = d ∧
      Fintype.card F * (Nat.card C - 1) * d = (Fintype.card F - 1) *
        Fintype.card {x : Fin k → F // x ≠ 0} * Nat.card C := by
  obtain ⟨hrank, hdist⟩ := finrank_and_minDist_shorten_reedMuller_firstOrder F hk
  refine ⟨_, hdist, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := F), hrank, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin]
  have hp : Fintype.card F * Fintype.card F ^ (k - 1) = Fintype.card F ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
  rw [← hp]
  ring

/-- Repeating each simplex coordinate `l` times gives a dimension-`k` code of
the length allowed by the Plotkin equality condition,
[Roth2006], Chapter 4, Problem 4.23(8), p. 128. -/
theorem exists_finrank_minDist_plotkin_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ (C : Submodule F (Fin l × SimplexPoint F k → F)) (d : ℕ),
      Module.finrank F C = k ∧ minDist (C : Set (Fin l × SimplexPoint F k → F)) = d ∧
      Fintype.card F * (Nat.card C - 1) * d =
        (Fintype.card F - 1) * (l * Fintype.card (SimplexPoint F k)) * Nat.card C := by
  let L : (Fin k → F) →ₗ[F] (Fin l × SimplexPoint F k → F) :=
    { toFun := fun x i => simplexEncode F k x i.2
      map_add' := fun x y => funext fun i => congrFun ((simplexEncode F k).map_add x y) i.2
      map_smul' := fun c x => funext fun i => congrFun ((simplexEncode F k).map_smul c x) i.2 }
  have hL : Function.Injective L := fun x y h => simplexEncode_injective F k
    (funext fun p => congrFun h (⟨0, hl⟩, p))
  have hweight (x : Fin k → F) (hx : x ≠ 0) :
      hammingNorm (L x) = l * Fintype.card F ^ (k - 1) := by
    rw [← hammingDist_zero_right, Cslib.ForMathlib.hammingDist_prod_type]
    change (∑ _ : Fin l, hammingDist (simplexEncode F k x) 0) = _
    rw [hammingDist_zero_right, hammingNorm_simplexEncode hx, sum_const, smul_eq_mul,
      card_univ, Fintype.card_fin]
  have hrank : Module.finrank F L.range = k := by
    rw [LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun]
  refine ⟨L.range, l * Fintype.card F ^ (k - 1), hrank, le_antisymm ?_ ?_, ?_⟩
  · let x : Fin k → F := Pi.single ⟨0, hk⟩ 1
    have hx : x ≠ 0 := fun h => by simpa [x] using congrFun h ⟨0, hk⟩
    have hxL : L x ≠ 0 := fun h => hx (hL (h.trans L.map_zero.symm))
    simpa only [hammingDist_zero_right, hweight x hx] using
      minDist_le_hammingDist (C := (L.range : Set _)) (LinearMap.mem_range_self L x)
        L.range.zero_mem hxL
  · refine (le_minDist_iff_hammingNorm _).mpr ?_
    rintro _ ⟨x, rfl⟩ hxL
    have hx : x ≠ 0 := fun h => hxL (h ▸ L.map_zero)
    rw [hweight x hx]
  · rw [Module.natCard_eq_pow_finrank (K := F), hrank, Nat.card_eq_fintype_card]
    calc
      _ = l * (Fintype.card F * (Fintype.card F ^ k - 1) * Fintype.card F ^ (k - 1)) := by ring
      _ = _ := by rw [plotkin_eq_simplexParameters (F := F) hk]; ring

end Cslib.Code
