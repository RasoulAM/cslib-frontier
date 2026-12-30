/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.Plotkin
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.LinearCombination

/-!
# Codes from columns of a fixed composition

Taking every column of a fixed composition makes the code invariant under
permutation of its rows. The resulting rows have a common Hamming weight,
and pairs of distinct rows have a common Hamming distance.
-/

public section

namespace Cslib.Code

open Finset

/-- Words with a prescribed count of each symbol. As a coordinate type this
indexes the columns in the fixed-composition construction. -/
abbrev CompositionColumn (I A : Type*) [Fintype I] [DecidableEq A] (count : A → ℕ) :=
  {x : I → A // ∀ a, #{i : I | x i = a} = count a}

namespace CompositionColumn

variable {I A : Type*} [Fintype I] [DecidableEq A] {count : A → ℕ}

noncomputable instance [Fintype A] : Fintype (CompositionColumn I A count) :=
  Fintype.ofFinite _

/-- The evaluation of a column at the given row. -/
def row (i : I) (w : CompositionColumn I A count) : A := w.val i

/-- The multiplicity of a letter across all the entries of a column. -/
theorem card_filter_row (w : CompositionColumn I A count) (a : A) :
    #{i : I | row i w = a} = count a := w.property a

/-- Permuting the rows preserves the composition of each column. -/
def perm (e : Equiv.Perm I) : Equiv.Perm (CompositionColumn I A count) where
  toFun w := ⟨fun i => row (e i) w, fun a =>
    (card_equiv (t := univ.filter fun i => row i w = a) e fun i => by
      simp only [mem_filter, mem_univ, true_and]).trans (card_filter_row w a)⟩
  invFun w := ⟨fun i => row (e.symm i) w, fun a =>
    (card_equiv (t := univ.filter fun i => row i w = a) e.symm fun i => by
      simp only [mem_filter, mem_univ, true_and]).trans (card_filter_row w a)⟩
  left_inv w := Subtype.ext (funext fun i => by simp only [row, Equiv.apply_symm_apply])
  right_inv w := Subtype.ext (funext fun i => by simp only [row, Equiv.symm_apply_apply])

/-- Column permutations are induced by row permutations. -/
theorem row_perm (e : Equiv.Perm I) (i : I) (w : CompositionColumn I A count) :
    row i (perm e w) = row (e i) w := by rfl

omit [Fintype I] in
private theorem exists_perm_two {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ e : Equiv.Perm I, e i = k ∧ e j = l := by
  let f := Function.Embedding.embFinTwo hij
  let g := Function.Embedding.embFinTwo hkl
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  exact ⟨e, he 0, he 1⟩

/-- Rows have a common Hamming weight by symmetry of the column ensemble. -/
theorem hammingNorm_row_eq [Zero A] [Fintype A] (i j : I) :
    hammingNorm (row (count := count) i) = hammingNorm (row (count := count) j) := by
  classical
  rw [hammingNorm, hammingNorm]
  refine card_equiv (perm (Equiv.swap i j)) fun w => ?_
  simp only [mem_filter, mem_univ, true_and, row_perm, Equiv.swap_apply_right]

/-- Any two pairs of distinct rows have equal Hamming distance. -/
theorem hammingDist_row_eq [Fintype A] {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l) :
    hammingDist (row (count := count) i) (row (count := count) j) =
      hammingDist (row (count := count) k) (row (count := count) l) := by
  classical
  obtain ⟨e, hi, hj⟩ := exists_perm_two hkl hij
  rw [hammingDist, hammingDist]
  refine card_equiv (perm e) fun w => ?_
  simp only [mem_filter, mem_univ, true_and, row_perm, hi, hj]

/-- Every histogram with the correct total has a realizing column. -/
theorem nonempty_of_sum_eq_card [Fintype A] (h : ∑ a, count a = Fintype.card I) :
    Nonempty (CompositionColumn I A count) := by
  classical
  let e : I ≃ (a : A) × Fin (count a) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simpa using h.symm)
  refine ⟨⟨fun i => (e i).1, fun a => ?_⟩⟩
  calc
    _ = #({x : (a : A) × Fin (count a) | x.1 = a} : Finset _) :=
      card_equiv e fun i => by simp only [mem_filter, mem_univ, true_and]
    _ = #(({a} : Finset A).sigma fun a => (univ : Finset (Fin (count a)))) := by
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_sigma, mem_singleton, and_true]
    _ = _ := by rw [card_sigma, sum_singleton, card_univ, Fintype.card_fin]

/-- If two letters occur in the prescribed composition, distinct rows are distinct
codewords. Row permutation sends the chosen pair to two coordinates showing
different symbols in a realizing column. -/
theorem row_injective [Fintype A] (h : ∑ a, count a = Fintype.card I)
    {a b : A} (hab : a ≠ b) (ha : 0 < count a) (hb : 0 < count b) :
    Function.Injective (row (I := I) (count := count)) := by
  classical
  obtain ⟨w⟩ := nonempty_of_sum_eq_card h
  obtain ⟨k, hk⟩ := card_pos.mp ((card_filter_row w a).symm ▸ ha)
  obtain ⟨l, hl⟩ := card_pos.mp ((card_filter_row w b).symm ▸ hb)
  have hkl : k ≠ l := fun e =>
    hab ((mem_filter.mp hk).2.symm.trans (e.symm ▸ (mem_filter.mp hl).2))
  intro i j hij
  by_contra! hn
  obtain ⟨e, hi, hj⟩ := exists_perm_two hn hkl
  apply hab
  have hpoint := congrFun hij (perm e w)
  rw [row_perm, row_perm, hi, hj, (mem_filter.mp hk).2, (mem_filter.mp hl).2] at hpoint
  exact hpoint

/-- Row weights count all nonzero entries in the array by columns. -/
theorem card_mul_hammingNorm_row [Fintype A] [Zero A] (i : I) :
    Fintype.card I * hammingNorm (row (count := count) i) =
      Fintype.card (CompositionColumn I A count) * ∑ a ∈ univ.erase 0, count a := by
  classical
  have hw (w : CompositionColumn I A count) :
      #{j : I | row j w ≠ 0} = ∑ a ∈ univ.erase 0, count a := by
    simpa only [card_filter_row, mem_erase, mem_univ, and_true] using
      (sum_card_fiberwise_eq_card_filter univ (univ.erase 0) (fun j => row j w)).symm
  calc
    _ = ∑ j : I, hammingNorm (row (count := count) j) := by
      rw [sum_congr rfl fun j _ => hammingNorm_row_eq j i, sum_const, card_univ, smul_eq_mul]
    _ = ∑ w : CompositionColumn I A count, #{j : I | row j w ≠ 0} := by
      simp only [hammingNorm, card_filter]
      exact sum_comm
    _ = _ := by rw [sum_congr rfl (fun w _ => hw w), sum_const, card_univ, smul_eq_mul]

/-- The common distance of distinct rows follows from counting disagreements
in every column. The equation is cleared of denominators. -/
theorem card_mul_pred_mul_hammingDist_row [Fintype A] {i j : I} (hij : i ≠ j) :
    Fintype.card I * (Fintype.card I - 1) *
      hammingDist (row (count := count) i) (row j) =
      Fintype.card (CompositionColumn I A count) * (Fintype.card I ^ 2 - ∑ a, count a ^ 2) := by
  classical
  have hrow (u : I) :
      ∑ v : I, hammingDist (row (count := count) u) (row v) =
        (Fintype.card I - 1) * hammingDist (row (count := count) i) (row j) := by
    rw [← sum_erase_add _ _ (mem_univ u), hammingDist_self, add_zero,
      sum_congr rfl (fun v hv => hammingDist_row_eq (ne_of_mem_erase hv).symm hij),
      sum_const, card_erase_of_mem (mem_univ u), card_univ, smul_eq_mul]
  have hcolumn (w : CompositionColumn I A count) :
      (∑ u : I, ∑ v : I, if row u w ≠ row v w then 1 else 0) =
        Fintype.card I ^ 2 - ∑ a, count a ^ 2 := by
    have hcomp (u : I) :
        (∑ v : I, if row u w ≠ row v w then 1 else 0) +
          (∑ v : I, if row u w = row v w then 1 else 0) = Fintype.card I := by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 1) (fun v _ => by
        by_cases h : row u w = row v w <;> simp [h]), sum_const, card_univ, smul_eq_mul, mul_one]
    have htotal := sum_congr rfl (fun u (_ : u ∈ (univ : Finset I)) => hcomp u)
    rw [sum_add_distrib, sum_sum_ite_eq_sum_card_filter_sq univ (fun i => row i w),
      sum_const, card_univ, smul_eq_mul, ← sq] at htotal
    simp only [card_filter_row] at htotal
    omega
  calc
    _ = ∑ u : I, ∑ v : I, hammingDist (row (count := count) u) (row v) := by
      rw [sum_congr rfl (fun u _ => hrow u), sum_const, card_univ, smul_eq_mul, mul_assoc]
    _ = ∑ w : CompositionColumn I A count, ∑ u : I, ∑ v : I,
        if row u w ≠ row v w then 1 else 0 := by
      simp only [hammingDist, card_filter]
      rw [sum_congr rfl fun u _ => sum_comm, sum_comm]
    _ = _ := by rw [sum_congr rfl (fun w _ => hcolumn w), sum_const, card_univ, smul_eq_mul]

/-- The exact distance double count, with the normalization factors interpreted in `ℝ`. -/
private theorem card_mul_pred_mul_hammingDist_row_real [Fintype A]
    (hsum : (∑ a, count a) = Fintype.card I)
    {i j : I} (hij : i ≠ j) :
    (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) *
        hammingDist (row (count := count) i) (row j) =
      (Fintype.card (CompositionColumn I A count) : ℝ) *
        ((Fintype.card I : ℝ) ^ 2 - ∑ a, (count a : ℝ) ^ 2) := by
  have hsqle : (∑ a, count a ^ 2) ≤ Fintype.card I ^ 2 := by
    rw [sq]
    calc
      _ ≤ ∑ a, Fintype.card I * count a := sum_le_sum fun a _ => by
        have ha : count a ≤ Fintype.card I :=
          hsum ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
        exact sq (count a) ▸ Nat.mul_le_mul_right (count a) ha
      _ = _ := by rw [← mul_sum, hsum]
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_mul_pred_mul_hammingDist_row (count := count) hij)
  have : Nonempty I := ⟨i⟩
  push_cast [Nat.cast_sub Fintype.card_pos, Nat.cast_sub hsqle] at h
  exact h

/-- Concatenate `u` repetitions of the columns of one composition and `v` of another.
The norms and pairwise distances add with those multiplicities. A positive number of
copies of an injective second family suffices to keep the combined rows distinct. -/
private theorem exists_repeatedRows [Fintype A] [Zero A] (count₀ count₁ : A → ℕ) (u v : ℕ)
    (hv : 0 < v) (hinj : Function.Injective (row (I := I) (count := count₁))) :
    let I₀ := CompositionColumn I A count₀
    let I₁ := CompositionColumn I A count₁
    ∃ encode : I → Fin (u * Fintype.card I₀ + v * Fintype.card I₁) → A,
      Function.Injective encode ∧
      (∀ i, hammingNorm (encode i) =
        u * hammingNorm (row (count := count₀) i) +
          v * hammingNorm (row (count := count₁) i)) ∧
      ∀ i j, hammingDist (encode i) (encode j) =
        u * hammingDist (row (count := count₀) i) (row j) +
          v * hammingDist (row (count := count₁) i) (row j) := by
  classical
  let I₀ := CompositionColumn I A count₀
  let I₁ := CompositionColumn I A count₁
  let V := (Fin u × I₀) ⊕ (Fin v × I₁)
  have hn : Fintype.card V = u * Fintype.card I₀ + v * Fintype.card I₁ := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  let e := (finCongr hn).symm.trans (Fintype.equivFin V).symm
  let combine (z₀ : I₀ → A) (z₁ : I₁ → A) : V → A :=
    Sum.elim (fun p => z₀ p.2) (fun p => z₁ p.2)
  have hcombine (z₀ w₀ : I₀ → A) (z₁ w₁ : I₁ → A) :
      hammingDist (combine z₀ z₁ ∘ e) (combine w₀ w₁ ∘ e) =
        u * hammingDist z₀ w₀ + v * hammingDist z₁ w₁ := by
    have he : hammingDist (combine z₀ z₁ ∘ e) (combine w₀ w₁ ∘ e) =
        hammingDist (combine z₀ z₁) (combine w₀ w₁) := by
      rw [hammingDist, hammingDist]
      exact card_equiv e fun _ => by
        simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
    rw [he, hammingDist_sum_type]
    change hammingDist (fun p : Fin u × I₀ => z₀ p.2) (fun p => w₀ p.2) +
      hammingDist (fun p : Fin v × I₁ => z₁ p.2) (fun p => w₁ p.2) = _
    rw [Cslib.ForMathlib.hammingDist_prod_type, Cslib.ForMathlib.hammingDist_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨fun i => combine (row i) (row i) ∘ e, ?_, ?_, fun i j => hcombine _ _ _ _⟩
  · intro i j heq
    apply hinj
    funext w
    let p : V := .inr (⟨0, hv⟩, w)
    have h := congrFun heq (e.symm p)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, combine, p, Sum.elim_inr] using h
  · intro i
    have hz : combine 0 0 ∘ e = 0 := by
      funext j
      change combine 0 0 (e j) = 0
      cases e j <;> rfl
    have h := hcombine (row i) 0 (row i) 0
    rw [hz, hammingDist_zero_right, hammingDist_zero_right, hammingDist_zero_right] at h
    exact h

/-- A composition with at least two occupied symbols has distinct rows.
If every count is smaller than the total, removing any occupied symbol leaves
another occupied symbol. -/
private theorem row_injective_of_lt [Fintype A] (hI : 0 < Fintype.card I)
    (hsum : (∑ a, count a) = Fintype.card I) (hlt : ∀ a, count a < Fintype.card I) :
    Function.Injective (row (I := I) (count := count)) := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ hI.ne')
  have hrest : (∑ c ∈ univ.erase a, count c) ≠ 0 := by
    have he := sum_erase_add univ count (mem_univ a)
    exact fun hz => (hlt a).ne (by simpa only [hz, zero_add, hsum] using he)
  obtain ⟨b, hb, hbne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
  exact row_injective hsum (ne_of_mem_erase hb).symm
    (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hbne)

/-- A composition of `M` with `r` nonzero letters, each nonzero letter occurring at most `s + 1`
times, whose sum of squared counts has the balanced value determined by `M`, `r` and `s`. -/
theorem exists_composition_sum_sq [Fintype A] [Zero A] {M r s : ℕ} (hrM : r ≤ M)
    (hlo : (Fintype.card A - 1) * s ≤ r)
    (hhi : r ≤ (Fintype.card A - 1) * (s + 1)) :
    ∃ b : A → ℕ,
      (∑ a, b a) = M ∧
      (∑ a ∈ (univ : Finset A).erase 0, b a) = r ∧
      (∑ a, (b a : ℝ) ^ 2) =
        ((M : ℝ) - r) ^ 2 + (2 * (s : ℝ) + 1) * r -
          ((Fintype.card A : ℝ) - 1) * (s + 1) * s ∧
      b 0 = M - r ∧ ∀ a ≠ 0, b a ≤ s + 1 := by
  let U := (univ : Finset A).erase 0
  have hU : U.card = Fintype.card A - 1 := by
    simp [U]
  have hUA : (U.card : ℝ) = (Fintype.card A : ℝ) - 1 := by
    rw [hU, Nat.cast_sub Fintype.card_pos]
    norm_num
  let e := r - U.card * s
  have he : e ≤ U.card := by
    dsimp [e]
    rw [← hU, mul_add, mul_one] at hhi
    omega
  obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq he
  let b : A → ℕ := fun a => if a = 0 then M - r else s + if a ∈ T then 1 else 0
  have hb0 : b 0 = M - r := ite_eq_left rfl
  have hb (a : A) (ha : a ∈ U) : b a = s + if a ∈ T then 1 else 0 :=
    ite_eq_right (ne_of_mem_erase ha)
  have hind : (∑ a ∈ U, if a ∈ T then 1 else 0) = T.card := by
    rw [← card_filter]
    congr 1
    ext a
    exact mem_filter.trans (and_iff_right_of_imp fun h => hTU h)
  have hs : (∑ a ∈ U, b a) = r := by
    rw [sum_congr rfl hb, sum_add_distrib, sum_const, smul_eq_mul, hind, hT]
    exact Nat.add_sub_of_le (hU ▸ hlo)
  refine ⟨b, ?_, hs, ?_, hb0, ?_⟩
  · rw [← sum_erase_add _ _ (mem_univ 0), hs, hb0]
    exact Nat.add_sub_of_le hrM
  · rw [← sum_erase_add _ _ (mem_univ 0), hb0, Nat.cast_sub hrM]
    have hsq (a : A) (ha : a ∈ U) :
        (b a : ℝ) ^ 2 = (2 * (s : ℝ) + 1) * (b a : ℝ) -
          ((s : ℝ) + 1) * s := by
      rw [hb a ha]
      by_cases h : a ∈ T <;> simp only [h, ite_true, ite_false, Nat.cast_add, Nat.cast_one,
        Nat.cast_zero] <;> ring
    rw [sum_congr rfl hsq, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hUA,
      ← Nat.cast_sum, hs]
    ring
  · intro a ha
    rw [hb a (mem_erase.mpr ⟨ha, mem_univ _⟩)]
    split <;> omega

/-- Mix two column compositions in relative proportions `u` and `v`. Repeating each
family by the size of the other realizes those proportions. Weighted nonzero counts
give the relative weight, and weighted squared counts give the relative distance. -/
theorem exists_equidistant_rows_of_composition_mix [Fintype A] [Zero A]
    {u v : ℕ} (hv : 0 < v)
    {b₀ b₁ : A → ℕ} (hsum₀ : (∑ c, b₀ c) = Fintype.card I)
    (hsum₁ : (∑ c, b₁ c) = Fintype.card I) (hlt : ∀ a, b₁ a < Fintype.card I)
    {θ δ : ℝ}
    (hw : (u : ℝ) * ((∑ a ∈ univ.erase 0, b₀ a : ℕ) : ℝ) +
        (v : ℝ) * ((∑ a ∈ univ.erase 0, b₁ a : ℕ) : ℝ) =
      ((u : ℝ) + v) * ((Fintype.card I : ℝ) * θ))
    (hd : (u : ℝ) * ((Fintype.card I : ℝ) ^ 2 - ∑ a, (b₀ a : ℝ) ^ 2) +
        (v : ℝ) * ((Fintype.card I : ℝ) ^ 2 - ∑ a, (b₁ a : ℝ) ^ 2) =
      ((u : ℝ) + v) * ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * δ)) :
    ∃ (n : ℕ) (encode : I → Fin n → A),
      0 < n ∧ Function.Injective encode ∧
      (∀ i, (hammingNorm (encode i) : ℝ) = θ * n) ∧
      ∀ i j, i ≠ j → (hammingDist (encode i) (encode j) : ℝ) = δ * n := by
  classical
  have hI : 1 < Fintype.card I := by
    by_contra! h
    have hz : (∑ c, b₁ c) = 0 := sum_eq_zero fun c _ => by have := hlt c; omega
    have := hlt 0
    omega
  let M := Fintype.card I
  let D : ℝ := (M : ℝ) * ((M : ℝ) - 1)
  have hM₂ : (2 : ℝ) ≤ M := by exact_mod_cast hI
  have hDpos : 0 < D := mul_pos (by positivity) (by linarith only [hM₂])
  let I₀ := CompositionColumn I A b₀
  let I₁ := CompositionColumn I A b₁
  let c₀ := Fintype.card I₀
  let c₁ := Fintype.card I₁
  have hcard (b : A → ℕ) (hb : (∑ c, b c) = M) :
      0 < Fintype.card (CompositionColumn I A b) :=
    Fintype.card_pos_iff.mpr
      (CompositionColumn.nonempty_of_sum_eq_card hb)
  have hc₀ : 0 < c₀ := hcard b₀ hsum₀
  have hc₁ : 0 < c₁ := hcard b₁ hsum₁
  let n := (u * c₁) * c₀ + (v * c₀) * c₁
  have hn : n = (u + v) * (c₀ * c₁) := by
    dsimp only [n]
    ring
  obtain ⟨T, hT, hTweight, hTdist⟩ := CompositionColumn.exists_repeatedRows
    b₀ b₁ (u * c₁) (v * c₀) (Nat.mul_pos hv hc₀) (row_injective_of_lt (by omega) hsum₁ hlt)
  -- Apply the same weighted double count to distance from zero and between rows.
  have hnormalized {l l₀ l₁ d t₀ t₁ t : ℝ} (hd : d ≠ 0)
      (hl : l = (u : ℝ) * c₁ * l₀ + (v : ℝ) * c₀ * l₁)
      (h₀ : d * l₀ = (c₀ : ℝ) * t₀) (h₁ : d * l₁ = (c₁ : ℝ) * t₁)
      (ht : (u : ℝ) * t₀ + (v : ℝ) * t₁ = ((u : ℝ) + v) * (d * t)) :
      l = t * n := by
    apply mul_left_cancel₀ hd
    rw [hl, hn]
    push_cast
    linear_combination (u : ℝ) * c₁ * h₀ + (v : ℝ) * c₀ * h₁ + (c₀ : ℝ) * c₁ * ht
  have hweight (i : I) : (hammingNorm (T i) : ℝ) = θ * n := by
    have h₀ := CompositionColumn.card_mul_hammingNorm_row (count := b₀) i
    have h₁ := CompositionColumn.card_mul_hammingNorm_row (count := b₁) i
    refine hnormalized (show (M : ℝ) ≠ 0 by positivity)
      (l₀ := hammingNorm (row (count := b₀) i))
      (l₁ := hammingNorm (row (count := b₁) i)) ?_ ?_ ?_ hw
    · exact_mod_cast hTweight i
    · exact_mod_cast h₀
    · exact_mod_cast h₁
  have hdist (i j : I) (hij : i ≠ j) : (hammingDist (T i) (T j) : ℝ) = δ * n := by
    refine hnormalized hDpos.ne' ?_ (card_mul_pred_mul_hammingDist_row_real hsum₀ hij)
      (card_mul_pred_mul_hammingDist_row_real hsum₁ hij) hd
    exact_mod_cast hTdist i j
  refine ⟨n, T, ?_, hT, hweight, hdist⟩
  rw [hn]
  exact mul_pos (by omega) (mul_pos hc₀ hc₁)

end CompositionColumn

open scoped BigOperators

/-- The histogram that assigns the same positive count to each nonzero
letter and fills the remaining positions with zeros. -/
def balancedComposition (A : Type*) [Fintype A] [Zero A] [DecidableEq A]
    (M r : ℕ) (a : A) : ℕ :=
  if a = 0 then M - (Fintype.card A - 1) * r else r

/-- Roth's balanced-column code attains the Johnson bound. Its coordinate
type exhausts the prescribed columns, one per word of the composition.
The two cleared double counts specialize to the usual relative distance
form of the Johnson equality. [Roth2006], Problem 4.25, pp. 128–129. -/
theorem balancedComposition_attains_johnson (A : Type*) [Fintype A] [Zero A] [DecidableEq A]
    {M r : ℕ} (hq : 2 ≤ Fintype.card A) (hr : 0 < r)
    (hm : Fintype.card A * r ≤ M) :
    let b := balancedComposition A M r
    let n := Fintype.card (CompositionColumn (Fin M) A b)
    Function.Injective (CompositionColumn.row (I := Fin M) (count := b)) ∧
      0 < n ∧ ∃ e d : ℕ,
        (∀ i : Fin M, hammingNorm (CompositionColumn.row (count := b) i) = e) ∧
        (∀ i j : Fin M, i ≠ j →
          hammingDist (CompositionColumn.row (count := b) i)
            (CompositionColumn.row (count := b) j) = d) ∧
        (e : ℝ) / n = ((Fintype.card A - 1 : ℝ) * r) / M ∧
        0 < (e : ℝ) / n ∧ (e : ℝ) / n ≤ (Fintype.card A - 1 : ℝ) / Fintype.card A ∧
        (d : ℝ) / n * (1 - 1 / M) = 2 * (e / (n : ℝ)) -
          (Fintype.card A : ℝ) / (Fintype.card A - 1) * (e / (n : ℝ)) ^ 2 := by
  classical
  let b := balancedComposition A M r
  let Z := M - (Fintype.card A - 1) * r
  let Q := Fintype.card A - 1
  let S := Q * r
  let n := Fintype.card (CompositionColumn (Fin M) A b)
  have hM : 2 ≤ M := hq.trans ((Nat.le_mul_of_pos_right _ hr).trans hm)
  have hQ : 0 < Q := Nat.sub_pos_of_lt hq
  have hRS : S + r ≤ M := by
    dsimp [S, Q]
    calc
      _ = (Fintype.card A - 1 + 1) * r := by rw [add_mul, one_mul]
      _ ≤ M := by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card A)] using hm
  have hSZ : S + Z = M := Nat.add_sub_of_le (by omega : S ≤ M)
  have hZ : 0 < Z := by omega
  have hb0 : b 0 = Z := ite_eq_left rfl
  have hbr (a : A) (ha : a ≠ 0) : b a = r := ite_eq_right ha
  have hsc : ∑ a ∈ (univ : Finset A).erase 0, b a = S := by
    rw [sum_congr rfl (g := fun _ => r) (fun a ha => hbr a (ne_of_mem_erase ha)),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
  have htotal : ∑ a, b a = Fintype.card (Fin M) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : A)), hb0, hsc, Fintype.card_fin]
    exact (add_comm _ _).trans hSZ
  have hsq : ∑ a, b a ^ 2 = Z ^ 2 + Q * r ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : A)), hb0,
      sum_congr rfl (g := fun _ => r ^ 2) (fun a ha => congrArg (· ^ 2)
        (hbr a (ne_of_mem_erase ha))), sum_const, card_erase_of_mem (mem_univ _),
      card_univ, smul_eq_mul]
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hrow : Function.Injective (CompositionColumn.row (I := Fin M) (count := b)) :=
    CompositionColumn.row_injective htotal ha.symm (hb0.symm ▸ hZ) ((hbr a ha).symm ▸ hr)
  have : Nonempty (CompositionColumn (Fin M) A b) :=
    CompositionColumn.nonempty_of_sum_eq_card htotal
  have hn : 0 < n := Fintype.card_pos
  let i : Fin M := ⟨0, by omega⟩
  let j : Fin M := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let e := hammingNorm (CompositionColumn.row (count := b) i)
  let d := hammingDist (CompositionColumn.row (count := b) i) (CompositionColumn.row j)
  have hW := CompositionColumn.card_mul_hammingNorm_row (count := b) i
  rw [Fintype.card_fin, hsc] at hW
  change M * e = n * S at hW
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hSc : (S : ℝ) = (Q : ℝ) * r := Nat.cast_mul _ _
  have hQc : (Q : ℝ) = (Fintype.card A : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ Fintype.card A))
  have hW' : (M : ℝ) * e = (n : ℝ) * S := by exact_mod_cast hW
  have hWe : (e : ℝ) / n = (S : ℝ) / M := by
    rw [div_eq_div_iff hn'.ne' hM'.ne', mul_comm (e : ℝ), mul_comm (S : ℝ)]
    exact hW'
  have hθ : (e : ℝ) / n = ((Fintype.card A - 1 : ℝ) * r) / M := by
    rwa [hSc, hQc] at hWe
  have hθ₀ : 0 < (e : ℝ) / n := by
    rw [hWe, hSc]
    exact div_pos (mul_pos hQ' (Nat.cast_pos.mpr hr)) hM'
  have hθle : (e : ℝ) / n ≤ (Fintype.card A - 1 : ℝ) / Fintype.card A := by
    have hq' : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmr : (Fintype.card A : ℝ) * r ≤ M := by exact_mod_cast hm
    rw [hθ, ← hQc, div_le_div_iff₀ hM' hq']
    nlinarith [mul_le_mul_of_nonneg_left hmr hQ'.le]
  refine ⟨hrow, hn, e, d, fun u => CompositionColumn.hammingNorm_row_eq u i,
    fun u v huv => CompositionColumn.hammingDist_row_eq huv hij, hθ, hθ₀, hθle, ?_⟩
  have hD' := CompositionColumn.card_mul_pred_mul_hammingDist_row_real
    htotal hij
  have hsqr : (∑ a, (b a : ℝ) ^ 2) = (Z : ℝ) ^ 2 + Q * r ^ 2 := by exact_mod_cast hsq
  rw [Fintype.card_fin, hsqr] at hD'
  have hSZ' : (S : ℝ) + Z = M := by exact_mod_cast hSZ
  have hnD : (d : ℝ) / n * (1 - 1 / M) =
      ((M : ℝ) ^ 2 - ((Z : ℝ) ^ 2 + Q * r ^ 2)) / M ^ 2 := by
    field_simp [hM'.ne', hn'.ne']
    linear_combination hD'
  rw [hWe, hnD, ← hQc, hSc]
  have hqreal : (Fintype.card A : ℝ) = (Q : ℝ) + 1 := by linarith
  rw [hqreal, ← hSZ', hSc]
  have hnz : (Q : ℝ) * r + Z ≠ 0 := by simpa only [← hSc, hSZ'] using hM'.ne'
  field_simp [hnz, hQ'.ne']
  ring

end Cslib.Code
