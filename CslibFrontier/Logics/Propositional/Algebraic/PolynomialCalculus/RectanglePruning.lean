/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Lifting
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.RectangleTrace
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SignedTerm
import CslibFrontier.Computability.Communication.Operations
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Pruning expressions on dense table sets

Each signed term has a set of required table bits. Overwriting one
selected bit per touched block can repair at most one mismatch in that
block. A common list of terms can thus be shortened on a large subset of
Bob's tables simultaneously for all choices of addresses and output bits.

## Main definitions

* `PC.SignedTerm` specifies a signed table pattern.
* `Expansion` expresses a column as a sum of local contributions.

## Main results

* `two_pow_lt_of_polynomial_reasons` gives a conditional triangle-DAG
  size bound from the section and expansion conditions. Its proof trades
  the table degree requirement in `exists_zero_of_dense` for the logarithm
  of the number of patterns, the table deficiency and the number of repairs.

## References

The trace argument uses the dense index setting of
[GargGoosKamathSokolov2020].
-/

namespace Cslib.Logic.PL.PC.Rectangle

open Finset Cslib.BitString Cslib.Communication.Lifting

variable {V K : Type} [Fintype V] {a b d D s t : ℕ}

open scoped Classical in
private noncomputable def near (T : SignedTerm V) (a : ℕ) : Finset (V → Bool) :=
  {y : V → Bool | #{i ∈ T.support | y i ≠ T.bits i} ≤ a}

private theorem few_near (T : SignedTerm V) (big : 3 * (a + t) ≤ #T.support) :
    (#(near T a) : ℝ) * 2 ^ t ≤ 2 ^ Fintype.card V := by
  classical
  let w (i : V) (x : Bool) : ℝ :=
    if i ∈ T.support then (if x = T.bits i then 4/3 else 2/3) else 1
  have total : ∑ y : V → Bool, ∏ i, w i (y i) = 2 ^ Fintype.card V := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) w]
    have h (i : V) : ∑ x, w i x = 2 := by
      by_cases hi : i ∈ T.support <;> cases he : T.bits i <;>
        norm_num [w, hi, he, Fintype.sum_bool]
    simp only [h, prod_const, card_univ]
  rw [← total]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (near T a)) (by
    intro y _ _
    apply prod_nonneg
    intro i _
    unfold w
    split_ifs <;> norm_num))
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun y hy => ?_
  have hm := (mem_filter.mp hy).2
  have factor : (∏ i, w i (y i)) =
      (4 / 3 : ℝ) ^ #T.support / 2 ^ #{i ∈ T.support | y i ≠ T.bits i} := by
    let g (i) := if y i = T.bits i then (4/3 : ℝ) else 2/3
    have e : (∏ i, w i (y i)) = ∏ i ∈ T.support, g i := by
      simp only [w, ← prod_filter, filter_mem_eq_inter, univ_inter, g]
    rw [e, eq_div_iff (by positivity)]
    have r : (2 : ℝ) ^ #{i ∈ T.support | y i ≠ T.bits i} =
        ∏ i ∈ T.support, if y i ≠ T.bits i then (2 : ℝ) else 1 := by
      rw [← prod_filter, prod_const]
    rw [r, ← prod_mul_distrib]
    apply prod_eq_pow_card
    intro i _
    by_cases h : y i = T.bits i <;> norm_num [g, h]
  rw [factor, le_div_iff₀ (by positivity), ← pow_add]
  calc
    _ ≤ (2 : ℝ) ^ (a + t) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ ((4 / 3 : ℝ) ^ 3) ^ (a + t) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) big

private theorem prune (M : Finset (SignedTerm V)) (few : #M ≤ 2 ^ s)
    (Y : Finset (V → Bool)) (large : (2 : ℝ) ^ Fintype.card V ≤ 2 ^ D * #Y) (a : ℕ) :
    ∃ B ⊆ Y, (2 : ℝ) ^ Fintype.card V ≤ 2 ^ (D+1) * #B ∧
      ∀ T ∈ M, ∀ y ∈ B, y ∈ near T a → #T.support ≤ 3 * (a + (D + 1 + s)) := by
  classical
  let L := 3 * (a + (D + 1 + s))
  let bad := M.filter fun T => L < #T.support
  let E := bad.biUnion fun T => near T a
  have sm : (#bad : ℝ) ≤ 2 ^ s := by exact_mod_cast (card_filter_le _ _).trans few
  have le : (#E : ℝ) * 2 ^ (D + 1 + s) ≤ 2 ^ s * 2 ^ Fintype.card V := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le)
      (by positivity)) ?_
    rw [Nat.cast_sum, sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => (2 : ℝ) ^ Fintype.card V) ?_) ?_
    · exact fun T ht => few_near T (mem_filter.mp ht).2.le
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right sm (by positivity)
  have he : (#E : ℝ) * 2 ^ (D+1) ≤ 2 ^ Fintype.card V := by
    rw [pow_add _ (D+1), ← mul_assoc, mul_comm ((2 : ℝ)^s)] at le
    exact le_of_mul_le_mul_right le (by positivity)
  refine ⟨Y \ E, sdiff_subset, ?_, ?_⟩
  · have cnt : (#Y : ℝ) ≤ #(Y \ E) + (#E : ℝ) :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s := Y) (t := E))
    rw [pow_succ] at he ⊢
    linarith [mul_le_mul_of_nonneg_left cnt (by positivity : 0 ≤ (2 : ℝ)^D)]
  · intro T ht y hy h
    exact le_of_not_gt fun gt => (mem_sdiff.mp hy).2
      (mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨ht, gt⟩, h⟩)

variable [Field K]

/-- A common set of patterns for the columns. Each contribution has
degree at most its width and can be nonzero only within `a` mismatches.
A literal product after overwriting up to `a` cells has this property. -/
@[expose] public def Expansion (M : Finset (SignedTerm V)) (a : ℕ) (f : (V → Bool) → K) :=
  ∃ h : SignedTerm V → (V → Bool) → K, f = ∑ T ∈ M, h T ∧
    ∀ T ∈ M, h T ∈ lowDegree K V (#T.support) ∧
      ∀ y, h T y ≠ 0 → #{i ∈ T.support | y i ≠ T.bits i} ≤ a

private theorem truncate {M : Finset (SignedTerm V)} {Y : Finset (V → Bool)}
    (keep : ∀ T ∈ M, ∀ y ∈ Y, y ∈ near T a → #T.support ≤ t)
    {f : (V → Bool) → K} (ex : Expansion M a f) :
    ∃ g ∈ lowDegree K V t, ∀ y ∈ Y, f y = g y := by
  classical
  obtain ⟨h, rfl, local'⟩ := ex
  refine ⟨∑ T ∈ M, if #T.support ≤ t then h T else 0,
    sum_mem_lowDegree _ (fun T ht => ?_), ?_⟩
  · split
    · exact lowDegree_mono ‹_› (local' _ ht).1
    · exact zero_mem _
  · intro y hy
    simp only [Finset.sum_apply]
    apply sum_congr rfl
    intro T ht
    split
    · rfl
    · rename_i hbig
      exact not_ne_iff.mp fun hn => hbig (keep T ht y hy
        (mem_filter.mpr ⟨mem_univ _, (local' _ ht).2 y hn⟩))
variable {n m : ℕ} {U : Finset (Fin n)} {X : Finset (Fin n → Fin m)} {r : ℝ}

/-- A sparse, bounded-range polynomial consequence cannot be violated
on a dense rectangle. A common pattern list of size at most `2^s`
allows table degree `3(a+D+1+s)`, regardless of initial term widths.
The permitted number of repairs is `a` and the base degree is `b`. -/
private theorem exists_zero_of_sparse
    (Y : Finset ((U × Fin m) → Bool)) (hr : 0 < r) (hX : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ U, x i = x' i) (dense : IsDense r U X)
    (large : (2 : ℝ) ^ (#U * m) ≤ 2 ^ D * #Y) (space : 16 * #U * (D + 1 + 1) ≤ r)
    {G : Set ((U → Bool) → K)} (hard : (1 : (U → Bool) → K) ∉ cubeDerivable G d)
    (Q : (Fin n → Fin m) → ((U × Fin m) → Bool) → (U → Bool) → K)
    (A : (Fin n → Fin m) → Finset K)
    (bound : ∀ x ∈ X, ∀ y ∈ Y, Q x y (y ∘ cells U x) ≠ 0 →
      Q x y (y ∘ cells U x) ∈ A x)
    (der : ∀ x ∈ X, ∀ y, Q x y ∈ cubeDerivable G d)
    (low : ∀ x ∈ X, ∀ y, Q x y ∈ lowDegree K U b)
    (M : Finset (SignedTerm (U × Fin m))) (few : #M ≤ 2 ^ s)
    (cols : ∀ x ∈ X, ∀ z, Expansion M a (fun y => Q x y z))
    (room : ∀ x ∈ X, #(A x) * (b + 3 * (a + (D + 1 + s))) ≤ d) :
    ∃ x ∈ X, ∃ y ∈ Y, Q x y (y ∘ cells U x) = 0 := by
  have eq : Fintype.card (U × Fin m) = #U * m := by simp
  obtain ⟨B, sub, big, keep⟩ := prune M few Y (D := D) (by rwa [eq]) a
  rw [eq] at big
  obtain ⟨x, hx, y, hy, hit⟩ := exists_zero_of_dense B hr hX fixed dense big
    (by simpa only [Nat.cast_add, Nat.cast_one] using space) hard Q A
    (fun x hx y hy => bound x hx y (sub hy)) der low
    (fun x hx z => truncate keep (cols x hx z)) room
  exact ⟨x, hx, y, sub hy, hit⟩

/-- Flatten only the unfixed rows of a table. -/
@[expose] public def freeTable (U : Finset (Fin n)) (y : Fin n → Fin m → Bool) :
    (U × Fin m) → Bool := fun p => y p.1 p.2

/-- A polynomial reason for a leaf. On the rectangle, the answer implies
nonvanishing on the diagonal. Overwriting the selected cells by logical
bits gives derivable functions of bounded degree. The field, the system of
equations and the two degree budgets may depend on the answer and rectangle.
The nonzero values used to certify the answer can vary with the address x. -/
@[expose] public def PolynomialReason (box : DenseBox m U D)
    (R : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (a b d s : ℕ) (G : Set ((U → Bool) → L))
      (Q : (Fin n → Fin m) → ((U × Fin m) → Bool) → (U → Bool) → L)
      (A : (Fin n → Fin m) → Finset L) (M : Finset (SignedTerm (U × Fin m))),
    (1 : (U → Bool) → L) ∉ cubeDerivable G d ∧
    (∀ x ∈ box.X, ∀ y, Q x y ∈ cubeDerivable G d ∧ Q x y ∈ lowDegree L U b) ∧
    (∀ x ∈ box.X, ∀ z, Expansion M a (fun y => Q x y z)) ∧
    #M ≤ 2 ^ s ∧ (∀ x ∈ box.X, #(A x) * (b + 3 * (a + (D + 1 + s))) ≤ d) ∧
    ∀ x ∈ box.X, ∀ y ∈ box.Y, R x y →
      let u := freeTable U y
      Q x u (u ∘ cells U x) ∈ A x ∧ Q x u (u ∘ cells U x) ≠ 0

/-- A valid polynomial reason rules out an entirely accepting rectangle. -/
public theorem PolynomialReason.escape {box : DenseBox m U D}
    {R : (Fin n → Fin m) → (Fin n → Fin m → Bool) → Prop} (h : PolynomialReason box R) :
    ∃ x ∈ box.X, ∃ y ∈ box.Y, ¬ R x y := by
  classical
  obtain ⟨L, _, a, b, d, s, G, Q, A, M, hard, sections, cols, few, room, diag⟩ := h
  have inj : Set.InjOn (freeTable (m := m) U) (box.Y : Set _) := by
    intro y hy z hz eq
    funext i j
    by_cases hi : i ∈ U
    · exact congrFun eq (⟨i, hi⟩, j)
    · exact congrFun (box.bob y hy z hz i hi) j
  let Y := box.Y.image (freeTable U)
  have size : (2 : ℝ) ^ (#U * m) ≤ 2 ^ D * #Y := by
    rw [show #Y = _ from card_image_of_injOn inj]
    exact box.large
  by_contra! h
  have full (x) (hx : x ∈ box.X) (y) (hy : y ∈ Y) :
      Q x y (y ∘ cells U x) ∈ A x ∧ Q x y (y ∘ cells U x) ≠ 0 := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact diag x hx z hz (h x hx z hz)
  obtain ⟨x, hx, y, hy, zero⟩ := exists_zero_of_sparse Y box.pos box.nonempty box.alice
    box.dense size box.space hard Q A (fun x hx y hy _ => (full x hx y hy).1)
    (fun x hx y => (sections x hx y).1) (fun x hx y => (sections x hx y).2)
    M few cols room
  exact (full x hx y hy).2 zero

/-- Exponential triangle-DAG lower bound from polynomial reasons on the
rectangles consistent with a Duplicator strategy. A constant answer on
an entire gadget fiber is unnecessary. -/
public theorem two_pow_lt_of_polynomial_reasons {w q nodes : ℕ} {O : Type}
    {φ : CNF (Fin n)} (S : CNF.DuplicatorStrategy φ (w + 1))
    (hn : 2 ≤ n) (hq : 1 ≤ q) (size : q ≤ n) (pebbles : q ≤ w + 1)
    {R : (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n))) →
      (Fin n → Fin (2 ^ (1000 * Nat.clog 2 n)) → Bool) → O → Prop}
    (reasons : ∀ o σ T, S.Mem σ T → #T ≤ q / 46 →
      ∀ box : DenseBox (2 ^ (1000 * Nat.clog 2 n)) Tᶜ (40 * Nat.clog 2 n * q),
      (∀ x ∈ box.X, ∀ y ∈ box.Y, ∀ i ∈ T, ind x y i = σ i) →
      PolynomialReason box (fun x y => R x y o))
    (dag : TriangleDag R nodes) :
    2 ^ (Nat.clog 2 n * q) < nodes :=
  two_pow_lt_triangleDag_of_denseBox S hn hq size pebbles
    (fun o σ T mem card box pins => (reasons o σ T mem card box pins).escape) dag

open Cslib.Communication

-- A total, nonconstant search problem. At n=2 and q=1 no coordinate is
-- pinned at a leaf. Each answer has a different one-literal system.
example :
    let m := 2 ^ (1000 * Nat.clog 2 2)
    let R := fun (x : Fin 2 → Fin m) (y : Fin 2 → Fin m → Bool) (c : Bool) => ind x y 0 = c
    (∃ s, Nonempty (TriangleDag R s)) ∧ ∀ s, TriangleDag R s → 2 < s := by
  classical
  intro m R
  constructor
  · let f := fun (x : Fin 2 → Fin m) (y : Fin 2 → Fin m → Bool) => ind x y 0
    have le := Protocol.ecomplexityFun_le_clog_card_succ f
    obtain ⟨P, eq, _⟩ := (Protocol.ecomplexityFun_le_iff
      (k := Nat.clog 2 (Fintype.card (Fin 2 → Fin m)) + 1)).mp (by push_cast; exact le)
    let D : DagProtocol (Fin 2 → Fin m) (Fin 2 → Fin m → Bool) Bool 1 :=
      ⟨fun _ => P.map fun c => some (.inr c), .inl 0⟩
    have sol : D.Solves R Set.univ Set.univ := by
      refine ⟨fun x _ y _ => by simp [D], ?_⟩
      intro i x _ y _ z e
      simp only [D, Protocol.run_map, eq, Option.some.injEq] at e
      subst z
      exact show f x y = f x y from rfl
    obtain ⟨s, dag, _⟩ := DagProtocol.Solves.exists_triangleDag sol (le_refl D.depth)
    exact ⟨s, ⟨dag⟩⟩
  intro s dag
  let S : CNF.DuplicatorStrategy ([] : CNF (Fin 2)) (0+1) :=
    ⟨fun _ T => #T ≤ 1, ⟨fun _ => false, ∅, by simp⟩, fun h => h,
      fun h sub => (card_le_card sub).trans h,
      fun {_ d} _ lt i => ⟨_, fun _ _ => rfl, (card_insert_le i d).trans lt⟩, by simp⟩
  suffices 2 ^ (Nat.clog 2 2 * 1) < s by exact this
  refine two_pow_lt_of_polynomial_reasons S (by decide) (by decide) (by decide)
    (by decide) ?_ dag
  intro c σ T _ small box _
  let i : ↥(Tᶜ) := ⟨0, mem_compl.mpr (by
    have : T = ∅ := card_eq_zero.mp (by omega)
    simp [this])⟩
  let p := fun z : ↥(Tᶜ) → Bool => bitVal ℚ (z i) - bitVal ℚ (!c)
  let t : SignedTerm (↥(Tᶜ) × Fin m) := ⟨∅, fun _ => false⟩
  refine ⟨ℚ, inferInstance, 0, 1, 248, 0, {p}, fun _ _ => p, fun _ => {1,-1}, {t},
    ?_, ?_, ?_, by simp, ?_, ?_⟩
  · have zero := PC.cubeDerivable_le (F := {p}) (k := 248)
      (M := LinearMap.ker (LinearMap.proj (fun _ : ↥(Tᶜ) => !c)))
      (by rintro _ rfl _; simp [p]) (by
        intro j g h _
        simp only [LinearMap.mem_ker, LinearMap.proj_apply] at h ⊢
        simp [h])
    intro h
    simpa using zero h
  · have low : p ∈ lowDegree ℚ _ 1 :=
      sub_mem (bitVal_mem_lowDegree i) (const_mem_lowDegree _ _)
    exact fun _ _ _ => ⟨mem_cubeDerivable_of_mem rfl (lowDegree_mono (by decide) low), low⟩
  · exact fun _ _ z => ⟨fun _ _ => p z, by simp, by simp [t, const_mem_lowDegree]⟩
  · intro _ _
    norm_num [show Nat.clog 2 2 = 1 by decide]
  · intro x _ y _ h
    change y 0 (x 0) = c at h
    change bitVal ℚ (y 0 (x 0)) - bitVal ℚ (!c) ∈ _ ∧
      bitVal ℚ (y 0 (x 0)) - bitVal ℚ (!c) ≠ 0
    cases c <;> norm_num [h, bitVal]

end Cslib.Logic.PL.PC.Rectangle
