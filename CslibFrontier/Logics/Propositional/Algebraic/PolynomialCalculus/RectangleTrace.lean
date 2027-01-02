/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
import CslibFrontier.Foundations.BooleanAnalysis.GrobnerShattering
public import CslibFrontier.Computability.Communication.Lifting.Density

/-!
# Transferring a polynomial violation from an index rectangle

The signed kernel is inspired by the representative weights in §5.2 of
the 19 December 2026 manuscript *Explicit functions in P requiring
monotone circuits of size 2^Ω(n)* hosted by Sam McGuire.
We use a standard monomial of the ideal of a table set to choose the
weights. The functional need not be positive.

## Main definitions

* `cells` embeds the free rows into the table at the chosen addresses.

## Main results

* `exists_zero_of_dense` rules out a dense all-violation rectangle for
  bounded-range consequences with low-degree sections. Its proof transfers a
  constant diagonal on permitted tables to a derivation on the base cube.
* `exists_zero_of_tagged_sum` specializes to tagged local violations.

## References

* [Explicit functions in P requiring monotone circuits of size
  2^Ω(n)](https://shmcg.github.io/papers/explicit-monotone-lower-bounds.pdf), §5.2.
* [Mikša and Nordström, standard monomials][MiksaNordstrom2024]
-/

namespace Cslib.Logic.PL.PC.Rectangle

open Finset Cslib.BitString Cslib.BooleanAnalysis.GrobnerShattering Module
noncomputable section

variable {V I K : Type} [Field K]

variable [Fintype V] [DecidableEq V] {B : Finset (V → Bool)}
  {o : AdmissibleOrder V} {U : Finset V}

private theorem weights (h : IsStandard o (vanishingIdeal K B) U) :
    ∃ L : ((V → Bool) → K) →ₗ[K] K,
      L (monomial K U) = 1 ∧
      (∀ f g, (∀ y ∈ B, f y = g y) → L f = L g) ∧
      ∀ {d : ℕ} (f), f ∈ lowDegree K V d → d < #U → L f = 0 := by
  let L := ((monomialBasis K V).coord U).comp (normalForm o (vanishingIdeal K B))
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [show L (monomial K U) = _ from LinearMap.comp_apply _ _ _,
      normalForm_eq_self (monomial_mem_standardSpan h), ← monomialBasis_apply]
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]
  · intro f g agree
    have e : f - g ∈ vanishingIdeal K B := fun y hy => sub_eq_zero.mpr (agree y hy)
    exact congrArg ((monomialBasis K V).coord U) (normalForm_congr (o := o) e)
  · intro d f low small
    exact not_ne_iff.mp fun hn => small.not_ge
      (mem_lowDegree_iff_repr.mp
        (normalForm_mem_lowDegree (o := o) (I := vanishingIdeal K B) low) U hn)

omit [DecidableEq V] [Fintype V] in
private theorem average_mem [Finite V] (L : ((V → Bool) → K) →ₗ[K] K)
    (Q : (V → Bool) → (I → Bool) → K) (m : (V → Bool) → K)
    (A : Submodule K ((I → Bool) → K)) (h : ∀ y, Q y ∈ A) :
    (fun z => L (fun y => m y * Q y z)) ∈ A := by
  classical
  let _ := Fintype.ofFinite V
  have eq : (fun z => L (fun y => m y * Q y z)) =
      ∑ y, (m y * L (Pi.single y 1)) • Q y := by
    funext z
    let u (y : V → Bool) := m y * Q y z
    have hu : u = ∑ y, u y • (Pi.single y 1 : (V → Bool) → K) := by
      funext y
      simp [Pi.single_apply]
    change L u = _
    rw [hu, map_sum]
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold u
    ring
  rw [eq]
  exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (h y))

variable [Fintype I] [DecidableEq I] {e : I ↪ V}

private def kernel (K : Type) [Field K] (e : I ↪ V) (z : I → Bool) (y : V → Bool) : K :=
  ∏ i, (bitVal K (y (e i)) + (bitVal K (z i) - 1))

omit [DecidableEq V] [Fintype V] [DecidableEq I] in
private theorem kernel_zero (z : I → Bool) (y : V → Bool) (h : y ∘ e ≠ z) :
    kernel K e z y = 0 := by
  obtain ⟨i, ne⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  change y (e i) ≠ z i at ne
  cases hy : y (e i) <;> cases hz : z i <;> simp [hy, hz, bitVal] at *

omit [DecidableEq V] [Fintype V] in
private theorem expand (L : ((V → Bool) → K) →ₗ[K] K)
    (z : I → Bool) (h : (V → Bool) → K) :
    L (fun y => kernel K e z y * h y) =
      ∑ S : Finset I, (∏ i ∈ Sᶜ, (bitVal K (z i) - 1)) *
        L (fun y => monomial K (S.map e) y * h y) := by
  have eq : (fun y => kernel K e z y * h y) =
      ∑ S : Finset I, (∏ i ∈ Sᶜ, (bitVal K (z i) - 1)) •
        (fun y => monomial K (S.map e) y * h y) := by
    ext y
    rw [kernel, Fintype.prod_add, sum_mul]
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun S _ => ?_
    simp only [monomial, prod_map, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq, map_sum]
  exact sum_congr rfl fun _ _ => map_smul L _ _

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
private theorem kernel_one (L : ((V → Bool) → K) →ₗ[K] K)
    (top : L (monomial K (univ.map e)) = 1)
    (kill : ∀ {d : ℕ} (f), f ∈ lowDegree K V d → d < #(univ.map e) → L f = 0)
    (z : I → Bool) : L (kernel K e z) = 1 := by
  classical
  simpa only [mul_one] using (show L (fun y => kernel K e z y * 1) = 1 from by
    rw [expand, sum_eq_single univ]
    · simp [top]
    · intro S _ ne
      simp only [mul_one]
      rw [kill _ (monomial_mem_lowDegree le_rfl) (by
        rw [card_map, card_map]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ne⟩)), mul_zero]
    · simp)
variable {F : Set ((I → Bool) → K)} {a b d : ℕ}

omit [DecidableEq I] in
/-- Each row `Q y` is derivable on the base cube. For each fixed base
point the dependence on the table has degree at most `b` on `B` alone.
If the pointer monomial is standard, matching the selected entries cannot
make the diagonal identically one unless there is a refutation. -/
private theorem one_of_diagonal
    (std : IsStandard o (vanishingIdeal K B) (univ.map e))
    (Q : (V → Bool) → (I → Bool) → K)
    (der : ∀ y, Q y ∈ cubeDerivable F d)
    (low : ∀ y, Q y ∈ lowDegree K I a)
    (cols : ∀ z, ∃ h ∈ lowDegree K V b, ∀ y ∈ B, Q y z = h y)
    (room : a + b ≤ d)
    (diag : ∀ y ∈ B, Q y (y ∘ e) = 1) :
    (1 : (I → Bool) → K) ∈ cubeDerivable F d := by
  classical
  obtain ⟨L, top, agree, kill⟩ := weights std
  let c (S : Finset I) (z : I → Bool) :=
    L (fun y => monomial K (S.map e) y * Q y z)
  let r (S : Finset I) (z : I → Bool) := ∏ i ∈ Sᶜ, (bitVal K (z i) - 1)
  have he : (1 : (I → Bool) → K) = ∑ S, r S * c S := by
    funext z
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.one_apply]
    rw [← kernel_one L top kill z]
    refine Eq.trans (agree _ (fun y => kernel K e z y * Q y z) ?_) (expand L z _)
    intro y hy
    by_cases h : y ∘ e = z
    · rw [← h, diag y hy, mul_one]
    · rw [kernel_zero z y h, zero_mul]
  rw [he]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases small : #Sᶜ ≤ b
  · have lc : r S ∈ lowDegree K I (#Sᶜ * 1) := by
      have h := prod_mem_lowDegree Sᶜ (a := 1)
        (f := fun i => (fun z : I → Bool => bitVal K (z i)) - 1)
        (fun i _ => sub_mem (bitVal_mem_lowDegree i) (one_mem_lowDegree _))
      simpa only [show r S = ∏ i ∈ Sᶜ, ((fun z : I → Bool => bitVal K (z i)) - 1) from
        by ext z; simp [r, Finset.prod_apply]] using h
    exact mul_mem_cubeDerivable (average_mem L Q (monomial K (S.map e)) _ der)
      (average_mem L Q (monomial K (S.map e)) _ low) lc (by omega)
  · have hz : c S = 0 := by
      funext z
      obtain ⟨h, lh, eq⟩ := cols z
      refine (agree _ (monomial K (S.map e) * h)
        (fun y hy => by rw [Pi.mul_apply, eq y hy])).trans ?_
      apply kill _ (mul_mem_lowDegree (monomial_mem_lowDegree le_rfl) lh)
      rw [card_map, card_map, card_univ]
      have := card_add_card_compl S
      omega
    rw [hz, mul_zero]
    exact zero_mem _

open Cslib.Communication.Lifting
variable {n m D : ℕ} {U₀ : Finset (Fin n)} {X : Finset (Fin n → Fin m)} {r : ℝ}

/-- Select the addressed cell of each free row. -/
@[expose] public def cells (U : Finset (Fin n)) (x : Fin n → Fin m) : U ↪ (U × Fin m) :=
  ⟨fun i => (i, x i), fun _ _ h => (Prod.mk.inj h).1⟩

/-- A dense set of addresses and a large set of tables have a pointer
monomial that is standard on the tables, over any specified field. -/
private theorem standard_pointer (K : Type) [Field K] (o : AdmissibleOrder (U₀ × Fin m))
    (Y : Finset ((U₀ × Fin m) → Bool)) (hr : 0 < r) (hX : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ U₀, x i = x' i) (dense : IsDense r U₀ X)
    (large : (2 : ℝ) ^ (#U₀ * m) ≤ 2 ^ D * #Y) (space : 16 * #U₀ * (D + 1) ≤ r) :
    ∃ x ∈ X, IsStandard o (vanishingIdeal K Y) (univ.map (cells U₀ x)) := by
  classical
  let S := normalDownset o K Y
  let fill (T : Finset (U₀ × Fin m)) (i : Fin n) (j : Fin m) :=
    if hi : i ∈ U₀ then decide ((⟨i, hi⟩, j) ∈ T) else false
  have inj : Function.Injective fill := by
    intro T T' h
    ext p
    have he := congrFun (congrFun h p.1.val) p.2
    simpa [fill, p.1.property] using he
  have sz : (2 : ℝ) ^ (#U₀ * m) ≤ 2 ^ D * #(S.image fill) := by
    rw [card_image_of_injective _ inj]
    rwa [show #S = #Y from (normalDownset_card_and_interpolation o K Y).1]
  have outside : ∀ y ∈ S.image fill, ∀ y' ∈ S.image fill, ∀ i ∉ U₀, y i = y' i := by
    intro y hy z hz i hi
    obtain ⟨T, _, rfl⟩ := mem_image.mp hy
    obtain ⟨T', _, rfl⟩ := mem_image.mp hz
    simp [fill, hi]
  obtain ⟨x, hx, y, hy, hit⟩ := exists_forall_eq_of_isDense hr hX fixed dense outside sz space
    (fun _ _ => true)
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
  refine ⟨x, hx, ((mem_normalDownset_iff o K Y T).mp ht).subset ?_⟩
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_map.mp hp
  change (i, x i) ∈ T
  simpa [fill, i.property] using hit i i.property
omit [DecidableEq I] [Fintype I] in
private theorem nonzero_indicator {f : (I → Bool) → K} (A : Finset K)
    (low : f ∈ lowDegree K I a) (der : f ∈ cubeDerivable F d) (room : #A * a ≤ d) :
    1 - ∏ c ∈ A, (1 - c⁻¹ • f) ∈ cubeDerivable F d := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert c S hc ih =>
    rw [prod_insert hc]
    rw [card_insert_of_notMem hc, Nat.succ_mul] at room
    have l := prod_mem_lowDegree S (a := a) (f := fun u => 1 - u⁻¹ • f)
      (fun u _ => one_sub_mem_lowDegree (Submodule.smul_mem _ _ low))
    have step := Submodule.smul_mem (cubeDerivable F d) c⁻¹
      (mul_mem_cubeDerivable der low l (by omega))
    rw [sub_mul, one_mul, sub_sub_eq_add_sub, smul_mul_assoc, mul_comm f, add_sub_right_comm]
    exact add_mem (ih (by omega)) step

omit [DecidableEq I] [Fintype I] in
private theorem indicator_degree {f : (I → Bool) → K} (A : Finset K)
    (low : f ∈ lowDegree K I a) : 1 - ∏ c ∈ A, (1 - c⁻¹ • f) ∈ lowDegree K I (#A * a) :=
  one_sub_mem_lowDegree (prod_mem_lowDegree _ fun _ _ =>
    one_sub_mem_lowDegree (Submodule.smul_mem _ _ low))

omit [DecidableEq I] in
private theorem one_of_nonzero
    (std : IsStandard o (vanishingIdeal K B) (univ.map e))
    (Q : (V → Bool) → (I → Bool) → K) (A : Finset K)
    (der : ∀ y, Q y ∈ cubeDerivable F d)
    (low : ∀ y, Q y ∈ lowDegree K I a)
    (cols : ∀ z, ∃ h ∈ lowDegree K V b, ∀ y ∈ B, Q y z = h y)
    (room : #A * (a + b) ≤ d)
    (diag : ∀ y ∈ B, Q y (y ∘ e) ∈ A ∧ Q y (y ∘ e) ≠ 0) :
    (1 : (I → Bool) → K) ∈ cubeDerivable F d := by
  classical
  rw [Nat.mul_add] at room
  let P (y) := 1 - ∏ c ∈ A, (1 - c⁻¹ • Q y)
  refine one_of_diagonal std P (fun y => nonzero_indicator A (low y) (der y) (by omega))
    (fun y => indicator_degree A (low y)) ?_ room ?_
  · intro z
    obtain ⟨h, lh, eq⟩ := cols z
    exact ⟨_, indicator_degree A lh, fun y hy => by
      simp [P, Finset.prod_apply, eq y hy]⟩
  · intro y hy
    obtain ⟨mem, nz⟩ := diag y hy
    simp only [P, Pi.sub_apply, Pi.one_apply, Finset.prod_apply, Pi.smul_apply, smul_eq_mul]
    rw [prod_eq_zero mem (by simp [nz]), sub_zero]

/-- Every dense index rectangle has a zero of a bounded-range line under
the indicated section hypotheses. The number of base variables is the
number of free rows. The table-degree bound only has to hold on `Y`.
No threshold or communication bound is assumed for the line. -/
public theorem exists_zero_of_dense
    (Y : Finset ((U₀ × Fin m) → Bool)) (hr : 0 < r) (hX : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ U₀, x i = x' i) (dense : IsDense r U₀ X)
    (large : (2 : ℝ) ^ (#U₀ * m) ≤ 2 ^ D * #Y) (space : 16 * #U₀ * (D + 1) ≤ r)
    {G : Set ((U₀ → Bool) → K)} (hard : (1 : (U₀ → Bool) → K) ∉ cubeDerivable G d)
    (Q : (Fin n → Fin m) → ((U₀ × Fin m) → Bool) → (U₀ → Bool) → K)
    (A : (Fin n → Fin m) → Finset K)
    (bound : ∀ x ∈ X, ∀ y ∈ Y, Q x y (y ∘ cells U₀ x) ≠ 0 →
      Q x y (y ∘ cells U₀ x) ∈ A x)
    (der : ∀ x ∈ X, ∀ y, Q x y ∈ cubeDerivable G d)
    (low : ∀ x ∈ X, ∀ y, Q x y ∈ lowDegree K U₀ a)
    (cols : ∀ x ∈ X, ∀ z, ∃ h ∈ lowDegree K (U₀ × Fin m) b, ∀ y ∈ Y, Q x y z = h y)
    (room : ∀ x ∈ X, #(A x) * (a + b) ≤ d) :
    ∃ x ∈ X, ∃ y ∈ Y, Q x y (y ∘ cells U₀ x) = 0 := by
  classical
  by_contra! h
  obtain ⟨x, hx, std⟩ := standard_pointer K (.graded _) Y hr hX fixed dense large space
  exact hard (one_of_nonzero std (Q x) (A x) (der x hx) (low x hx) (cols x hx) (room x hx)
    (fun y hy => ⟨bound x hx y hy (h x hx y hy), h x hx y hy⟩))

/-- In the binary field, even an arbitrarily long sum of locally derivable
violations times data tags cannot be one on a dense rectangle. The tags may
depend on the address and can read both the table and the overwritten values.
For degree-three violations and affine tags one needs degree five. -/
public theorem exists_zero_of_tagged_sum {J : Type} (L : Finset J)
    (Y : Finset ((U₀ × Fin m) → Bool)) (hr : 0 < r) (hX : X.Nonempty)
    (fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ U₀, x i = x' i) (dense : IsDense r U₀ X)
    (large : (2 : ℝ) ^ (#U₀ * m) ≤ 2 ^ D * #Y) (space : 16 * #U₀ * (D + 1) ≤ r)
    {G : Set ((U₀ → Bool) → K)} (hard : (1 : (U₀ → Bool) → K) ∉ cubeDerivable G d)
    (binary : ∀ x : K, x ≠ 0 → x = 1)
    (fault : (Fin n → Fin m) → J → (U₀ → Bool) → K)
    (tag : (Fin n → Fin m) → J → ((U₀ × Fin m) → Bool) → (U₀ → Bool) → K)
    (input : ∀ x ∈ X, ∀ j ∈ L, fault x j ∈ G ∧ fault x j ∈ lowDegree K U₀ a)
    (row : ∀ x ∈ X, ∀ j ∈ L, ∀ y, tag x j y ∈ lowDegree K U₀ b)
    (col : ∀ x ∈ X, ∀ j ∈ L, ∀ z, (fun y => tag x j y z) ∈ lowDegree K (U₀ × Fin m) b)
    (room : a + b + b ≤ d) :
    ∃ x ∈ X, ∃ y ∈ Y, ∑ j ∈ L, tag x j y (y ∘ cells U₀ x) * fault x j (y ∘ cells U₀ x) = 0 := by
  classical
  let Q (x : Fin n → Fin m) (y : (U₀ × Fin m) → Bool) :=
    ∑ j ∈ L, tag x j y * fault x j
  have der (x) (hx : x ∈ X) (y) : Q x y ∈ cubeDerivable G d := by
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨mem, deg⟩ := input _ hx _ hj
    exact mul_mem_cubeDerivable (mem_cubeDerivable_of_mem mem
      (lowDegree_mono (by omega : a ≤ d) deg)) deg (row _ hx _ hj _) (by omega)
  have low (x) (hx : x ∈ X) (y) : Q x y ∈ lowDegree K U₀ (b + a) :=
    sum_mem_lowDegree _ fun j hj => mul_mem_lowDegree (row _ hx _ hj _) (input _ hx _ hj).2
  have cols (x) (hx : x ∈ X) (z) :
      ∃ h ∈ lowDegree K (U₀ × Fin m) b, ∀ y ∈ Y, Q x y z = h y := by
    refine ⟨∑ j ∈ L, fault x j z • (fun y => tag x j y z), sum_mem_lowDegree _
      (fun j hj => Submodule.smul_mem _ _ (col _ hx _ hj _)), ?_⟩
    intro y _
    simp [Q, Finset.sum_apply, mul_comm]
  obtain ⟨x, hx, y, hy, hit⟩ := exists_zero_of_dense Y hr hX fixed dense large space hard Q
    (fun _ => {1})
    (fun _ _ _ _ h => mem_singleton.mpr (binary _ h)) der low cols (fun _ _ => by simp; omega)
  exact ⟨x, hx, y, hy, by simpa [Q, Finset.sum_apply] using hit⟩

end
end Cslib.Logic.PL.PC.Rectangle
