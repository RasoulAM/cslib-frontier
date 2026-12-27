/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Laser.Core
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ZeroOut
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueOps
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.ProductFormEntropy
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import Mathlib.Tactic.LinearCombination

/-!
# Symmetrization: the laser method without penalty

The laser method without penalty ([Le Gall][LeGall2014], arXiv:1401.7714v1, Theorem 4.1 with
`Γ_S(P) = 0`) follows from the bound `h + ∑_s P(s) v(s)` for `h` at most each marginal entropy
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_isTight`) applied to the
symmetrization `S = T ⊗ T^C ⊗ T^{C²}` and the distribution `P' = P ⊗ P^C ⊗ P^{C²}` on its
blocks. Le Gall's proof (arXiv:1401.7714v1, Appendix A.3) also passes to `t ⊗ t_C ⊗ t_{C²}`;
the split into an unsymmetrized bound and this reduction is this library's own route.

* `S` is tight for the weights `a(i) + M b(j) + M² c(l)` and their rotations, for large `M`;
* the blocks of `S` are `T_{s₁} ⊗ T_{s₂}^C ⊗ T_{s₃}^{C²}`, with value bounds
  `v(s₁) + v(s₂) + v(s₃)`;
* each marginal of `P'` is the product of the three marginals of `P`, so all three have entropy
  `H(P₁) + H(P₂) + H(P₃)`;
* `P'` keeps the zero-penalty condition, by subadditivity of entropy: a distribution on the
  blocks of `S` with the marginals of `P'` splits into three distributions on the blocks of `T`
  with the marginals of `P`.

A lower bound `3w` on `log₂ V_ρ(S)` gives the lower bound `w` on `log₂ V_ρ(T)`
(`Cslib.Tensor.LeLogValue.of_cycSym`), which gives
`(H(P₁) + H(P₂) + H(P₃)) / 3 + ∑_s P(s) v(s) ≤ log₂ V_ρ(T)`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.laserMethodZeroPenalty`).

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.isTight_cycSym`: the symmetrization of a
  tight tensor is tight.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_of_zeroPenalty`: the laser method
  without penalty over every commutative ring, for types in any universe.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.laserMethodZeroPenalty`: the same, as the
  statement `LaserMethodZeroPenalty K`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], arXiv:1401.7714v1,
  §4.1, Theorem 4.1, and Appendix A.3
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

open Finset Cslib.Tensor Cslib.Probability.PMF

section PMFProd

variable {α β γ δ : Type*}

/-- The product of two distributions. -/
private noncomputable def pprod (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind fun a => q.map (a, ·)

private theorem pprod_apply (p : PMF α) (q : PMF β) (a : α) (b : β) :
    pprod p q (a, b) = p a * q b :=
  bind_map_prodMk_apply p (fun _ => q) (a, b)

private theorem map_prodMap_pprod (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (pprod p q).map (Prod.map f g) = pprod (p.map f) (q.map g) := by
  simp only [pprod, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  rfl

private theorem map_fst_pprod (p : PMF α) (q : PMF β) : (pprod p q).map Prod.fst = p :=
  map_fst_bind_pair p fun _ => q

private theorem map_snd_pprod (p : PMF α) (q : PMF β) : (pprod p q).map Prod.snd = q :=
  map_snd_bind_pair_const p q

/-- A distribution on triples whose image under `Prod.map f₁ (Prod.map f₂ f₃)` is a product
has the factors as the images of its components. -/
private theorem map_comp_eq_of_map_prodMap_eq {α₁ α₂ α₃ : Type*} {Q : PMF (α × β × γ)}
    {f₁ : α → α₁} {f₂ : β → α₂} {f₃ : γ → α₃} {p₁ : PMF α₁} {p₂ : PMF α₂} {p₃ : PMF α₃}
    (h : Q.map (Prod.map f₁ (Prod.map f₂ f₃)) = pprod p₁ (pprod p₂ p₃)) :
    Q.map (f₁ ∘ Prod.fst) = p₁ ∧ Q.map (f₂ ∘ Prod.fst ∘ Prod.snd) = p₂ ∧
      Q.map (f₃ ∘ Prod.snd ∘ Prod.snd) = p₃ := by
  have e₁ : (Q.map (Prod.map f₁ (Prod.map f₂ f₃))).map Prod.fst = p₁ := by
    rw [h, map_fst_pprod]
  have e₂ : ((Q.map (Prod.map f₁ (Prod.map f₂ f₃))).map Prod.snd).map Prod.fst = p₂ := by
    rw [h, map_snd_pprod, map_fst_pprod]
  have e₃ : ((Q.map (Prod.map f₁ (Prod.map f₂ f₃))).map Prod.snd).map Prod.snd = p₃ := by
    rw [h, map_snd_pprod, map_snd_pprod]
  simp only [PMF.map_comp] at e₁ e₂ e₃
  exact ⟨e₁, e₂, e₃⟩

/-- Subadditivity of entropy for three components. -/
private theorem entropy_le_three [Finite α] [Finite β] [Finite γ] (Q : PMF (α × β × γ)) :
    entropy Q ≤ entropy (Q.map Prod.fst) + entropy (Q.map (Prod.fst ∘ Prod.snd)) +
      entropy (Q.map (Prod.snd ∘ Prod.snd)) := by
  have h₁ := entropy_le_entropy_map_fst_add_entropy_map_snd Q
  have h₂ := entropy_le_entropy_map_fst_add_entropy_map_snd (Q.map Prod.snd)
  rw [PMF.map_comp, PMF.map_comp] at h₂
  linarith

end PMFProd

/-- `M ∣ x` and `|x| < M` force `x = 0`; the base-`M` digits of a sum are unique. -/
private theorem eq_of_add_mul_eq {M u u' w w' : ℤ} (hu : |u - u'| < M)
    (h : u + M * w = u' + M * w') : u = u' ∧ w = w' := by
  have hM : 0 < M := lt_of_le_of_lt (abs_nonneg _) hu
  have hdvd : M ∣ u - u' := ⟨w' - w, by linear_combination h⟩
  have huu : u = u' := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hu)
  subst huu
  exact ⟨rfl, mul_left_cancel₀ hM.ne' (by linarith)⟩

/-- Weights in base `M`: if the differences of `f` and of `g` are below `M` in absolute value,
then `(x, y, z) ↦ f x + M g y + M² h z` is injective for injective `f`, `g`, `h`. -/
private theorem injective_base {A B C : Type*} {f : A → ℤ} {g : B → ℤ} {h : C → ℤ} {M : ℤ}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfM : ∀ x x', |f x - f x'| < M) (hgM : ∀ y y', |g y - g y'| < M) :
    Function.Injective fun p : A × B × C => f p.1 + M * g p.2.1 + M ^ 2 * h p.2.2 := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ hxyz
  have h₁ := eq_of_add_mul_eq (hfM x x') (w := g y + M * h z) (w' := g y' + M * h z')
    (by linear_combination hxyz)
  have h₂ := eq_of_add_mul_eq (hgM y y') h₁.2
  rw [hf h₁.1, hg h₂.1, hh h₂.2]

/-- Differences of integer weights on a finite type are below `2 ∑ |f| + 1`. -/
private theorem abs_sub_lt {A : Type*} [Fintype A] (f : A → ℤ) {M : ℤ}
    (hM : 2 * ∑ x, |f x| < M) (x x' : A) : |f x - f x'| < M := by
  have hx := Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ x)
  have hx' := Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (mem_univ x')
  linarith [abs_sub (f x) (f x')]

variable {K X Y Z I J L : Type*} [MulZeroClass K]

private theorem cycSym_apply (T : Tensor K X Y Z) (x₁ : X) (y₂ : Y) (z₃ : Z) (y₁ : Y) (z₂ : Z)
    (x₃ : X) (z₁ : Z) (x₂ : X) (y₃ : Y) :
    cycSym T (x₁, y₂, z₃) (y₁, z₂, x₃) (z₁, x₂, y₃) = T x₁ y₁ z₁ * (T x₂ y₂ z₂ * T x₃ y₃ z₃) :=
  rfl

/-- **The symmetrization of a tight tensor is tight**, for the labels
`(x₁, y₂, z₃) ↦ (lx x₁, ly y₂, lz z₃)` and their rotations: if `a(i) + b(j) + c(l) = 0` on the
support of `T`, then `a(i₁) + M b(j₂) + M² c(l₃)` and its two rotations work for
`T ⊗ T^C ⊗ T^{C²}`, with `M` above twice the total size of the weights. -/
theorem isTight_cycSym [Finite I] [Finite J] [Finite L] {T : Tensor K X Y Z} {lx : X → I}
    {ly : Y → J} {lz : Z → L}
    (hT : IsTight lx ly lz T) :
    IsTight (Prod.map lx (Prod.map ly lz)) (Prod.map ly (Prod.map lz lx))
      (Prod.map lz (Prod.map lx ly)) (cycSym T) := by
  obtain ⟨a, b, c, ha, hb, hc, htight⟩ := hT
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have := Fintype.ofFinite L
  set M : ℤ := 2 * (∑ i, |a i| + ∑ j, |b j| + ∑ l, |c l|) + 1
  have hsa : 0 ≤ ∑ i, |a i| := sum_nonneg fun _ _ => abs_nonneg _
  have hsb : 0 ≤ ∑ j, |b j| := sum_nonneg fun _ _ => abs_nonneg _
  have hsc : 0 ≤ ∑ l, |c l| := sum_nonneg fun _ _ => abs_nonneg _
  have hMa := abs_sub_lt a (M := M) (by linarith)
  have hMb := abs_sub_lt b (M := M) (by linarith)
  have hMc := abs_sub_lt c (M := M) (by linarith)
  refine ⟨fun p => a p.1 + M * b p.2.1 + M ^ 2 * c p.2.2,
    fun p => b p.1 + M * c p.2.1 + M ^ 2 * a p.2.2,
    fun p => c p.1 + M * a p.2.1 + M ^ 2 * b p.2.2, injective_base ha hb hc hMa hMb,
    injective_base hb hc ha hMb hMc, injective_base hc ha hb hMc hMa, ?_⟩
  rintro ⟨x₁, y₂, z₃⟩ ⟨y₁, z₂, x₃⟩ ⟨z₁, x₂, y₃⟩ hS
  rw [cycSym_apply] at hS
  have h₁ := htight x₁ y₁ z₁ (left_ne_zero_of_mul hS)
  have h₂ := htight x₂ y₂ z₂ (left_ne_zero_of_mul (right_ne_zero_of_mul hS))
  have h₃ := htight x₃ y₃ z₃ (right_ne_zero_of_mul (right_ne_zero_of_mul hS))
  simp only [Prod.map_fst, Prod.map_snd]
  linear_combination h₁ + M * h₂ + M ^ 2 * h₃

/-- The label triples of the symmetrization: `((i₁, j₁, l₁), (i₂, j₂, l₂), (i₃, j₃, l₃))`
corresponds to the block `((i₁, j₂, l₃), (j₁, l₂, i₃), (l₁, i₂, j₃))` of `T ⊗ T^C ⊗ T^{C²}`. -/
private def shuffle : (I × J × L) × (I × J × L) × (I × J × L) ≃
    (I × J × L) × (J × L × I) × (L × I × J) where
  toFun s := ((s.1.1, s.2.1.2.1, s.2.2.2.2), (s.1.2.1, s.2.1.2.2, s.2.2.1),
    (s.1.2.2, s.2.1.1, s.2.2.2.1))
  invFun t := ((t.1.1, t.2.1.1, t.2.2.1), (t.2.2.2.1, t.1.2.1, t.2.1.2.1),
    (t.2.1.2.2, t.2.2.2.2, t.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The blocks of the symmetrization are `T_{s₁} ⊗ T_{s₂}^C ⊗ T_{s₃}^{C²}`. -/
private theorem levelBlock_cycSym [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (T : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L)
    (s : (I × J × L) × (I × J × L) × (I × J × L)) :
    levelBlock (Prod.map lx (Prod.map ly lz)) (Prod.map ly (Prod.map lz lx))
        (Prod.map lz (Prod.map lx ly)) (shuffle s) (cycSym T) =
      tprod (levelBlock lx ly lz s.1 T) (tprod (cycRot (levelBlock lx ly lz s.2.1 T))
        (cycRot (cycRot (levelBlock lx ly lz s.2.2 T)))) := by
  obtain ⟨⟨i₁, j₁, l₁⟩, ⟨i₂, j₂, l₂⟩, ⟨i₃, j₃, l₃⟩⟩ := s
  rw [cycRot_levelBlock, cycRot_levelBlock, cycRot_levelBlock]
  exact (levelBlock_tprod _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (congrArg _ (levelBlock_tprod _ _ _ _ _ _ _ _ _ _ _ _ _ _))

/-- The three factors of a nonzero block of the symmetrization are nonzero. -/
private theorem levelBlock_ne_zero_of_cycSym [DecidableEq I] [DecidableEq J] [DecidableEq L]
    (T : Tensor K X Y Z) (lx : X → I) (ly : Y → J) (lz : Z → L)
    (s : (I × J × L) × (I × J × L) × (I × J × L))
    (h : levelBlock (Prod.map lx (Prod.map ly lz)) (Prod.map ly (Prod.map lz lx))
        (Prod.map lz (Prod.map lx ly)) (shuffle s) (cycSym T) ≠ 0) :
    levelBlock lx ly lz s.1 T ≠ 0 ∧ levelBlock lx ly lz s.2.1 T ≠ 0 ∧
      levelBlock lx ly lz s.2.2 T ≠ 0 := by
  rw [levelBlock_cycSym] at h
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [h0, funext_iff]

/-- The three-fold product distribution `P ⊗ P ⊗ P`. -/
private noncomputable def pcube (P : PMF (I × J × L)) :
    PMF ((I × J × L) × (I × J × L) × (I × J × L)) :=
  pprod P (pprod P P)

private theorem pcube_apply (P : PMF (I × J × L)) (s : (I × J × L) × (I × J × L) × (I × J × L)) :
    pcube P s = P s.1 * (P s.2.1 * P s.2.2) := by
  rw [pcube, pprod_apply, pprod_apply]

private theorem map_pcube {A B C : Type*} (P : PMF (I × J × L)) (f : I × J × L → A)
    (g : I × J × L → B) (h : I × J × L → C) :
    (pcube P).map (Prod.map f (Prod.map g h)) = pprod (P.map f) (pprod (P.map g) (P.map h)) := by
  rw [pcube, map_prodMap_pprod, map_prodMap_pprod]

private theorem entropy_pcube [Finite I] [Finite J] [Finite L] (P : PMF (I × J × L)) :
    entropy (pcube P) = 3 * entropy P := by
  rw [pcube, pprod, entropy_prod, pprod, entropy_prod]
  ring

private theorem entropy_pprod {A B C : Type*} [Finite A] [Finite B] [Finite C] (p : PMF A)
    (q : PMF B) (r : PMF C) :
    entropy (pprod p (pprod q r)) = entropy p + entropy q + entropy r := by
  rw [pprod, entropy_prod, pprod, entropy_prod]
  ring

/-- For weights `w` of total `1`, the average of `v(a) + v(b) + v(c)` under `w ⊗ w ⊗ w` is three
times the average of `v`. -/
private theorem sum_mul_mul_add {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∑ a, w a = 1)
    (v : α → ℝ) :
    ∑ s : α × α × α, w s.1 * (w s.2.1 * w s.2.2) * (v s.1 + (v s.2.1 + v s.2.2)) =
      3 * ∑ a, w a * v a := by
  have hsum : ∀ f g : α → α → α → ℝ, (∀ a b c, f a b c = g a b c) →
      ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ b, ∑ c, g a b c := fun f g h =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => h a b c
  simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  rw [hsum (fun a b c => w a * (w b * w c) * v a) (fun a b c => w a * v a * (w b * w c))
      fun _ _ _ => by ring,
    hsum (fun a b c => w a * (w b * w c) * v b) (fun a b c => w a * (w b * v b * w c))
      fun _ _ _ => by ring,
    hsum (fun a b c => w a * (w b * w c) * v c) (fun a b c => w a * (w b * (w c * v c)))
      fun _ _ _ => by ring]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hw, mul_one, one_mul]
  ring

/-- The symmetrized distribution `P ⊗ P^C ⊗ P^{C²}` on the label triples of the symmetrization. -/
private noncomputable def symDist (P : PMF (I × J × L)) :
    PMF ((I × J × L) × (J × L × I) × (L × I × J)) :=
  (pcube P).map shuffle

private theorem symDist_apply (P : PMF (I × J × L))
    (t : (I × J × L) × (J × L × I) × (L × I × J)) : symDist P t = pcube P (shuffle.symm t) :=
  map_equiv_apply _ _ _

private theorem map_fst_symDist (P : PMF (I × J × L)) :
    (symDist P).map Prod.fst = pprod (P.map Prod.fst)
      (pprod (P.map (Prod.fst ∘ Prod.snd)) (P.map (Prod.snd ∘ Prod.snd))) := by
  rw [symDist, PMF.map_comp]
  exact map_pcube P Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)

private theorem map_fst_snd_symDist (P : PMF (I × J × L)) :
    (symDist P).map (Prod.fst ∘ Prod.snd) = pprod (P.map (Prod.fst ∘ Prod.snd))
      (pprod (P.map (Prod.snd ∘ Prod.snd)) (P.map Prod.fst)) := by
  rw [symDist, PMF.map_comp]
  exact map_pcube P (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd) Prod.fst

private theorem map_snd_snd_symDist (P : PMF (I × J × L)) :
    (symDist P).map (Prod.snd ∘ Prod.snd) = pprod (P.map (Prod.snd ∘ Prod.snd))
      (pprod (P.map Prod.fst) (P.map (Prod.fst ∘ Prod.snd))) := by
  rw [symDist, PMF.map_comp]
  exact map_pcube P (Prod.snd ∘ Prod.snd) Prod.fst (Prod.fst ∘ Prod.snd)

private theorem sum_symDist [Fintype I] [Fintype J] [Fintype L] (P : PMF (I × J × L))
    (v : I × J × L → ℝ) :
    ∑ t, (symDist P t).toReal * (v (shuffle.symm t).1 + (v (shuffle.symm t).2.1 +
      v (shuffle.symm t).2.2)) = 3 * ∑ s, (P s).toReal * v s := by
  rw [← Equiv.sum_comp shuffle]
  simp only [symDist_apply, Equiv.symm_apply_apply, pcube_apply, ENNReal.toReal_mul]
  exact sum_mul_mul_add (sum_toReal P) v

/-- **The symmetrized distribution has no penalty**: a distribution `Q` on the nonzero blocks of
the symmetrization with the marginals of `P ⊗ P^C ⊗ P^{C²}` splits into three distributions on
the nonzero blocks of `T` with the marginals of `P`, so by subadditivity
`H(Q) ≤ 3 H(P) = H(P ⊗ P^C ⊗ P^{C²})`. -/
private theorem entropy_le_entropy_symDist [Finite I] [Finite J] [Finite L]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] {T : Tensor K X Y Z} {lx : X → I} {ly : Y → J}
    {lz : Z → L} (P : PMF (I × J × L))
    (hΓ : ∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → levelBlock lx ly lz s T ≠ 0) →
      Q.map Prod.fst = P.map Prod.fst →
      Q.map (Prod.fst ∘ Prod.snd) = P.map (Prod.fst ∘ Prod.snd) →
      Q.map (Prod.snd ∘ Prod.snd) = P.map (Prod.snd ∘ Prod.snd) → entropy Q ≤ entropy P)
    (Q : PMF ((I × J × L) × (J × L × I) × (L × I × J)))
    (hQ : ∀ t, Q t ≠ 0 → levelBlock (Prod.map lx (Prod.map ly lz)) (Prod.map ly (Prod.map lz lx))
      (Prod.map lz (Prod.map lx ly)) t (cycSym T) ≠ 0)
    (h₁ : Q.map Prod.fst = (symDist P).map Prod.fst)
    (h₂ : Q.map (Prod.fst ∘ Prod.snd) = (symDist P).map (Prod.fst ∘ Prod.snd))
    (h₃ : Q.map (Prod.snd ∘ Prod.snd) = (symDist P).map (Prod.snd ∘ Prod.snd)) :
    entropy Q ≤ entropy (symDist P) := by
  set Q' := Q.map shuffle.symm
  have hQ' (s) (hs : Q' s ≠ 0) := levelBlock_ne_zero_of_cycSym T lx ly lz s
    (hQ _ (by rwa [map_equiv_apply, Equiv.symm_symm] at hs))
  have hsupp (π : (I × J × L) × (I × J × L) × (I × J × L) → I × J × L)
      (hπ : ∀ s, Q' s ≠ 0 → levelBlock lx ly lz (π s) T ≠ 0) (s) (hs : Q'.map π s ≠ 0) :
      levelBlock lx ly lz s T ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hs)
    exact hπ u ((PMF.mem_support_iff _ _).mp hu)
  have m₁ := map_comp_eq_of_map_prodMap_eq (Q := Q') (f₁ := Prod.fst)
    (f₂ := Prod.fst ∘ Prod.snd) (f₃ := Prod.snd ∘ Prod.snd)
    ((PMF.map_comp _ _ _).trans (h₁.trans (map_fst_symDist P)))
  have m₂ := map_comp_eq_of_map_prodMap_eq (Q := Q') (f₁ := Prod.fst ∘ Prod.snd)
    (f₂ := Prod.snd ∘ Prod.snd) (f₃ := Prod.fst)
    ((PMF.map_comp _ _ _).trans (h₂.trans (map_fst_snd_symDist P)))
  have m₃ := map_comp_eq_of_map_prodMap_eq (Q := Q') (f₁ := Prod.snd ∘ Prod.snd)
    (f₂ := Prod.fst) (f₃ := Prod.fst ∘ Prod.snd)
    ((PMF.map_comp _ _ _).trans (h₃.trans (map_snd_snd_symDist P)))
  have e₁ := hΓ _ (hsupp Prod.fst fun s hs => (hQ' s hs).1) ((PMF.map_comp _ _ _).trans m₁.1)
    ((PMF.map_comp _ _ _).trans m₂.1) ((PMF.map_comp _ _ _).trans m₃.1)
  have e₂ := hΓ _ (hsupp (Prod.fst ∘ Prod.snd) fun s hs => (hQ' s hs).2.1)
    ((PMF.map_comp _ _ _).trans m₃.2.1) ((PMF.map_comp _ _ _).trans m₁.2.1)
    ((PMF.map_comp _ _ _).trans m₂.2.1)
  have e₃ := hΓ _ (hsupp (Prod.snd ∘ Prod.snd) fun s hs => (hQ' s hs).2.2)
    ((PMF.map_comp _ _ _).trans m₂.2.2) ((PMF.map_comp _ _ _).trans m₃.2.2)
    ((PMF.map_comp _ _ _).trans m₁.2.2)
  rw [← entropy_map_of_injective Q shuffle.symm.injective, symDist,
    entropy_map_of_injective _ shuffle.injective, entropy_pcube]
  linarith [entropy_le_three Q', show entropy (Q.map shuffle.symm) = entropy Q' from rfl]

end Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Finset Cslib.Tensor Cslib.Probability.PMF Laser

/-- **The laser method without penalty** ([Le Gall][LeGall2014], arXiv:1401.7714v1, §4.1,
Theorem 4.1 with `Γ_S(P) = 0`), over every commutative ring, for every real `ρ` and types in
any universe: the bound of `LaserMethodZeroPenalty`. The proof symmetrizes, as Le Gall's proof in
Appendix A.3 does, and applies
`Cslib.Circuits.Arithmetic.MatrixMultiplication.Laser.leLogValue_of_isTight`. -/
theorem leLogValue_of_zeroPenalty {K : Type*} [CommRing K] {X Y Z I J L : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] [Fintype L] [DecidableEq I]
    [DecidableEq J] [DecidableEq L] {T : Tensor K X Y Z} {lx : X → I} {ly : Y → J} {lz : Z → L}
    (hT : IsTight lx ly lz T) (P : PMF (I × J × L))
    (hΓ : ∀ Q : PMF (I × J × L), (∀ s, Q s ≠ 0 → levelBlock lx ly lz s T ≠ 0) →
      Q.map Prod.fst = P.map Prod.fst →
      Q.map (Prod.fst ∘ Prod.snd) = P.map (Prod.fst ∘ Prod.snd) →
      Q.map (Prod.snd ∘ Prod.snd) = P.map (Prod.snd ∘ Prod.snd) → entropy Q ≤ entropy P)
    (ρ : ℝ) (v : I × J × L → ℝ) (hv : ∀ s, P s ≠ 0 → LeLogValue ρ (levelBlock lx ly lz s T) (v s)) :
    LeLogValue ρ T ((entropy (P.map Prod.fst) + entropy (P.map (Prod.fst ∘ Prod.snd)) +
      entropy (P.map (Prod.snd ∘ Prod.snd))) / 3 + ∑ s, (P s).toReal * v s) := by
  set H := entropy (P.map Prod.fst) + entropy (P.map (Prod.fst ∘ Prod.snd)) +
    entropy (P.map (Prod.snd ∘ Prod.snd))
  have hv' (t) (ht : symDist P t ≠ 0) := by
    rw [symDist_apply, pcube_apply, mul_ne_zero_iff, mul_ne_zero_iff] at ht
    have := (hv _ ht.1).tprod ((hv _ ht.2.1).cycRot.tprod (hv _ ht.2.2).cycRot.cycRot)
    rw [← levelBlock_cycSym, Equiv.apply_symm_apply] at this
    exact this
  have e₁ : entropy ((symDist P).map Prod.fst) = H := by
    rw [map_fst_symDist, entropy_pprod]
  have e₂ : entropy ((symDist P).map (Prod.fst ∘ Prod.snd)) = H := by
    rw [map_fst_snd_symDist, entropy_pprod]
    ring
  have e₃ : entropy ((symDist P).map (Prod.snd ∘ Prod.snd)) = H := by
    rw [map_snd_snd_symDist, entropy_pprod]
    ring
  have key := leLogValue_of_isTight (cycSym T) _ _ _ (isTight_cycSym hT) (symDist P)
    (entropy_le_entropy_symDist P hΓ) hv' e₁.ge e₂.ge e₃.ge
  rw [sum_symDist] at key
  exact (key.mono (v' := 3 * (H / 3 + ∑ s, (P s).toReal * v s)) (by linarith)).of_cycSym.mono
    (by linarith)

/-- **The laser method without penalty** ([Le Gall][LeGall2014], arXiv:1401.7714v1, §4.1,
Theorem 4.1 with `Γ_S(P) = 0`): `LaserMethodZeroPenalty K` holds over every commutative ring. The
definition quantifies over types in `Type`; `leLogValue_of_zeroPenalty` is the same bound for types
in any universe. -/
theorem laserMethodZeroPenalty (K : Type*) [CommRing K] :
    LaserMethodZeroPenalty K :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT P hΓ ρ v hv =>
    leLogValue_of_zeroPenalty hT P hΓ ρ v hv

/-- **The zero-penalty laser method for product-form weights.** Let `S` contain the label triples
of the nonzero blocks, and let the real weights `w` on label triples have sum `1`, vanish off `S`,
and equal `f i · g j · h k` on `S` with `f i, g j, h k > 0` there. The distribution
with weights `w` (`Cslib.Probability.PMF.ofRealWeights`) then has penalty `0`
(`Cslib.Probability.PMF.entropy_le_entropy_of_eq_mul_mul`), and for lower bounds `v s` on the block
values, `(∑ -m₁ log m₁ + ∑ -m₂ log m₂ + ∑ -m₃ log m₃) / (3 log 2) + ∑ w s v s ≤ log₂ V_ρ(T)` for the
three marginals `m₁, m₂, m₃` of `w`. -/
theorem leLogValue_of_productWeights {K : Type*} [CommRing K] {X Y Z I J L : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] [Fintype L] [DecidableEq I]
    [DecidableEq J] [DecidableEq L] {T : Tensor K X Y Z} {lx : X → I} {ly : Y → J} {lz : Z → L}
    (hT : IsTight lx ly lz T) {S : Set (I × J × L)}
    (hS : ∀ s, levelBlock lx ly lz s T ≠ 0 → s ∈ S) {w : I × J × L → ℝ}
    (hw : ∑ s, w s = 1) (hw0 : ∀ s, s ∉ S → w s = 0) {f : I → ℝ}
    {g : J → ℝ} {h : L → ℝ} (hpos : ∀ i j k, (i, j, k) ∈ S → 0 < f i ∧ 0 < g j ∧ 0 < h k)
    (hwS : ∀ i j k, (i, j, k) ∈ S → w (i, j, k) = f i * g j * h k) {m₁ : I → ℝ}
    {m₂ : J → ℝ} {m₃ : L → ℝ} (h₁ : ∀ i, (∑ s, if i = Prod.fst s then w s else 0) = m₁ i)
    (h₂ : ∀ j, (∑ s, if j = (Prod.fst ∘ Prod.snd) s then w s else 0) = m₂ j)
    (h₃ : ∀ k, (∑ s, if k = (Prod.snd ∘ Prod.snd) s then w s else 0) = m₃ k)
    {ρ : ℝ} {v : I × J × L → ℝ}
    (hv : ∀ s ∈ S, LeLogValue ρ (levelBlock lx ly lz s T) (v s)) :
    LeLogValue ρ T ((∑ i, Real.negMulLog (m₁ i) + ∑ j, Real.negMulLog (m₂ j) +
      ∑ k, Real.negMulLog (m₃ k)) / Real.log 2 / 3 + ∑ s, w s * v s) := by
  have hw' : (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 := ⟨fun ⟨i, j, k⟩ => by
    by_cases hs : (i, j, k) ∈ S
    · obtain ⟨h₁, h₂, h₃⟩ := hpos i j k hs
      rw [hwS i j k hs]
      positivity
    · exact (hw0 _ hs).ge, hw⟩
  set P := ofRealWeights hw' with hP
  have hPS : ∀ s, P s ≠ 0 → s ∈ S := fun s hs => by
    rw [← PMF.mem_support_iff, hP, mem_support_ofRealWeights_iff] at hs
    by_contra h
    exact hs.ne' (hw0 s h)
  have hval := leLogValue_of_zeroPenalty hT P
    (fun Q hQ e₁ e₂ e₃ => entropy_le_entropy_of_eq_mul_mul hpos hPS
      (fun i j k hs => (ofRealWeights_toReal hw' _).trans (hwS i j k hs))
      (fun s hs => hS s (hQ s hs)) e₁ e₂ e₃)
    ρ v (fun s hs => hv s (hPS s hs))
  refine hval.mono (le_of_eq ?_)
  simp only [hP, entropy_map_ofRealWeights, ofRealWeights_toReal, h₁, h₂, h₃]
  ring

end Cslib.Circuits.Arithmetic.MatrixMultiplication
