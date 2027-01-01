/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ConstraintGraph
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Value Bound, and Tensor Multiplicativity for `(2 → (2, ∞))` Norm

This module defines bi-regular two-query projection games (`BiRegularProjGame`), iterated tensor
products (`tensor`, `tensorPow`, `PowT`), the bipartite averaging operator (`avgB`), the
`(2 → (2, ∞))` operator norm (`opT`, `norm22Sq`, `norm2InfSq`, `opNormSq`, `opNorm`), and the
spectral-gap predicate `Sigma2Le`, following [Dinur and Steurer][DinurSteurer2014].

It proves the value lower bound `1 - unsatVal ≤ ‖G‖_{2 → (2, ∞)} ≤ 1` and exact tensor
multiplicativity `‖G₁ ⊗ G₂‖ = ‖G₁‖ · ‖G₂‖`, `‖G^{⊗(r+1)}‖ = ‖G‖^{r+1}` without importing matrix
spectral theory or two-prover projection games.

## Main definitions

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame`: `(dL, dR)`-bi-regular 2-query projection game
  allowing parallel edges.
* `Cslib.PCP.ParallelRepetition.PowT`, `.powTEquivFin`: iterated product type `α^{r+1}` and its
  canonical equivalence with `Fin (r + 1) → α` for `(r + 1)`-fold tensor powers.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.tensor`, `.tensorPow`, `.toConstraintGraph`:
  tensor product, `(r + 1)`-fold parallel repetition, and embedding into
  `Cslib.PCP.ConstraintGraph`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opT`, `.avgB`, `.norm22Sq`, `.norm2InfSq`,
  `.opNormSet`, `.opNormSq`, `.opNorm`, `.Sigma2Le`: analytical norm and spectral-gap primitives.

## Main results

* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.one_sub_unsatVal_le_opNorm`, `.opNorm_le_one`:
  `1 - unsatVal ≤ ‖G‖_{2 → (2, ∞)} ≤ 1`.
* `Cslib.PCP.ParallelRepetition.BiRegularProjGame.opNorm_tensor_eq`, `.opNorm_tensorPow_eq`:
  exact multiplicativity `‖G₁ ⊗ G₂‖ = ‖G₁‖ · ‖G₂‖` and `‖G^{⊗(r+1)}‖ = ‖G‖^{r+1}`.

## References

* [I. Dinur, D. Steurer, *Analytical Approach to Parallel Repetition*][DinurSteurer2014]
-/

public section

namespace Cslib.PCP.ParallelRepetition

open Finset
open scoped BigOperators

/-- A `(dL, dR)`-bi-regular 2-query projection game (allowing parallel edges). -/
structure BiRegularProjGame (U V E A B : Type*) [Fintype E] [DecidableEq U] [DecidableEq V] where
  /-- Left endpoint of each edge. -/
  src : E → U
  /-- Right endpoint of each edge. -/
  dst : E → V
  /-- Projection constraint attached to each edge. -/
  π : E → A → B
  /-- Uniform left degree. -/
  dL : ℕ
  /-- Uniform right degree. -/
  dR : ℕ
  /-- Both degrees are positive. -/
  hpos : 0 < dL ∧ 0 < dR
  /-- Left and right regularity conditions. -/
  reg : (∀ u, #(univ.filter (src · = u)) = dL) ∧ ∀ v, #(univ.filter (dst · = v)) = dR

/-- Iterated product type `α^{r+1}` used for `(r + 1)`-fold tensor repetition. -/
abbrev PowT.{u} (α : Type u) : ℕ → Type u
  | 0 => α
  | r + 1 => α × PowT α r

instance instFintypePowT {α : Type*} [Fintype α] : ∀ r, Fintype (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instFintypeProd _ _ inferInstance (instFintypePowT r)

instance instNonemptyPowT {α : Type*} [Nonempty α] : ∀ r, Nonempty (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instNonemptyProd _ _ inferInstance (instNonemptyPowT r)

instance instDecEqPowT {α : Type*} [DecidableEq α] : ∀ r, DecidableEq (PowT α r)
  | 0 => inferInstance
  | r + 1 => @instDecidableEqProd _ _ inferInstance (instDecEqPowT r)

/-- Canonical equivalence between the iterated product `PowT α r` and `Fin (r + 1) → α`. -/
@[expose] def powTEquivFin.{u} (α : Type u) : ∀ r : ℕ, PowT α r ≃ (Fin (r + 1) → α)
  | 0 =>
    { toFun := fun a _ => a
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
  | r + 1 =>
    { toFun := fun p => Fin.cons p.1 (powTEquivFin α r p.2)
      invFun := fun f => (f 0, (powTEquivFin α r).symm (Fin.tail f))
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun f => by
        ext i
        exact Fin.cases (by simp) (fun j => by simp [Fin.tail]) i }

namespace BiRegularProjGame

noncomputable section

private lemma filter_prod_eq {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq β₁]
    [DecidableEq β₂] (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (b : β₁ × β₂) :
    (univ.filter fun e : α₁ × α₂ => (f₁ e.1, f₂ e.2) = b) =
      (univ.filter (f₁ · = b.1)) ×ˢ (univ.filter (f₂ · = b.2)) := by
  ext ⟨e₁, e₂⟩
  simp [Prod.ext_iff]

section CoreDefs

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- Tensor product of two bi-regular projection games. -/
@[expose] def tensor {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype E₂] [DecidableEq U₂] [DecidableEq V₂]
    (G : BiRegularProjGame U V E A B) (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    BiRegularProjGame (U × U₂) (V × V₂) (E × E₂) (A × A₂) (B × B₂) where
  src e := (G.src e.1, G₂.src e.2)
  dst e := (G.dst e.1, G₂.dst e.2)
  π e a := (G.π e.1 a.1, G₂.π e.2 a.2)
  dL := G.dL * G₂.dL
  dR := G.dR * G₂.dR
  hpos := ⟨Nat.mul_pos G.hpos.1 G₂.hpos.1, Nat.mul_pos G.hpos.2 G₂.hpos.2⟩
  reg :=
    ⟨fun _ => by rw [filter_prod_eq, card_product, G.reg.1, G₂.reg.1],
     fun _ => by rw [filter_prod_eq, card_product, G.reg.2, G₂.reg.2]⟩

/-- `(r + 1)`-fold tensor power of a bi-regular projection game. -/
@[expose] def tensorPow (G : BiRegularProjGame U V E A B) :
    (r : ℕ) → BiRegularProjGame (PowT U r) (PowT V r) (PowT E r) (PowT A r) (PowT B r)
  | 0 => G
  | r + 1 => G.tensor (G.tensorPow r)

/-- Canonical embedding into `Cslib.PCP.ConstraintGraph` so `1 - unsatVal = val(G)`. -/
@[expose] def toConstraintGraph (G : BiRegularProjGame U V E A B) :
    Cslib.PCP.ConstraintGraph (U ⊕ V) E (A × B) where
  src := Sum.inl ∘ G.src
  dst := Sum.inr ∘ G.dst
  rel e x y := G.π e x.1 = y.2

/-- The projection-game operator `(T_G g)(u, a)`. -/
@[expose] def opT (G : BiRegularProjGame U V E A B) (g : V × B → ℝ) (u : U) (a : A) : ℝ :=
  (∑ e ∈ univ.filter (G.src · = u), g (G.dst e, G.π e a)) / G.dL

/-- Normalized bipartite averaging operator `(B_G h)(u)`. -/
@[expose] def avgB (G : BiRegularProjGame U V E A B) (h : V → ℝ) (u : U) : ℝ :=
  (∑ e ∈ univ.filter (G.src · = u), h (G.dst e)) / G.dL

/-- Squared normalized `L_{2,2}` norm `‖g‖_{2,2}^2`. -/
@[expose] def norm22Sq [Fintype V] [Fintype B] (g : V × B → ℝ) : ℝ :=
  (∑ v, ∑ b, g (v, b) ^ 2) / Fintype.card V

/-- Squared normalized `L_{2,∞}` norm `‖F‖_{2,∞}^2` on nonnegative `F` (since `^ 2` is outside
`sup'`, matching `opNormSet`'s `g ≥ 0` restriction). -/
@[expose] def norm2InfSq [Fintype U] [Fintype A] [Nonempty A] (F : U → A → ℝ) : ℝ :=
  (∑ u, (univ.sup' univ_nonempty (F u)) ^ 2) / Fintype.card U

/-- Values `‖T_G g‖_{2,∞}^2` over nonnegative `g` with `‖g‖_{2,2}^2 = 1`. -/
@[expose] def opNormSet (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : Set ℝ :=
  { r | ∃ g : V × B → ℝ, (∀ x, 0 ≤ g x) ∧ norm22Sq g = 1 ∧ r = norm2InfSq (G.opT g) }

/-- Squared `(2 → (2, ∞))` operator norm `‖G‖_{2 → (2, ∞)}^2`. -/
@[expose] def opNormSq (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : ℝ :=
  sSup G.opNormSet

/-- The `(2 → (2, ∞))` operator norm `‖G‖_{2 → (2, ∞)}`. -/
@[expose] def opNorm (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : ℝ :=
  Real.sqrt G.opNormSq

/-- Spectral bound `σ₂(B_G) ≤ |lam|` on mean-zero functions in `L₂(V)`. -/
@[expose] def Sigma2Le (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] (lam : ℝ) :
    Prop :=
  ∀ h : V → ℝ, (∑ v : V, h v) = 0 →
    (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U ≤
      lam ^ 2 * ((∑ v : V, (h v) ^ 2) / Fintype.card V)

end CoreDefs

/-! ### Counting, Bi-Regularity, and `avgB` Contraction -/

section Counting

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

private lemma card_edge_eq_dL_mul (G : BiRegularProjGame U V E A B) [Fintype U] :
    Fintype.card E = G.dL * Fintype.card U := by
  have hpart : Fintype.card E = ∑ u : U, #(univ.filter (G.src · = u)) := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := G.src) (t := univ) (by simp)]
  rw [hpart, sum_congr rfl fun u _ => G.reg.1 u, sum_const, card_univ, smul_eq_mul, mul_comm]

private lemma card_edge_eq_dR_mul (G : BiRegularProjGame U V E A B) [Fintype V] :
    Fintype.card E = G.dR * Fintype.card V := by
  have hpart : Fintype.card E = ∑ v : V, #(univ.filter (G.dst · = v)) := by
    rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := G.dst) (t := univ) (by simp)]
  rw [hpart, sum_congr rfl fun v _ => G.reg.2 v, sum_const, card_univ, smul_eq_mul, mul_comm]

private lemma nonempty_edge (G : BiRegularProjGame U V E A B) [Nonempty U] : Nonempty E := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have hpos : 0 < #(univ.filter (G.src · = u)) := by rw [G.reg.1 u]; exact G.hpos.1
  obtain ⟨e, _⟩ := Finset.card_pos.mp hpos
  exact ⟨e⟩

/-- Positive left degree and nonempty `U` imply `V` is nonempty. -/
theorem nonempty_right (G : BiRegularProjGame U V E A B) [Nonempty U] : Nonempty V :=
  let ⟨e⟩ := G.nonempty_edge
  ⟨G.dst e⟩

/-- Positive left degree and nonempty `U`, `A` imply `B` is nonempty. -/
theorem nonempty_alphabetB (G : BiRegularProjGame U V E A B) [Nonempty U] [Nonempty A] :
    Nonempty B :=
  let ⟨e⟩ := G.nonempty_edge
  ⟨G.π e (Classical.arbitrary A)⟩

/-- `avgB` preserves constant functions. -/
theorem avgB_const (G : BiRegularProjGame U V E A B) (c : ℝ) (u : U) :
    G.avgB (fun _ => c) u = c := by
  have hd : (G.dL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hpos.1.ne'
  rw [avgB, sum_const, G.reg.1 u, nsmul_eq_mul, mul_div_cancel_left₀ _ hd]

/-- Bi-regularity preserves the uniform expectation under `avgB`. -/
theorem avgB_expect (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (h : V → ℝ) :
    (∑ u : U, G.avgB h u) / Fintype.card U = (∑ v : V, h v) / Fintype.card V := by
  have : Nonempty V := G.nonempty_right
  have hsum_src : ∑ u : U, ∑ e ∈ univ.filter (G.src · = u), h (G.dst e) = ∑ e : E, h (G.dst e) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have hsum_dst : ∑ v : V, ∑ e ∈ univ.filter (G.dst · = v), h (G.dst e) = ∑ e : E, h (G.dst e) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  have hdst : ∑ e : E, h (G.dst e) = (G.dR : ℝ) * ∑ v : V, h v := by
    rw [← hsum_dst, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2]), sum_const, G.reg.2 v,
      nsmul_eq_mul]
  have hcard : (G.dL : ℝ) * Fintype.card U = (G.dR : ℝ) * Fintype.card V := by
    exact_mod_cast G.card_edge_eq_dL_mul.symm.trans G.card_edge_eq_dR_mul
  have hdL : (G.dL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.hpos.1.ne'
  have hU : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avgB, ← sum_div, hsum_src, hdst, div_div]
  rw [mul_comm (G.dL : ℝ), div_eq_div_iff (mul_ne_zero hU hdL) hV]
  calc (G.dR : ℝ) * (∑ v : V, h v) * Fintype.card V
      = (∑ v : V, h v) * ((G.dR : ℝ) * Fintype.card V) := by ring
    _ = (∑ v : V, h v) * ((G.dL : ℝ) * Fintype.card U) := by rw [← hcard]
    _ = (∑ v : V, h v) * (Fintype.card U * G.dL) := by ring

/-- `avgB` is a contraction in normalized `L₂`. -/
theorem avgB_contraction (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] (h : V → ℝ) :
    (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U ≤
      (∑ v : V, (h v) ^ 2) / Fintype.card V := by
  have hdL : (0 : ℝ) < G.dL := Nat.cast_pos.mpr G.hpos.1
  have hpt : ∀ u : U, (G.avgB h u) ^ 2 ≤ G.avgB (fun v => (h v) ^ 2) u := fun u => by
    have hcs := sq_sum_le_card_mul_sum_sq (s := univ.filter (G.src · = u))
      (f := fun e => h (G.dst e))
    rw [G.reg.1 u] at hcs
    rw [avgB, avgB, div_pow, div_le_div_iff₀ (pow_pos hdL 2) hdL]
    calc (∑ e ∈ univ.filter (G.src · = u), h (G.dst e)) ^ 2 * (G.dL : ℝ)
        ≤ ((G.dL : ℝ) * ∑ e ∈ univ.filter (G.src · = u), h (G.dst e) ^ 2) * (G.dL : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hdL.le
      _ = (∑ e ∈ univ.filter (G.src · = u), h (G.dst e) ^ 2) * (G.dL : ℝ) ^ 2 := by ring
  calc (∑ u : U, (G.avgB h u) ^ 2) / Fintype.card U
      ≤ (∑ u : U, G.avgB (fun v => (h v) ^ 2) u) / Fintype.card U :=
        div_le_div_of_nonneg_right (sum_le_sum fun u _ => hpt u) (Nat.cast_nonneg _)
    _ = (∑ v : V, (h v) ^ 2) / Fintype.card V := G.avgB_expect (fun v => (h v) ^ 2)

end Counting

/-! ### Part (1): Operator Norm Basics and Value Bound -/

section NormBasics

private lemma norm22Sq_nonneg {V B : Type*} [Fintype V] [Fintype B] (g : V × B → ℝ) :
    0 ≤ norm22Sq g :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- `norm2InfSq F` is always nonnegative. -/
theorem norm2InfSq_nonneg {U A : Type*} [Fintype U] [Fintype A] [Nonempty A]
    (F : U → A → ℝ) : 0 ≤ norm2InfSq F :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma norm22Sq_smul {V B : Type*} [Fintype V] [Fintype B] (c : ℝ) (g : V × B → ℝ) :
    norm22Sq (fun x => c * g x) = c ^ 2 * norm22Sq g := by
  simp only [norm22Sq, mul_pow, ← mul_sum, mul_div_assoc]

private lemma norm2InfSq_smul {U A : Type*} [Fintype U] [Fintype A] [Nonempty A] {c : ℝ}
    (hc : 0 ≤ c) (F : U → A → ℝ) : norm2InfSq (fun u a => c * F u a) = c ^ 2 * norm2InfSq F := by
  have hsup : ∀ u : U, univ.sup' univ_nonempty (fun a => c * F u a) =
      c * univ.sup' univ_nonempty (F u) := fun u => by
    refine le_antisymm (sup'_le univ_nonempty _ fun a _ =>
        mul_le_mul_of_nonneg_left (le_sup' (F u) (mem_univ a)) hc) ?_
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (F u)
    rw [ha]
    exact le_sup' (fun a => c * F u a) (mem_univ a)
  simp only [norm2InfSq, hsup, mul_pow, ← mul_sum, mul_div_assoc]

variable {U V E A B : Type*} [Fintype E] [DecidableEq U] [DecidableEq V]

/-- `opT` preserves nonnegativity. -/
theorem opT_nonneg (G : BiRegularProjGame U V E A B) {g : V × B → ℝ} (hg : ∀ x, 0 ≤ g x)
    (u : U) (a : A) : 0 ≤ G.opT g u a :=
  div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)

private lemma opT_smul (G : BiRegularProjGame U V E A B) (c : ℝ) (g : V × B → ℝ) (u : U) (a : A) :
    G.opT (fun x => c * g x) u a = c * G.opT g u a := by
  simp only [opT, ← mul_sum, mul_div_assoc]

private lemma abs_opT_le_avgB_rowNorm (G : BiRegularProjGame U V E A B) [Fintype B]
    (g : V × B → ℝ) (u : U) (a : A) :
    |G.opT g u a| ≤ G.avgB (fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)) u := by
  rw [opT, avgB, abs_div, abs_of_nonneg (a := (G.dL : ℝ)) (Nat.cast_nonneg G.dL)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_))
    (Nat.cast_nonneg _)
  exact Real.le_sqrt_of_sq_le <| by
    rw [sq_abs]
    exact single_le_sum (fun b _ => sq_nonneg (g (G.dst e, b))) (mem_univ (G.π e a))

/-- Bounding `norm2InfSq (G.opT g)` by the normalized `L₂` squared norm of `G.avgB` applied to the
row `L₂` norms of `g`. -/
theorem norm2InfSq_opT_le_avgB_sq (G : BiRegularProjGame U V E A B) [Fintype U]
    [Fintype A] [Nonempty A] [Fintype B] (g : V × B → ℝ) :
    norm2InfSq (G.opT g) ≤
      (∑ u : U, (G.avgB (fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)) u) ^ 2) / Fintype.card U := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
  have habs : |univ.sup' univ_nonempty (G.opT g u)| ≤
      G.avgB (fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)) u :=
    abs_le.mpr
      ⟨(abs_le.mp (G.abs_opT_le_avgB_rowNorm g u (Classical.arbitrary A))).1.trans
          (le_sup' (G.opT g u) (mem_univ _)),
       sup'_le univ_nonempty _ fun a _ => (le_abs_self _).trans (G.abs_opT_le_avgB_rowNorm g u a)⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma norm2InfSq_opT_le_norm22Sq (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] (g : V × B → ℝ) :
    norm2InfSq (G.opT g) ≤ norm22Sq g := by
  let w : V → ℝ := fun v => Real.sqrt (∑ b : B, g (v, b) ^ 2)
  calc norm2InfSq (G.opT g)
      ≤ (∑ u : U, (G.avgB w u) ^ 2) / Fintype.card U := G.norm2InfSq_opT_le_avgB_sq g
    _ ≤ (∑ v : V, (w v) ^ 2) / Fintype.card V := G.avgB_contraction w
    _ = norm22Sq g := by
        simp only [norm22Sq, w]
        congr 1
        exact sum_congr rfl fun v _ => Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- `G.opNormSet` is nonempty whenever `U` and `A` are nonempty. -/
theorem opNormSet_nonempty (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNormSet.Nonempty := by
  classical
  have : Nonempty V := G.nonempty_right
  have : Nonempty B := G.nonempty_alphabetB
  let b₀ : B := Classical.arbitrary B
  let g : V × B → ℝ := fun x => if x.2 = b₀ then 1 else 0
  refine ⟨norm2InfSq (G.opT g), g, fun x => by dsimp [g]; split_ifs <;> norm_num, ?_, rfl⟩
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [norm22Sq, g, hV]

/-- Every element of `G.opNormSet` is at most `1`. -/
theorem bddAbove_opNormSet (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : BddAbove G.opNormSet := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g, _, hn, rfl⟩
  exact (G.norm2InfSq_opT_le_norm22Sq g).trans_eq hn

private lemma opNormSq_nonneg (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : 0 ≤ G.opNormSq := by
  obtain ⟨r, g, hg, hn, rfl⟩ := G.opNormSet_nonempty
  exact (norm2InfSq_nonneg _).trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩)

private lemma opNormSq_le_one (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNormSq ≤ 1 :=
  csSup_le G.opNormSet_nonempty fun _ ⟨g, _, hn, hr⟩ =>
    hr ▸ (G.norm2InfSq_opT_le_norm22Sq g).trans_eq hn

/-- `0 ≤ G.opNorm`. -/
theorem opNorm_nonneg (G : BiRegularProjGame U V E A B) [Fintype U] [Fintype V] [Fintype A]
    [Nonempty A] [Fintype B] : 0 ≤ G.opNorm :=
  Real.sqrt_nonneg _

/-- `G.opNorm ≤ 1`. -/
theorem opNorm_le_one (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] : G.opNorm ≤ 1 :=
  Real.sqrt_le_one.mpr G.opNormSq_le_one

private lemma norm2InfSq_le_opNormSq_mul (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] {g : V × B → ℝ}
    (hg : ∀ x, 0 ≤ g x) : norm2InfSq (G.opT g) ≤ G.opNormSq * norm22Sq g := by
  have : Nonempty V := G.nonempty_right
  rcases eq_or_lt_of_le (norm22Sq_nonneg g) with hzero | hpos
  · have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ v : V, ∑ b : B, g (v, b) ^ 2 = 0 := by
      have hz := hzero.symm
      rw [norm22Sq, div_eq_zero_iff] at hz
      exact hz.resolve_right hV.ne'
    have hg0 : ∀ x : V × B, g x = 0 := fun ⟨v, b⟩ => by
      have hv := (sum_eq_zero_iff_of_nonneg fun v _ =>
        sum_nonneg fun b _ => sq_nonneg (g (v, b))).mp hsum v (mem_univ v)
      exact sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (g (v, b))).mp hv b (mem_univ b))
    have hop : ∀ u a, G.opT g u a = 0 := fun u a => by simp [opT, hg0]
    have hinf : norm2InfSq (G.opT g) = 0 := by simp [norm2InfSq, hop]
    rw [hinf, ← hzero, mul_zero]
  · let s : ℝ := Real.sqrt (norm22Sq g)
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    let g' : V × B → ℝ := fun x => s⁻¹ * g x
    have hg' : ∀ x, 0 ≤ g' x := fun x => mul_nonneg (inv_nonneg.mpr hs.le) (hg x)
    have hn' : norm22Sq g' = 1 := by
      rw [norm22Sq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hle : norm2InfSq (G.opT g') ≤ G.opNormSq :=
      le_csSup G.bddAbove_opNormSet ⟨g', hg', hn', rfl⟩
    have hscaled : G.opT g' = fun u a => s⁻¹ * G.opT g u a := funext₂ (G.opT_smul s⁻¹ g)
    rw [hscaled, norm2InfSq_smul (inv_nonneg.mpr hs.le), inv_pow, Real.sq_sqrt hpos.le] at hle
    calc norm2InfSq (G.opT g)
        = norm22Sq g * ((norm22Sq g)⁻¹ * norm2InfSq (G.opT g)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ norm22Sq g * G.opNormSq := mul_le_mul_of_nonneg_left hle hpos.le
      _ = G.opNormSq * norm22Sq g := mul_comm _ _

private lemma satFrac_eq_one_sub_unsatFrac (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] (f : U → A) (g₀ : V → B) :
    haveI : Nonempty B := G.nonempty_alphabetB
    let σ : U ⊕ V → A × B :=
      Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
    (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E =
      1 - G.toConstraintGraph.unsatFrac σ := by
  have : Nonempty B := G.nonempty_alphabetB
  intro σ
  have : Nonempty E := G.nonempty_edge
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : G.toConstraintGraph.unsatEdges σ =
      univ.filter (fun e => ¬ G.π e (f (G.src e)) = g₀ (G.dst e)) := by
    ext e
    simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
      toConstraintGraph, σ]
  have hcompl : #(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) +
      #(G.toConstraintGraph.unsatEdges σ) = Fintype.card E := by
    classical
    rw [h1, ← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      ← card_univ]
    congr 1
    ext e
    simp [em]
  rw [Cslib.PCP.ConstraintGraph.unsatFrac, eq_sub_iff_add_eq, ← add_div, div_eq_iff hEpos.ne',
    one_mul]
  exact_mod_cast hcompl

/-- Every deterministic assignment pair `(f, g₀)` satisfies at most `1 - unsatVal` fraction of
edges. -/
theorem satFrac_le_one_sub_unsatVal (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] (f : U → A) (g₀ : V → B) :
    (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E ≤
      1 - G.toConstraintGraph.unsatVal := by
  have : Nonempty B := G.nonempty_alphabetB
  let σ : U ⊕ V → A × B :=
    Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
  rw [G.satFrac_eq_one_sub_unsatFrac f g₀]
  exact sub_le_sub_left (G.toConstraintGraph.unsatVal_le σ) 1

/-- There exists a deterministic assignment pair `(f, g₀)` attaining `1 - unsatVal`. -/
theorem exists_satFrac_eq_one_sub_unsatVal (G : BiRegularProjGame U V E A B) [Nonempty U]
    [Nonempty A] [DecidableEq B] :
    ∃ (f : U → A) (g₀ : V → B),
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E =
        1 - G.toConstraintGraph.unsatVal := by
  have : Nonempty B := G.nonempty_alphabetB
  obtain ⟨σ, hσ⟩ := G.toConstraintGraph.exists_unsatFrac_eq_unsatVal
  let f : U → A := fun u => (σ (Sum.inl u)).1
  let g₀ : V → B := fun v => (σ (Sum.inr v)).2
  refine ⟨f, g₀, ?_⟩
  let σ' : U ⊕ V → A × B :=
    Sum.elim (fun u => (f u, Classical.arbitrary B)) (fun v => (Classical.arbitrary A, g₀ v))
  have hsame : G.toConstraintGraph.unsatEdges σ' = G.toConstraintGraph.unsatEdges σ := by
    ext e
    simp [Cslib.PCP.ConstraintGraph.mem_unsatEdges, Cslib.PCP.ConstraintGraph.Satisfies,
      toConstraintGraph, σ', f, g₀]
  have hfrac : G.toConstraintGraph.unsatFrac σ' = G.toConstraintGraph.unsatVal := by
    rw [← hσ, Cslib.PCP.ConstraintGraph.unsatFrac, Cslib.PCP.ConstraintGraph.unsatFrac, hsame]
  rw [G.satFrac_eq_one_sub_unsatFrac f g₀, hfrac]

/-- Averaging `opT` of the indicator of `g₀` evaluated along `f` recovers the satisfied edge
fraction. -/
theorem avg_opT_ind_eq_satFrac (G : BiRegularProjGame U V E A B) [Fintype U] [DecidableEq B]
    (f : U → A) (g₀ : V → B) :
    (∑ u : U, G.opT (fun x => if x.2 = g₀ x.1 then (1 : ℝ) else 0) u (f u)) / Fintype.card U =
      (#(univ.filter fun e => G.π e (f (G.src e)) = g₀ (G.dst e)) : ℝ) / Fintype.card E := by
  rw [G.card_edge_eq_dL_mul, Nat.cast_mul, mul_comm (G.dL : ℝ)]
  simp only [opT, ← sum_div, div_div, mul_comm (G.dL : ℝ)]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := G.src)
    (fun _ _ => mem_univ _)
    (fun e => if G.π e (f (G.src e)) = g₀ (G.dst e) then (1 : ℝ) else 0)
  have hcongr : ∑ u : U, ∑ e ∈ univ.filter (G.src · = u),
        (if G.π e (f u) = g₀ (G.dst e) then (1 : ℝ) else 0) =
      ∑ u : U, ∑ e ∈ univ.filter (G.src · = u),
        (if G.π e (f (G.src e)) = g₀ (G.dst e) then (1 : ℝ) else 0) :=
    sum_congr rfl fun u _ => sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  rw [hcongr, hfib, sum_boole]

/-- Lower bound `val(G) ≤ ‖G‖_{2 → (2, ∞)}` on `Cslib.PCP.ConstraintGraph.unsatVal`. -/
theorem one_sub_unsatVal_le_opNorm (G : BiRegularProjGame U V E A B) [Fintype U] [Nonempty U]
    [Fintype V] [Fintype A] [Nonempty A] [Fintype B] :
    1 - G.toConstraintGraph.unsatVal ≤ G.opNorm := by
  classical
  have : Nonempty V := G.nonempty_right
  obtain ⟨f, g₀, hfg⟩ := G.exists_satFrac_eq_one_sub_unsatVal
  let g : V × B → ℝ := fun x => if x.2 = g₀ x.1 then 1 else 0
  have hg : ∀ x, 0 ≤ g x := fun x => by dsimp [g]; split_ifs <;> norm_num
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : norm22Sq g = 1 := by simp [norm22Sq, g, hV]
  have hval_eq : (∑ u : U, G.opT g u (f u)) / Fintype.card U =
      1 - G.toConstraintGraph.unsatVal :=
    (G.avg_opT_ind_eq_satFrac f g₀).trans hfg
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hcs : (1 - G.toConstraintGraph.unsatVal) ^ 2 ≤ norm2InfSq (G.opT g) := by
    rw [← hval_eq]
    have hle_sup : ∑ u : U, G.opT g u (f u) ≤ ∑ u : U, univ.sup' univ_nonempty (G.opT g u) :=
      sum_le_sum fun u _ => le_sup' (G.opT g u) (mem_univ (f u))
    have hsum0 : 0 ≤ ∑ u : U, G.opT g u (f u) := sum_nonneg fun u _ => G.opT_nonneg hg u (f u)
    have hsq := sq_sum_le_card_mul_sum_sq (s := univ)
      (f := fun u : U => univ.sup' univ_nonempty (G.opT g u))
    rw [card_univ] at hsq
    rw [norm2InfSq, div_pow, div_le_div_iff₀ (pow_pos hUpos 2) hUpos]
    have h1 := pow_le_pow_left₀ hsum0 hle_sup 2
    calc (∑ u : U, G.opT g u (f u)) ^ 2 * (Fintype.card U : ℝ)
        ≤ ((Fintype.card U : ℝ) * ∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2) *
            (Fintype.card U : ℝ) := mul_le_mul_of_nonneg_right (h1.trans hsq) hUpos.le
      _ = (∑ u : U, (univ.sup' univ_nonempty (G.opT g u)) ^ 2) * (Fintype.card U : ℝ) ^ 2 := by
          ring
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (le_csSup G.bddAbove_opNormSet ⟨g, hg, hn, rfl⟩))

end NormBasics

/-! ### Part (2): Exact Tensor Multiplicativity -/

section Multiplicativity

variable {U V E A B : Type*} [Fintype U] [Nonempty U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [Fintype A] [Nonempty A] [Fintype B]

private lemma opNorm_tensor_le (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).opNorm ≤ G.opNorm * G₂.opNorm := by
  rw [opNorm, opNorm, opNorm, ← Real.sqrt_mul G.opNormSq_nonneg]
  refine Real.sqrt_le_sqrt (csSup_le (G.tensor G₂).opNormSet_nonempty ?_)
  rintro _ ⟨g, hg, hn, rfl⟩
  let gS : V₂ × B₂ → V × B → ℝ := fun x₂ x₁ => g ((x₁.1, x₂.1), (x₁.2, x₂.2))
  let H : U → V₂ × B₂ → ℝ := fun u₁ x₂ => univ.sup' univ_nonempty (G.opT (gS x₂) u₁)
  calc norm2InfSq ((G.tensor G₂).opT g)
      ≤ (∑ u₁ : U, norm2InfSq (G₂.opT (H u₁))) / Fintype.card U := by
        simp only [norm2InfSq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
          div_div, mul_comm (Fintype.card U : ℝ)]
        refine div_le_div_of_nonneg_right (sum_le_sum fun u₁ _ => sum_le_sum fun u₂ _ =>
          pow_le_pow_left₀ ((div_nonneg (sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)).trans
            (le_sup' ((G.tensor G₂).opT g (u₁, u₂)) (mem_univ (Classical.arbitrary _))))
            (sup'_le univ_nonempty _ fun ⟨a₁, a₂⟩ _ => (by
              rw [opT, tensor, filter_prod_eq, sum_product_right, Nat.cast_mul, ← div_div, sum_div]
              exact div_le_div_of_nonneg_right (sum_le_sum fun e₂ _ => le_sup'
                (G.opT (gS (G₂.dst e₂, G₂.π e₂ a₂)) u₁) (mem_univ a₁)) (Nat.cast_nonneg _) :
              (G.tensor G₂).opT g (u₁, u₂) (a₁, a₂) ≤ G₂.opT (H u₁) u₂ a₂).trans
              (le_sup' _ (mem_univ a₂))) 2) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ (∑ u₁ : U, G₂.opNormSq * norm22Sq (H u₁)) / Fintype.card U :=
        div_le_div_of_nonneg_right (sum_le_sum fun u₁ _ => G₂.norm2InfSq_le_opNormSq_mul fun x₂ =>
          (G.opT_nonneg (fun _ => hg _) u₁ (Classical.arbitrary A)).trans
            (le_sup' (G.opT (gS x₂) u₁) (mem_univ _))) (Nat.cast_nonneg _)
    _ = G₂.opNormSq * ((∑ v₂, ∑ b₂, norm2InfSq (G.opT (gS (v₂, b₂)))) / Fintype.card V₂) := by
        simp only [norm22Sq, norm2InfSq, ← mul_sum, mul_div_assoc, ← sum_div, div_div,
          mul_comm (Fintype.card U : ℝ), H]
        congr 2
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ G₂.opNormSq * ((∑ v₂, ∑ b₂, G.opNormSq * norm22Sq (gS (v₂, b₂))) / Fintype.card V₂) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum
          fun _ _ => G.norm2InfSq_le_opNormSq_mul (fun _ => hg _)) (Nat.cast_nonneg _))
          G₂.opNormSq_nonneg
    _ = G.opNormSq * G₂.opNormSq := by
        rw [mul_comm]
        refine congrArg (· * G₂.opNormSq) ((?_ : _ = G.opNormSq * norm22Sq g).trans
          (by rw [hn, mul_one]))
        simp only [norm22Sq, ← mul_sum, mul_div_assoc, ← sum_div, div_div, Fintype.sum_prod_type,
          Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card V : ℝ)]
        refine congrArg (G.opNormSq * ·) (congrArg (· / _) ?_)
        exact (sum_congr rfl fun _ _ => sum_comm).trans <|
          sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm)

omit [Nonempty U] in
private lemma opNormSet_mul_mem (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ G.opNormSet) (hr₂ : r₂ ∈ G₂.opNormSet) :
    r₁ * r₂ ∈ (G.tensor G₂).opNormSet := by
  obtain ⟨g₁, hg₁, hn₁, rfl⟩ := hr₁
  obtain ⟨g₂, hg₂, hn₂, rfl⟩ := hr₂
  let g : (V × V₂) × (B × B₂) → ℝ := fun x => g₁ (x.1.1, x.2.1) * g₂ (x.1.2, x.2.2)
  refine ⟨g, fun x => mul_nonneg (hg₁ _) (hg₂ _), ?_, ?_⟩
  · have hnorm : norm22Sq g = norm22Sq g₁ * norm22Sq g₂ := by
      simp only [norm22Sq, g, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_pow,
        div_mul_div_comm]
      congr 1
      calc ∑ v₁, ∑ v₂, ∑ b₁, ∑ b₂, g₁ (v₁, b₁) ^ 2 * g₂ (v₂, b₂) ^ 2
          = ∑ v₁, ∑ v₂, (∑ b₁, g₁ (v₁, b₁) ^ 2) * (∑ b₂, g₂ (v₂, b₂) ^ 2) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp_rw [← mul_sum, ← sum_mul]
        _ = (∑ v₁, ∑ b₁, g₁ (v₁, b₁) ^ 2) * (∑ v₂, ∑ b₂, g₂ (v₂, b₂) ^ 2) := by
            simp_rw [← mul_sum, ← sum_mul]
    rw [hnorm, hn₁, hn₂, mul_one]
  · have hop : ∀ u₁ u₂ a₁ a₂,
        (G.tensor G₂).opT g (u₁, u₂) (a₁, a₂) = G.opT g₁ u₁ a₁ * G₂.opT g₂ u₂ a₂ :=
      fun u₁ u₂ a₁ a₂ => by
        rw [opT, opT, opT, tensor, filter_prod_eq, sum_product]
        simp only [g, Nat.cast_mul, div_mul_div_comm]
        congr 1
        simp_rw [← mul_sum, ← sum_mul]
    have hsup : ∀ u₁ u₂,
        univ.sup' univ_nonempty ((G.tensor G₂).opT g (u₁, u₂)) =
          univ.sup' univ_nonempty (G.opT g₁ u₁) * univ.sup' univ_nonempty (G₂.opT g₂ u₂) :=
      fun u₁ u₂ => by
        refine le_antisymm (sup'_le univ_nonempty _ fun ⟨a₁, a₂⟩ _ => ?_) ?_
        · rw [hop]
          exact mul_le_mul (le_sup' (G.opT g₁ u₁) (mem_univ a₁))
            (le_sup' (G₂.opT g₂ u₂) (mem_univ a₂)) (G₂.opT_nonneg hg₂ u₂ a₂)
            ((G.opT_nonneg hg₁ u₁ a₁).trans (le_sup' (G.opT g₁ u₁) (mem_univ a₁)))
        · obtain ⟨a₁, _, ha₁⟩ := exists_mem_eq_sup' univ_nonempty (G.opT g₁ u₁)
          obtain ⟨a₂, _, ha₂⟩ := exists_mem_eq_sup' univ_nonempty (G₂.opT g₂ u₂)
          rw [ha₁, ha₂, ← hop]
          exact le_sup' ((G.tensor G₂).opT g (u₁, u₂)) (mem_univ (a₁, a₂))
    simp only [norm2InfSq, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, hsup, mul_pow,
      div_mul_div_comm]
    congr 1
    simp_rw [← mul_sum, ← sum_mul]

private lemma opNorm_tensor_ge (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    G.opNorm * G₂.opNorm ≤ (G.tensor G₂).opNorm := by
  rw [opNorm, opNorm, opNorm, ← Real.sqrt_mul G.opNormSq_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ∀ r₂ ∈ G₂.opNormSet, G.opNormSq * r₂ ≤ (G.tensor G₂).opNormSq := fun r₂ hr₂ => by
    obtain ⟨g₂, hg₂, hn₂, rfl⟩ := hr₂
    rcases eq_or_lt_of_le (norm2InfSq_nonneg (G₂.opT g₂)) with h0 | hpos
    · rw [← h0, mul_zero]
      exact (G.tensor G₂).opNormSq_nonneg
    · rw [← le_div_iff₀ hpos]
      refine csSup_le G.opNormSet_nonempty fun r₁ hr₁ => (le_div_iff₀ hpos).mpr ?_
      exact le_csSup (G.tensor G₂).bddAbove_opNormSet
        (G.opNormSet_mul_mem G₂ hr₁ ⟨g₂, hg₂, hn₂, rfl⟩)
  rcases eq_or_lt_of_le G.opNormSq_nonneg with h0 | hpos
  · rw [← h0, zero_mul]
    exact (G.tensor G₂).opNormSq_nonneg
  · rw [mul_comm, ← le_div_iff₀ hpos]
    exact csSup_le G₂.opNormSet_nonempty fun r₂ hr₂ =>
      (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact h1 r₂ hr₂)

/-- **Exact tensor multiplicativity**:
`‖G₁ ⊗ G₂‖_{2 → (2, ∞)} = ‖G₁‖_{2 → (2, ∞)} · ‖G₂‖_{2 → (2, ∞)}`. -/
theorem opNorm_tensor_eq (G : BiRegularProjGame U V E A B)
    {U₂ V₂ E₂ A₂ B₂ : Type*} [Fintype U₂] [Nonempty U₂] [Fintype V₂] [Fintype E₂]
    [DecidableEq U₂] [DecidableEq V₂] [Fintype A₂] [Nonempty A₂] [Fintype B₂]
    (G₂ : BiRegularProjGame U₂ V₂ E₂ A₂ B₂) :
    (G.tensor G₂).opNorm = G.opNorm * G₂.opNorm :=
  le_antisymm (G.opNorm_tensor_le G₂) (G.opNorm_tensor_ge G₂)

/-- Exact multiplicativity on `(r + 1)`-fold tensor powers. -/
theorem opNorm_tensorPow_eq (G : BiRegularProjGame U V E A B) (r : ℕ) :
    (G.tensorPow r).opNorm = G.opNorm ^ (r + 1) := by
  induction r with
  | zero => simp [tensorPow]
  | succ k ih =>
    rw [tensorPow, G.opNorm_tensor_eq (G.tensorPow k), ih, ← pow_succ']

end Multiplicativity

end

end BiRegularProjGame

end Cslib.PCP.ParallelRepetition
