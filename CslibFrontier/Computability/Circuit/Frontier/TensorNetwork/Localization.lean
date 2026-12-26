/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Network
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Open
public import CslibFrontier.Probability.KLocality.Factorization
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Constraint

/-!
# Typed factors and localization bounds from tensor networks

Take one hidden bit per internal edge. A joint assignment now determines the product of
the local tables. Its visible marginal is the contraction divided by the partition function.

## Main results

* `TensorNetwork.contraction_eq_sum_weight` interprets ordinary networks as scoped factors.
* `OpenBitNetwork.localizationComplexity_le` applies to real networks whose normalized
  assignment weights are nonnegative, including trivalent networks at order three.
* `Network.localizationComplexity_le_of_counts` applies to the law proportional to the
  number of satisfying edge assignments. Multiple assignments contribute separately.
-/

public section

namespace Cslib.Circuits.Frontier

open Cslib.BitString

variable {I V E : Type*} [Finite I] {k : ℕ} {Z : ℝ} {p : PMF (I → Bool)}

section Scoped

variable {R U : Type*}

/-- The scope of a graph tensor is its incident edge set. Ordinary networks have
one common alphabet and each edge belongs to the scopes of its endpoints. -/
@[expose] noncomputable def TensorNetwork.scopedTensor [Nonempty R] (N : TensorNetwork R U V E)
    (v : V) : ScopedTensor (fun _ : E => U) R :=
  ScopedTensor.ofDependsOn (w := N.tensor v) (s := N.incidenceSet v)
    (fun x y h => N.tensor_congr v x y h)

/-- A graph tensor evaluated on its incident edges gives its original value. -/
@[simp] theorem TensorNetwork.scopedTensor_eval [Nonempty R] (N : TensorNetwork R U V E)
    (v : V) (z : E → U) : (N.scopedTensor v).eval z = N.tensor v z :=
  ScopedTensor.eval_ofDependsOn (A := fun _ : E => U) (w := N.tensor v) (s := N.incidenceSet v)
    (fun x y h => N.tensor_congr v x y h) z

/-- Graph contraction is the total weight of the corresponding scoped tensors.
The equality holds over any commutative semiring, without normalization. -/
theorem TensorNetwork.contraction_eq_sum_weight [CommSemiring R] [Fintype U]
    [Fintype V] [Fintype E] [DecidableEq E] (N : TensorNetwork R U V E) :
    N.contraction = ∑ z, ScopedTensor.weight N.scopedTensor z := by
  simp only [contraction, ScopedTensor.weight, scopedTensor_eval]

/-- First contract the edges outside `boundary`, then sum over the boundary itself.
An edge shared by two vertices is assigned once, not once per incident tensor. -/
theorem TensorNetwork.sum_marginal_eq_contraction [CommSemiring R] [Fintype U]
    [Fintype V] [Fintype E] [DecidableEq E] (N : TensorNetwork R U V E) (boundary : Finset E) :
    ∑ x, ScopedTensor.marginal (fun _ => U) (Finset.subset_univ boundary)
      (fun z => ScopedTensor.weight N.scopedTensor (fun e => z ⟨e, Finset.mem_univ e⟩)) x =
        N.contraction := by
  rw [N.contraction_eq_sum_weight]
  refine (ScopedTensor.sum_marginal (fun _ => U) (Finset.subset_univ boundary)
    (fun z => ScopedTensor.weight N.scopedTensor (fun e => z ⟨e, Finset.mem_univ e⟩))).trans ?_
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ)
    (Equiv.refl U)) _ _ fun _ => rfl

end Scoped

private theorem scope_bound [Finite E] {S : Set I} {T : Set E} {w : ((I ⊕ E) → Bool) → ℝ}
    (h : T.ncard + S.ncard ≤ k)
    (hw : ∀ x y : (I ⊕ E) → Bool, (∀ i ∈ S, x (Sum.inl i) = y (Sum.inl i)) →
      (∀ e ∈ T, x (Sum.inr e) = y (Sum.inr e)) → w x = w y) :
    ∃ s : Set (I ⊕ E), s.encard ≤ k ∧ DependsOn w s := by
  refine ⟨Sum.inr '' T ∪ Sum.inl '' S, ?_, fun x y hxy => hw x y
    (fun i hi => hxy _ (Or.inr ⟨i, hi, rfl⟩)) (fun e he => hxy _ (Or.inl ⟨e, he, rfl⟩))⟩
  rw [← Set.coe_ncard_eq_encard]
  exact Nat.cast_le.mpr ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add (Set.ncard_image_le T.toFinite) (Set.ncard_image_le S.toFinite)).trans h))

/-- At most `k` incident internal edges and exterior bits per vertex and one latent bit per
internal edge suffice. Because `N.incidenceSet v` counts a self-loop once, this is strictly
weaker than counting source and target ports separately (as in `OpenBitNetwork.Trivalent`,
which implies the `k = 3` case via `Set.ncard_union_le`). It is the weight of each full
assignment that must be nonnegative after normalization. -/
theorem OpenBitNetwork.localizationComplexity_le [Fintype V] [Fintype E] [DecidableEq E]
    (N : OpenBitNetwork ℝ I V E)
    (hk : ∀ v, (N.incidenceSet v).ncard + {i | N.site i = v}.ncard ≤ k)
    (hn : ∀ a x, 0 ≤ (∏ v, N.tensor v a x) / Z)
    (hp : ∀ x, (p x).toReal = N.contraction x / Z) :
    localizationComplexity k p ≤ (Nat.card E : ℕ∞) := by
  refine localizationComplexity_le_of_sum_prod (H := E) (Z := Z)
    (fun v z => N.tensor v (z ∘ Sum.inr) (z ∘ Sum.inl)) (fun v => ?_)
    (fun z => hn _ _) (fun x => ?_)
  · refine scope_bound (S := {i | N.site i = v}) (T := N.incidenceSet v) (hk v) ?_
    intro x y hi he
    rw [N.tensor_congr v (x ∘ Sum.inr) (y ∘ Sum.inr) he]
    exact N.exterior_congr v _ _ _ hi
  · simp only [TensorNetwork.contraction, Finset.sum_apply, Finset.prod_apply] at hp
    exact hp x

/-- For indicator tensors the visible weights are exact counts. In particular the law
on the accepted set need not be uniform. -/
theorem Network.localizationComplexity_le_of_counts [Finite V] [Finite E] (N : Network Bool I V E)
    (hk : ∀ v, (N.incidenceSet v).ncard + (N.readAt v).ncard ≤ k)
    (hp : ∀ x, (p x).toReal = ({a | N.Satisfies x a} : Set (E → Bool)).ncard / Z) :
    localizationComplexity k p ≤ (Nat.card E : ℕ∞) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  have hZ : 0 ≤ Z := by
    obtain ⟨x, hx⟩ := p.support_nonempty
    have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff p x).mp hx) (p.apply_ne_top x)
    rw [hp] at hpos
    by_contra hlt
    exact hpos.not_ge (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hlt))
  refine localizationComplexity_le_of_sum_prod (H := E) (Z := Z)
    (fun v z => (N.toTensorNetwork ℝ (z ∘ Sum.inl)).tensor v (z ∘ Sum.inr))
    (fun v => scope_bound (hk v) ?_) (fun z => ?_) (fun x => ?_)
  · intro x y hi he
    have heq : N.Constraint v (x ∘ Sum.inl) (x ∘ Sum.inr) ↔
        N.Constraint v (y ∘ Sum.inl) (y ∘ Sum.inr) :=
      ⟨N.constraint_congr v _ _ _ _ hi (fun e h => he e h),
        N.constraint_congr v _ _ _ _ (fun i h => (hi i h).symm) (fun e h => (he e h).symm)⟩
    simp only [Network.toTensorNetwork, heq]
  · refine div_nonneg (Finset.prod_nonneg fun v _ => ?_) hZ
    simp only [Network.toTensorNetwork]
    split <;> simp
  · rw [hp, ← N.contraction_toTensorNetwork ℝ]
    rfl

end Cslib.Circuits.Frontier
