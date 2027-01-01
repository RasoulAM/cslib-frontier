/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Sources

/-!
# Depth-four GF(2) semantic restriction on majority-w lifts
-/

@[expose] public section

/-! Restrict a semantic depth-four certificate without expanding any product.
Use a preimage on the same variable set, so the overwritten blocks are
dummy variables and the support count uses the full set of blocks. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
variable {w : ℕ} {I J : Type} [Fintype I] {d r : ℕ} {K : Type} [Field K]
  {H : I → Finset J} {F : Set (Pattern I d)}
open Pin
variable {a b : Pin w I d} {P C : Msg w I} {Γ : Set (Msg w I)}
omit [Fintype I] in
open Classical in
private theorem restrict_degree (b : Pin w I d) {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw w I))
    (hw : Bottom π) : Bottom (fun j => pullbackSigmaPiSigmaPi b.put (π j)) := by
  intro j T ht p hp
  obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  refine comp_mem_lowDegree (φ := b.put) ?_ (hw j U hu q hq)
  intro i
  by_cases h : i.1 ∈ b.vars
  · simpa only [Pin.put,ite_eq_left h] using
      (const_mem_lowDegree (ι := Raw w I) 1 (bitVal K₂ (b.word i)))
  · simpa only [Pin.put,ite_eq_right h] using (bitVal_mem_lowDegree (R := K₂) i)
open Classical in
/-- Over `K₂`, the indicator of the words `x` whose pinned version `b.put x` lies
outside `R`. -/
def badSource (b : Pin w I d) (R : Set (Word w I)) (x : Word w I) : K₂ :=
  if b.put x ∈ R then 0 else 1

open Classical in
/-- All active certificate axioms have low degree on the raw cube.
All their section images are licensed, simultaneously. -/
theorem Context.raw_axioms (ctx : Context H F a b P C Γ r) :
    let G := badSource b '' Initial H P C Γ
    (∀ g ∈ G, g ∈ lowDegree K₂ (Raw w I) (3 * r*bits w)) ∧
    Projects G (Local K₂ H F b.base) := by
  intro G
  constructor
  · rintro _ ⟨R,src,rfl⟩
    obtain ⟨U,hu,dep⟩ := ctx.initial_dep src
    refine mem_lowDegree_of_dependsOn (S := U ×ˢ (univ : Finset (Fin (bits w)))) ?_
      (by rw [card_product,card_univ,Fintype.card_fin]; exact Nat.mul_le_mul_right _ hu)
    intro x y he
    have eq := dep x y (fun v hv => he v (mem_product.mpr ⟨hv,mem_univ _⟩))
    simp only [badSource,propext eq]
  · rintro S h T _ ⟨R,src,rfl⟩
    obtain ⟨U,hu,dep⟩ := ctx.initial_dep src
    obtain ⟨Q,hQ,sub⟩ := src.1
    exact ctx.licensed hQ (g := fun w => if w ∈ R then 0 else 1)
      (by intro x hx; simp [sub hx]) hu
      (fun x y h => by simp only [propext (dep x y h)]) h T

open Classical in
/-- No short semantic depth-four proof can
publish a clause falsified on a small safe extension. -/
theorem Context.semantic (ctx : Context H F a b P C Γ r)
    (pos : 0 < w) (hd : scale w * r ≤ d)
    (hn : 4 * r ≤ Fintype.card I) {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw w I)) (hw : Bottom π)
    (valid : IsSemanticRefutation (Initial H P C Γ) (fun j => {x | (π j).eval x = 0})) :
    Real.exp (rate w (Fintype.card I) r) ≤ 2 * (topProductTerms π).ncard := by
  let G := badSource b '' Initial H P C Γ
  have eq : ((fun g : Word w I → K₂ => {x | g x = 0}) '' G) =
      Set.preimage b.put '' Initial H P C Γ := by
    unfold G
    rw [Set.image_image]
    have same : (fun R : Set (Word w I) => {x | badSource b R x = 0}) = Set.preimage b.put := by
      funext R
      ext x
      simp [badSource]
    rw [same]
  let π' := fun j => pullbackSigmaPiSigmaPi b.put (π j)
  have pr : IsSemanticRefutation ((fun g => {x | g x = 0}) '' G)
      (fun j => {x | (π' j).eval x = 0}) := by
    rw [eq]
    simp only [π',eval_pullbackSigmaPiSigmaPi]
    exact valid.preimage b.put
  obtain ⟨deg,proj⟩ := ctx.raw_axioms
  have hard := local_hard (K := K₂) ctx.stable ctx.live
  have res := term_bound pos proj hard deg hd hn π' (restrict_degree b π hw) pr
  refine le_trans (Real.exp_le_exp.mpr ?_) (res.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (ncard_topProductTerms_pullback_le b.put π)) (by norm_num)))
  exact rate_le_loss w _ _

end
end Cslib.Logic.PL.CoupledFlow.Majority
