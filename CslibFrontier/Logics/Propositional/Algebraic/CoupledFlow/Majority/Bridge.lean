/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ResXorSimulation

/-!
# CNF and resolution-over-parity bridges for majority-w lifts
-/

@[expose] public section

/-! Specializations to raw CNFs and to the actual exact-cover axioms. -/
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
private theorem promote_term (T : PiSigma (Raw w I)) :
    PiSigmaPi.eval (T.map AffineForm.eval) = T.eval := by
  induction T with
  | nil => rfl
  | cons L T ih =>
    simp only [List.map_cons,PiSigmaPi.eval,List.prod_cons] at ih ⊢
    rw [ih]
    rfl

open Classical in
/-- An affine-product certificate on this same lift has exactly the same cost. -/
theorem of_affine (pos : 0 < w) {l : ℕ} (π : Fin l → SigmaPiSigma (Raw w I))
    (valid : IsSemanticRefutation (Initial H P C Γ) (fun j => {x | (π j).eval x = 0})) :
    Certificate H P C Γ (productTerms π).ncard := by
  let up (g : SigmaPiSigma (Raw w I)) : SigmaPiSigmaPi (Raw w I) :=
    g.map (fun T => T.map AffineForm.eval)
  have terms : topProductTerms (fun j => up (π j)) = productTerms π := by
    ext f
    constructor
    · rintro ⟨nz,j,T,ht,eq⟩
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
      exact ⟨nz,j,U,hu,(promote_term U).symm.trans eq⟩
    · rintro ⟨nz,j,U,hu,eq⟩
      exact ⟨nz,j,_,List.mem_map_of_mem hu,(promote_term U).trans eq⟩
  rw [← terms]
  refine .semantic _ ?_ ?_
  · intro j T ht f hf
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨L,_,rfl⟩ := List.mem_map.mp hf
    exact lowDegree_mono (show 1 ≤ w from pos) L.eval_mem_lowDegree
  · have eq (g : SigmaPiSigma (Raw w I)) : (up g).eval = g.eval := by
      induction g with
      | nil => rfl
      | cons T g ih =>
        simp only [up,List.map_cons,SigmaPiSigmaPi.eval_cons,promote_term] at ih ⊢
        rw [ih]
        simp
    simp only [eq]
    exact valid

open Classical in
/-- Frontier's DAG-like semantic resolution over parities is admitted at
every publication, counting at most the original number of lines. -/
theorem of_semantic_xor (pos : 0 < w) {φ : CNF (Raw w I)} {l : ℕ}
    {L : Fin l → ResLin.LinClause (Raw w I) (ZMod 2)}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Initial H P C Γ)
    (proof : ResLin.IsSemanticXorRefutation φ L) :
    ∃ t ≤ l, Certificate H P C Γ t := by
  let π : Fin l → SigmaPiSigma (Raw w I) := fun i => ([(L i).toPiSigma] : SigmaPiSigma (Raw w I))
  refine ⟨_,proof.isSemanticRefutation_toPiSigma.2,of_affine pos π ?_⟩
  have eq (j) : {x | SigmaPiSigma.eval (π j) x = 0} = {x | (L j).Holds x} := by
    ext x; simp [π,ResLin.LinClause.eval_toPiSigma_eq_zero_iff]
  simp only [eq]
  refine ⟨fun j => ?_,proof.2⟩
  rcases proof.1 j with ⟨c,hc,rfl'⟩ | rest
  · exact Or.inl (rfl' ▸ legal c hc)
  exact Or.inr rest

open Classical in
/-- Syntactic resolution over parities embeds via Frontier's simulation. -/
theorem of_res_xor (pos : 0 < w) [DecidableEq (Raw w I)] {φ : CNF (Raw w I)} {s : ℕ}
    (legal : ∀ c ∈ φ, {x | Clause.eval x c = true} ∈ Initial H P C Γ)
    (proof : ResLin.RefutableInSize (ResLin.cnfToLinClauses (R := ZMod 2) φ) s) :
    ∃ t ≤ s, Certificate H P C Γ t := by
  obtain ⟨l,le,L,h⟩ := proof.exists_isSemanticXorRefutation
  obtain ⟨t,lt,cert⟩ := of_semantic_xor pos legal h
  exact ⟨t,lt.trans le,cert⟩

open Classical in
/-- Unit premises from the path or temporary pins are legal. -/
theorem pin_initial (l : Literal (Raw w I)) (mem : l ∈ P ∨ l ∈ C) :
    {x : Word w I | x l.1 = l.2} ∈ Initial H P C Γ := by
  refine ⟨⟨_,⟨_,.inl rfl,rfl⟩,fun x h => ?_⟩,.inr (.inl ⟨{l.1.1},by simp,?_⟩)⟩
  · exact mem.elim (fun hP => h.1 _ hP) (fun hC => h.2.1 _ hC)
  · intro x y he
    simp only [Set.mem_ofPred_eq,he l.1 (mem_singleton_self _)]

open Classical in
/-- The nonempty exact-cover rows, evaluated on the lifted Boolean cube. -/
def liftedRows (w : ℕ) (H : I → Finset J) : Set (Word w I → K₂) :=
  (fun j => fun x => if tally (incidentAt H j) (decode x) = 1 then (0 : K₂) else 1) ''
    {j | (incidentAt H j).Nonempty}
open Classical in
private theorem flow_projects (width : ∀ j, #(incidentAt H j) ≤ d) :
    Projects (liftedRows w H) (Local K₂ H F (empty I d)) := by
  rintro S tr T _ ⟨j,hj,rfl⟩
  refine ⟨incidentAt H j,width j,?_,?_⟩
  · intro x y heq
    have eq : tally (incidentAt H j) x = tally (incidentAt H j) y :=
      congrArg Finset.card (filter_congr fun i hi => by rw [heq i hi])
    simp only [decode_pick tr, eq]
  · intro x hx
    simp [decode_pick tr,hx.2.1 j hj Subset.rfl]

open Classical in
/-- A direct rank bound for any surviving coupled-flow base. -/
theorem flow_rank (h : Survives H d)
    (width : ∀ j, #(incidentAt H j) ≤ d) {t : ℕ} (ht : t ≤ d) :
    let R := ((cubeDerivableModulo ⊥ (liftedRows w H) d).comap
      (lowDegree K₂ (Raw w I) d).subtype).mkQ
    (supports w I t).card ≤ Module.finrank K₂ (LinearMap.range
      (R ∘ₗ Submodule.inclusion (lowDegree_mono ht))) := by
  obtain ⟨F,st,he⟩ := saturated h
  exact rank_lower (flow_projects width) (local_hard st he) ht

open Classical in
/-- Direct semantic depth-four lower bound with bottom degree w.
This counts only distinct nonzero product functions, with no administrative charge. -/
theorem flow_semantic (h : Survives H d) (width : ∀ j, #(incidentAt H j) ≤ 3)
    (pos : 0 < w) (hd : scale w * r ≤ d) (hn : 4 * r ≤ Fintype.card I)
    {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw w I)) (hw : Bottom π)
    (pr : IsSemanticRefutation ((fun g => {x | g x = 0}) '' liftedRows w H)
      (fun j => {x | (π j).eval x = 0})) :
    Real.exp (loss w * mass w (Fintype.card I) r) ≤ 2 * (topProductTerms π).ncard := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have one : (1 : ℝ) ≤ (topProductTerms π).ncard := by
      exact_mod_cast one_le_ncard_topProductTerms pr
    simp only [mass, Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, mul_zero, Real.exp_zero]
    linarith
  obtain ⟨F,st,he⟩ := saturated h
  have room := (scale_min w r).trans hd
  have row (j : J) : #(incidentAt H j) ≤ d := (width j).trans (by omega)
  refine term_bound pos (flow_projects row) (local_hard st he) ?_ hd hn π hw pr
  rintro _ ⟨j,hj,rfl⟩
  refine mem_lowDegree_of_dependsOn (S := incidentAt H j ×ˢ (univ : Finset (Fin (bits w)))) ?_
    (by rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ ((width j).trans (by omega)))
  intro x y heq
  have eq : agree (incidentAt H j) x y := fun v hv => heq v (mem_product.mpr ⟨hv,mem_univ _⟩)
  have same : tally (incidentAt H j) (decode x) = tally (incidentAt H j) (decode y) :=
    congrArg Finset.card (filter_congr fun i hi => by rw [eq.decode_eq i hi])
  simp only [same]

end
end Cslib.Logic.PL.CoupledFlow.Majority
