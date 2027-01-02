/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Hybrid
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DisjointConjunction

/-!
# Degree-zero reduction to unlifted coupled-flow exchange
-/

public section

/-! Degree zero uses identity blocks. A constant-line certificate can only
refute a source which is already empty. Convert every publication to the
unlifted exchange system, using Frontier's PC variable-renaming lemma. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC MvPolynomial
variable {I J : Type} {K : Type} [Field K]
  {H : I → Finset J} {P C : Msg 0 I} {Γ : Set (Msg 0 I)}
open Classical in
private theorem constant_factor {f : Word 0 I → K₂} (h : f ∈ lowDegree K₂ (Raw 0 I) 0)
    (x y : Word 0 I) : f x = f y := by
  unfold lowDegree at h
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S,hS,rfl⟩ := hg
    have e : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    rw [e,BitString.monomial_empty]
    rfl
  | zero => rfl
  | add _ _ _ _ i j => simp only [Pi.add_apply,i,j]
  | smul _ _ _ i => simp only [Pi.smul_apply,i]
open Classical in
private theorem constant_line (g : SigmaPiSigmaPi (Raw 0 I))
    (h : ∀ T ∈ g, ∀ p ∈ T, p ∈ lowDegree K₂ (Raw 0 I) 0)
    (x y : Word 0 I) : g.eval x = g.eval y := by
  have term (T : PiSigmaPi (Raw 0 I))
      (ht : ∀ p ∈ T, p ∈ lowDegree K₂ (Raw 0 I) 0) : T.eval x = T.eval y := by
    induction T with
    | nil => rfl
    | cons p T ih =>
      rw [List.forall_mem_cons] at ht
      simp only [PiSigmaPi.eval,List.prod_cons,Pi.mul_apply,constant_factor ht.1 x y]
      rw [show T.prod x = T.prod y from ih ht.2]
  induction g with
  | nil => rfl
  | cons T g ih =>
    rw [List.forall_mem_cons] at h
    simp only [SigmaPiSigmaPi.eval_cons,Pi.add_apply,term T h.1,ih h.2]
open Classical in
private theorem empty_source [Fintype I] {l : ℕ} (π : Fin l → SigmaPiSigmaPi (Raw 0 I))
    (hw : Bottom π)
    (valid : IsSemanticRefutation (Initial H P C Γ) (fun j => {x | (π j).eval x = 0})) :
    ∃ Q ∈ Sources H P C Γ, ∀ x, x ∈ Q → False := by
  by_contra miss
  let z : Word 0 I := fun _ => false
  have ok (j) : z ∈ {x | (π j).eval x = 0} := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      rcases valid.1 j with h | h | ⟨i,k,il,kl,sub⟩
      · obtain ⟨Q,hQ,sub⟩ := h.1
        by_contra ne
        apply miss
        refine ⟨Q,hQ,fun x hx => ne ?_⟩
        exact (constant_line (π j) (hw j) z x).trans (sub hx)
      · change {x | (π j).eval x = 0} = Set.univ at h
        rw [h]
        trivial
      · exact sub ⟨ih i il,ih k kl⟩
  obtain ⟨j,h⟩ := valid.2
  exact Set.notMem_empty z (h ▸ ok j)
open Classical in
private def dropBit (l : Literal (Raw 0 I)) : Literal I := (l.1.1,l.2)
open Classical in
private theorem drop_inj : Function.Injective (dropBit (I := I)) := by
  rintro ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩ h
  have e : a = c := by apply Fin.ext; have := a.isLt; have := c.isLt; unfold bits at *; omega
  exact Prod.ext (Prod.ext (by simpa [dropBit] using congrArg Prod.fst h) e)
    (by simpa [dropBit] using congrArg Prod.snd h)
open Classical in
private def copy (x : I → Bool) : Word 0 I := fun v => x v.1
open Classical in
private theorem drop_card (f : Poly 0 I K) :
    #(rename dropBit f).support = #f.support := by
  rw [support_rename_of_injective drop_inj,
    card_image_of_injective _ (Finsupp.mapDomain_injective drop_inj)]
open Classical in
private theorem drop_cost (ls : List (Poly 0 I K)) :
    PC.size (ls.map (rename dropBit)) = PC.size ls := by
  induction ls with
  | nil => rfl
  | cons f ls ih => rw [List.map_cons,PC.size_cons,drop_card,ih,PC.size_cons]
open Classical in
private def dropMsg (T : Msg 0 I) := T.image dropBit
open Classical in
private theorem drop_holds (T : Msg 0 I) (x : I → Bool) :
    Holds (dropMsg T) x ↔ Holds T (copy x) := by
  simp only [Holds,dropMsg,Finset.forall_mem_image,dropBit,copy]
open Classical in
private theorem drop_input [Fintype I] (f : Poly 0 I K) (h : RuleInput H P C Γ f) :
    ExchangeInput H (dropMsg P) (dropMsg C) (dropMsg '' Γ) (rename dropBit f) := by
  have ev (x : I → Bool) :
      eval (Literal.toPolyAssignment K x) (rename dropBit f) = val f (copy x) := by
    rw [eval_rename]
    rfl
  rcases h with hz | ⟨sz,_,⟨R,hR,rfl⟩,ok⟩
  · exact .inl fun x => (ev x).trans (hz _)
  refine .inr ⟨by rwa [drop_card],?_⟩
  rcases hR with rfl | ⟨j,hj,rfl⟩ | ⟨T,ht,rfl⟩
  · exact .inl fun x hp hc => (ev x).trans (ok _ ⟨(drop_holds _ _).mp hp,
      (drop_holds _ _).mp hc,trivial⟩)
  · refine .inr (.inl ⟨j,hj,fun x hp hc eq => (ev x).trans
      (ok _ ⟨(drop_holds _ _).mp hp,(drop_holds _ _).mp hc,?_⟩)⟩)
    have dec : decode (copy x) = x := funext fun i => maj_const (x i)
    simpa only [Set.mem_ofPred_eq,dec] using eq
  · exact .inr (.inr ⟨dropMsg T,Set.mem_image_of_mem _ ht,fun x hp hc no =>
      (ev x).trans (ok _ ⟨(drop_holds _ _).mp hp,(drop_holds _ _).mp hc,
        mt (drop_holds _ _).mpr no⟩)⟩)


variable [Fintype I]

open Classical in
/-- At w=0 the raw coordinates are just a relabeling of the columns.
Replacing constant semantic certificates costs at most one extra monomial each. -/
private theorem Hybrid.to_exchange {s : ℕ} (tree : Hybrid 0 H P Γ s) :
    ∃ t ≤ 2 * s, Exchange H (dropMsg P) (dropMsg '' Γ) t := by
  induction tree with
  | stop done =>
    refine ⟨0,le_rfl,.stop ?_⟩
    exact ⟨∅,done,by simp [dropMsg]⟩
  | @query P Γ s t v _ _ left right =>
    obtain ⟨u,hu,lh⟩ := left
    obtain ⟨z,hz,rh⟩ := right
    simp only [dropMsg,image_insert,dropBit] at lh rh
    exact ⟨_,by omega,.query v.1 lh rh⟩
  | @send P Γ C s t cert _ ih =>
    obtain ⟨u,hu,tail⟩ := ih
    rw [Set.image_insert_eq] at tail
    cases cert with
    | @pcr K _ G ls input proof one =>
      refine ⟨_,?_,.publish ?_ (proof.map_rename dropBit) ?_ tail⟩
      · rw [drop_cost]
        omega
      · rintro _ mem
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
        exact drop_input f (input f hf)
      · simpa only [map_one] using List.mem_map_of_mem (f := rename dropBit) one
    | semantic π hw valid =>
      obtain ⟨Q,hQ,miss⟩ := empty_source π hw valid
      have inp : RuleInput H P C Γ (1 : Poly 0 I ℚ) :=
        .inr ⟨by simp, Q,hQ,fun x h => (miss x h).elim⟩
      refine ⟨_,?_,.publish (K := ℚ) (G := [1]) (ls := [1]) ?_
        (.mem .nil List.mem_cons_self) List.mem_cons_self tail⟩
      · rw [PC.size_cons,PC.size_nil,support_one,card_singleton]
        omega
      · intro f hf
        obtain rfl := List.mem_singleton.mp hf
        simpa only [map_one] using drop_input _ inp

open Classical in
/-- On one-bit blocks a mixed refutation gives an ordinary exchange refutation. -/
theorem Hybrid.zero_exchange {s : ℕ} (tree : Hybrid 0 H ∅ ∅ s) :
    ∃ t ≤ 2 * s, Exchange H ∅ ∅ t := by
  obtain ⟨t,cost,out⟩ := tree.to_exchange
  simp only [dropMsg,image_empty,Set.image_empty] at out
  exact ⟨t,cost,out⟩

open Classical in
/-- The degenerate degree-zero case follows from Frontier's unlifted bound.
The exponent uses log squared, as the PCR engine is still unrestricted. -/
theorem coupled_flow_zero (r₀ : ℕ) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      r₀ ≤ Fintype.card I ∧ Cubic H ∧ (¬ ∃ x, Cover H x) ∧
      roundCG (roundCG (relaxation H)) = ∅ ∧ (∃ s, Hybrid 0 H ∅ ∅ s) ∧
      ∀ s, Hybrid 0 H ∅ ∅ s →
        Real.exp ((Fintype.card I : ℝ) /
          (2 * (10 ^ 9 * ((Nat.log 2 (Fintype.card I) : ℝ) + 2)) ^ 2)) ≤ 2 * s := by
  obtain ⟨I,J,fi,H,card,cub,nc,cg,_,bound⟩ := coupled_flow_exchange r₀
  refine ⟨I,J,fi,H,card,cub,nc,cg,hybrid_iff.mpr nc,fun s tree => ?_⟩
  obtain ⟨t,cost,out⟩ := tree.zero_exchange
  exact (bound _ out).trans (by exact_mod_cast cost)

end
end Cslib.Logic.PL.CoupledFlow.Majority
