/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Sources

/-!
# Arbitrary-field PCR simulation on majority-w lifts
-/

@[expose] public section

/-! The other publication mode uses the formal twin-variable calculus
of Frontier's Exchange.lean, with each original row decoded by majority.
No restriction is placed on the field. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
variable {w : ℕ} {I J : Type} [Fintype I] {d r : ℕ} {K : Type} [Field K]
  {H : I → Finset J} {F : Set (Pattern I d)}
open Pin
variable {a b : Pin w I d} {P C : Msg w I} {Γ : Set (Msg w I)}

open MvPolynomial
open Classical in
/-- Polynomials over `K` with one variable for each literal over the lifted variables. -/
abbrev Poly (w : ℕ) (I K : Type) [Field K] := MvPolynomial (Literal (Raw w I)) K
open Classical in
/-- Value of `f` at a lifted word: each literal variable takes `1` if its literal is true
and `0` otherwise. -/
def val (f : Poly w I K) (x : Word w I) := eval (Literal.toPolyAssignment K x) f
open Classical in
/-- Admissible inputs for excluding `C` under the path `P`: polynomials that vanish on
the whole cube, and polynomials with at most one monomial that vanish on one of the
`Sources`. -/
def RuleInput (H : I → Finset J) (P C : Msg w I) (Γ : Set (Msg w I)) (f : Poly w I K) :=
  (∀ x, val f x = 0) ∨
    (#f.support ≤ 1 ∧ ∃ R ∈ Sources H P C Γ, ∀ x ∈ R, val f x = 0)
open Classical in
/-- The lifted word that gives every copy of block `i` the value `x i`, overwritten by the
pin `b` on its blocks. -/
private def view (b : Pin w I d) (x : I → Bool) : Word w I := b.put (pick ∅ ∅ x)
open Classical in
/-- Every monomial of `f`, read as a term, is `Narrow` for `a` with parameter `r`. -/
private def thin (a : Pin w I d) (r : ℕ) (f : Poly w I K) :=
  ∀ m ∈ f.support, Pin.Narrow a r m.support

omit [Fintype I] in
open Classical in
private theorem small_monomial (e : Ext a b) {m : Literal (Raw w I) →₀ ℕ} (u : K)
    (sm : Pin.Narrow a r m.support) :
    ∃ U : Finset I, #U ≤ 2 * r ∧ ∀ x y, agree U x y →
      val (MvPolynomial.monomial m u) (b.put x) = val (MvPolynomial.monomial m u) (b.put y) := by
  by_cases hit : ∃ x, Holds m.support (b.put x)
  · obtain ⟨x,hx⟩ := hit
    refine ⟨scope m.support,sm _ (e.agree (b.put_agree x)) hx,fun y z h => ?_⟩
    simp only [val,monomial_value, propext ((h.put b).holds (T := m.support) Subset.rfl)]
  · push Not at hit
    exact ⟨∅,by simp,fun x y _ => by simp [val,monomial_value,hit]⟩

omit [Fintype I] in
open Classical in
private theorem thin_low (e : Ext a b) (f : Poly w I K) (sm : thin a r f) :
    (val f ∘ view b) ∈ lowDegree K I (2 * r) := by
  have eq : val f ∘ view b = ∑ m ∈ f.support,
      val (MvPolynomial.monomial m (f.coeff m)) ∘ view b := by
    funext x
    simp only [Finset.sum_apply,Function.comp_apply,val]
    rw [← map_sum,← f.as_sum]
  rw [eq]
  refine sum_mem_lowDegree _ fun m hm => ?_
  obtain ⟨U,hu,h⟩ := small_monomial e (f.coeff m) (sm m hm)
  refine mem_lowDegree_of_dependsOn (S := U) ?_ hu
  intro x y he
  exact h _ _ (agree.pick (S := ∅) (T := ∅) (fun i hi => he i hi))
open Classical in
private theorem Context.input (ctx : Context H F a b P C Γ r) (f : Poly w I K)
    (axi : RuleInput H P C Γ f) (sm : thin a r f) :
    val f ∘ view b ∈ Local K H F b.base := by
  rcases axi with hz | ⟨one,R,src,ok⟩
  · exact ⟨∅,by simp,fun _ _ _ => (hz _).trans (hz _).symm,fun _ _ => hz _⟩
  rcases Nat.eq_zero_or_pos #f.support with h | h
  · rw [support_eq_empty.mp (card_eq_zero.mp h)]
    exact ⟨∅,by simp,fun _ _ _ => by simp [val],fun _ _ => by simp [val]⟩
  obtain ⟨m,hm⟩ := card_eq_one.mp (show #f.support = 1 by omega)
  have he : f = MvPolynomial.monomial m (f.coeff m) := by
    simpa only [hm, sum_singleton] using f.as_sum
  obtain ⟨U,hu,dep⟩ := small_monomial ctx.ext (f.coeff m) (sm m (by simp [hm]))
  rw [← he] at dep
  exact ctx.licensed src ok (V := U) (by omega) dep
    (S := ∅) (by intro i; simp [fiber]) ∅

omit [Fintype I] in
open Classical in
private theorem variable_low (b : Pin w I d) (l : Literal (Raw w I)) :
    (val (X l : Poly w I K) ∘ view b) ∈ lowDegree K I 1 := by
  refine mem_lowDegree_of_dependsOn (S := {l.1.1}) ?_ (by simp)
  intro x y h
  have eq := h l.1.1 (by simp)
  simp [val,view,pick,Pin.put,Literal.toPolyAssignment,Literal.eval,eq]
open Classical in
/-- Every PCR publication is sound in the same live context.
Adapted from the projection argument of CoupledFlow.Exchange. -/
theorem Context.pcr (ctx : Context H F a b P C Γ r)
    {G ls : List (Poly w I K)}
    (input : ∀ f ∈ G, RuleInput H P C Γ f) (proof : PC.IsProof G ls) (one : 1 ∈ ls)
    (sm : ∀ T ∈ footprint ls, Pin.Narrow a r T) : False := by
  have th (f) (hf : f ∈ ls) : thin a r f :=
    fun m hm => sm _ (in_footprint hf hm)
  have size := ctx.room
  have pos := ctx.pos
  have sim (ms) (der : PC.IsProof G ms) (sub : ms ⊆ ls) :
      ∀ f ∈ ms, val f ∘ view b ∈ cubeDerivable (Local K H F b.base) d := by
    induction der with
    | nil => simp
    | mem _ hf ih =>
      have t := th _ (sub List.mem_cons_self)
      refine List.forall_mem_cons.mpr ⟨mem_cubeDerivable_of_mem
        (ctx.input _ (input _ hf) t)
        (lowDegree_mono (by omega) (thin_low ctx.ext _ t)),ih (List.tail_subset _ |>.trans sub)⟩
    | @linear ls' f g u v _ hf hg ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_,ih incl⟩
      have lin : val (MvPolynomial.C u * f + MvPolynomial.C v * g) ∘ view b =
          u • (val f ∘ view b) + v • (val g ∘ view b) := by
        funext x; simp [val]
      rw [lin]
      exact add_mem (Submodule.smul_mem _ _ (ih incl _ hf)) (Submodule.smul_mem _ _ (ih incl _ hg))
    | @mulVar ls' f i _ hf ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_,ih incl⟩
      have mul : val (X i * f) ∘ view b =
          (val (X i : Poly w I K) ∘ view b) * (val f ∘ view b) := by
        funext x; simp [val]
      rw [mul]
      exact mul_mem_cubeDerivable (ih incl _ hf) (thin_low ctx.ext _ (th _ (incl hf)))
        (variable_low _ _) (by omega)
  have get := sim _ proof (List.Subset.refl _) 1 one
  rw [show val (1 : Poly w I K) ∘ view b = 1 by funext x; simp [val]] at get
  exact local_hard ctx.stable ctx.live get

end
end Cslib.Logic.PL.CoupledFlow.Majority
