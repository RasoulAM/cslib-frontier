/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient
import CslibFrontier.Tactic.TotalDegree

/-!
# Checked interpolation steps in polynomial calculus

## Main definitions

* `RangeProof` allows ordinary PC segments and a checked interpolation rule.
* `residual` multiplies the proposed conclusion by factors from prior lines.

## Main results

* `RangeProof.project` simulates an arbitrary sequence of these steps after
  projecting its written lines to low degree. The loss depends only on the
  maximum number of factors in a step.
* `RangeProof.eval_eq_zero` proves soundness on common zeros.

## References

This is an original interpolation rule. The related two-premise simulation
over the binary field in [AlekseevGryaznovItsyksonPitassiRobereTzameret2026],
Lemma 2.1, is formalized separately in `PolynomialCalculus.Semantic`.
-/

namespace Cslib.Logic.PL.PC
open MvPolynomial Cslib.BitString
noncomputable section

variable {V I K : Type} [Field K] {k t D : ℕ}
  {F B ls : List (MvPolynomial V K)}

/-- A scalar and a previously written polynomial specify one factor
`1 - scalar * line`. Repeated lines allow several interpolation nodes. -/
public abbrev Factor (V K : Type) [Field K] := K × MvPolynomial V K

/-- Multiply the conclusion by each interpolation factor in turn. -/
@[expose] public def residual (g : MvPolynomial V K) (L : List (Factor V K)) :=
  L.foldl (fun p f => (1 - C f.1 * f.2) * p) g

/-- Polynomial calculus with checked interpolation. `F` contains the inputs,
`B` contains identities (for example Boolean axioms and temporary pins).
A step needs a formal PC proof of its residual from `B` alone. Ordinary PC
segments may use all earlier lines. All lists are in reverse proof order. -/
public inductive RangeProof (F B : List (MvPolynomial V K)) (k : ℕ) :
    List (MvPolynomial V K) → Prop
  | start {ps} (pr : IsProof F ps) : RangeProof F B k ps
  | extend {ps qs} (prev : RangeProof F B k ps) (pr : IsProof (F ++ ps) qs) :
      RangeProof F B k (qs ++ ps)
  | step {ps} (prev : RangeProof F B k ps) (g : MvPolynomial V K)
      (L : List (Factor V K)) (len : L.length ≤ k)
      (prior : ∀ f ∈ L, f.2 ∈ ps)
      {check} (ok : IsProof B check) (cert : residual g L ∈ check) :
      RangeProof F B k (g :: ps)

private theorem eval_residual (x : V → K) (g : MvPolynomial V K) (L : List (Factor V K)) :
    eval x (residual g L) = (L.map fun f => 1 - f.1 * eval x f.2).prod * eval x g := by
  induction L generalizing g with
  | nil => simp [residual]
  | cons f L ih =>
    change eval x (residual ((1 - C f.1 * f.2) * g) L) = _
    rw [ih]
    simp only [map_mul, map_sub, map_one, eval_C, List.map_cons, List.prod_cons]
    ring

/-- Soundness needs only vanishing of the axioms and input equations. -/
public theorem RangeProof.eval_eq_zero (pr : RangeProof F B k ls) {x : V → K}
    (hF : ∀ p ∈ F, eval x p = 0) (hB : ∀ p ∈ B, eval x p = 0) :
    ∀ p ∈ ls, eval x p = 0 := by
  induction pr with
  | start pr => exact pr.eval_eq_zero hF
  | extend _ proof ih =>
    exact List.forall_mem_append.mpr ⟨proof.eval_eq_zero (List.forall_mem_append.mpr ⟨hF, ih⟩), ih⟩
  | step _ g L _ prior ok cert ih =>
    have h := ok.eval_eq_zero hB _ cert
    rw [eval_residual, List.prod_eq_one, one_mul] at h
    · exact List.forall_mem_cons.mpr ⟨h, ih⟩
    · intro w hw
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
      simp [ih _ (prior f hf)]

/-- Nonzero values in `S` give factors by reciprocation. The polynomial
does not have to take *every* listed value. -/
public theorem eval_residual_inv (x : V → K) (f g : MvPolynomial V K) (S : Finset K)
    (h : eval x g ≠ 0 → eval x f ∈ S ∧ eval x f ≠ 0) :
    eval x (residual g (S.toList.map fun c => (c⁻¹, f))) = 0 := by
  rw [eval_residual]
  by_cases hg : eval x g = 0
  · rw [hg, mul_zero]
  · obtain ⟨mem, ne⟩ := h hg
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨((eval x f)⁻¹, f),
      List.mem_map.mpr ⟨_, Finset.mem_toList.mpr mem, rfl⟩, by simp [ne]⟩

/-- Import a conclusion using a single line and a list of possible nonzero
values. The check is a PC derivation of the vanishing interpolation product
from the background axioms alone. The values need not be distinct from
each other in the general multi-line rule. -/
public theorem RangeProof.interpolate (pr : RangeProof F B k ls)
    {f : MvPolynomial V K} (hf : f ∈ ls) (g : MvPolynomial V K)
    (S : Finset K) (small : S.card ≤ k) {check}
    (ok : IsProof B check) (cert : residual g (S.toList.map fun c => (c⁻¹, f)) ∈ check) :
    RangeProof F B k (g :: ls) := by
  refine pr.step g _ (by simpa using small) ?_ ok cert
  intro u hu
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
  exact hf

/-- Completeness for a polynomial consequence on the Boolean cube, with no
claim on the size of the witness. The nonempty input is needed to derive
the zero polynomial even when there are no variables. -/
public theorem exists_isProof_of_vanishes [Finite V] {p : MvPolynomial V K}
    (hne : F ≠ []) (bool : ∀ i, Algebraic.boolAxiom i ∈ F)
    (h : ∀ x : V → Bool, Algebraic.IsBoolSolution F x → eval (bitPoint x) p = 0) :
    ∃ qs, IsProof F qs ∧ p ∈ qs := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil _ hne
  have pick (x : V → Bool) : ∃ f ∈ F, eval (bitPoint x) f = 0 → eval (bitPoint x) p = 0 := by
    by_cases hz : eval (bitPoint x) p = 0
    · exact ⟨f₀, hf₀, fun _ => hz⟩
    have ne := mt (h x) hz
    unfold Algebraic.IsBoolSolution at ne
    push Not at ne
    obtain ⟨f, hf, he⟩ := ne
    exact ⟨f, hf, fun e => (he e).elim⟩
  choose f hf he using pick
  let g (x : V → Bool) : MvPolynomial V K :=
    C (eval (bitPoint x) p / eval (bitPoint x) (f x)) * indicatorPoly x
  let q := ∑ x, g x * f x
  have agree (y : V → Bool) : eval (bitPoint y) p = eval (bitPoint y) q := by
    simp only [q, g, map_sum, map_mul, eval_C, eval_indicatorPoly, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases e : eval (bitPoint y) (f y) = 0
    · simp [he y e]
    · exact (div_mul_cancel₀ _ e).symm
  let d := degree F + Fintype.card V + p.totalDegree + q.totalDegree
  have bound := degree_le_iff.mp (le_refl (degree F))
  have mem : q ∈ derivable F d := by
    refine Submodule.sum_mem _ fun x _ => ?_
    have le := bound _ (hf x)
    have lg : (g x).totalDegree ≤ Fintype.card V := by
      unfold g
      total_degree [totalDegree_indicatorPoly_le]
    exact mul_mem_derivable (mem_derivable_of_mem (hf x) (by unfold d; omega))
      (by unfold d; omega)
  have goal : p ∈ derivable F d := by
    simpa using add_mem (sub_mem_derivable_of_forall_eval_bitPoint (d := d) bool
      (by unfold d; omega) (by unfold d; omega) agree) mem
  obtain ⟨ls, pr, hl, _⟩ := exists_isProof_of_mem_derivable hf₀
    ((bound _ hf₀).trans (by unfold d; omega)) goal
  exact ⟨ls, pr, hl⟩

private def im (z : (I → Bool) → V → K) (f : MvPolynomial V K) (x : I → Bool) := eval (z x) f

private theorem undo {A : Set ((I → Bool) → K)} (z : (I → Bool) → V → K)
    (L : List (Factor V K)) (g : MvPolynomial V K) {r : ℕ}
    (deg : im z g ∈ lowDegree K I r)
    (prior : ∀ f ∈ L, im z f.2 ∈ lowDegree K I t ∧ im z f.2 ∈ cubeDerivable A D)
    (room : r + L.length * t ≤ D)
    (vanish : ∀ x, eval (z x) (residual g L) = 0) :
    im z g ∈ cubeDerivable A D := by
  induction L generalizing g r with
  | nil =>
    have eq : im z g = 0 := funext vanish
    rw [eq]
    exact zero_mem _
  | cons f L ih =>
    obtain ⟨low, der⟩ := prior _ List.mem_cons_self
    have eq : im z ((1 - C f.1 * f.2) * g) = (1 - f.1 • im z f.2) * im z g := by
      ext x
      simp [im]
    rw [List.length_cons, Nat.add_mul, one_mul] at room
    have next : im z ((1 - C f.1 * f.2) * g) ∈ lowDegree K I (t + r) := by
      rw [eq]
      exact mul_mem_lowDegree (one_sub_mem_lowDegree (Submodule.smul_mem _ _ low)) deg
    have h := ih _ next (fun a ha => prior a (List.mem_cons_of_mem _ ha)) (by omega) vanish
    rw [eq, sub_mul, one_mul, smul_mul_assoc, mul_comm (im z f.2)] at h
    have back := add_mem h
      (Submodule.smul_mem _ f.1 (mul_mem_cubeDerivable der low deg (by omega)))
    rwa [sub_add_cancel] at back

private theorem ordinary {A : Set ((I → Bool) → K)} (z : (I → Bool) → V → K)
    (room : t + 1 ≤ D) (pr : IsProof F ls)
    (low : ∀ f ∈ ls, im z f ∈ lowDegree K I t)
    (symb : ∀ l, im z (X l) ∈ lowDegree K I 1)
    (init : ∀ f ∈ F, f ∈ ls → im z f ∈ cubeDerivable A D) :
    ∀ f ∈ ls, im z f ∈ cubeDerivable A D := by
  have sim (ms) (der : IsProof F ms) (sub : ms ⊆ ls) :
      ∀ f ∈ ms, im z f ∈ cubeDerivable A D := by
    induction der with
    | nil => simp
    | mem _ hf ih =>
      exact List.forall_mem_cons.mpr ⟨init _ hf (sub List.mem_cons_self),
        ih (List.tail_subset _ |>.trans sub)⟩
    | @linear ls' f g' u v _ hf hg ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_, ih incl⟩
      have lin : im z (MvPolynomial.C u * f + MvPolynomial.C v * g') =
          u • im z f + v • im z g' := by
        ext x
        simp [im]
      rw [lin]
      exact add_mem (Submodule.smul_mem _ _ (ih incl _ hf)) (Submodule.smul_mem _ _ (ih incl _ hg))
    | @mulVar ls' f i _ hf ih =>
      have incl := (List.tail_subset _).trans sub
      refine List.forall_mem_cons.mpr ⟨?_, ih incl⟩
      have mul : im z (X i * f) =
          im z (X i : MvPolynomial V K) * im z f := by
        ext x
        simp [im]
      rw [mul]
      exact PC.mul_mem_cubeDerivable (ih incl _ hf)
        (low _ (incl hf)) (symb _) room
  exact sim _ pr (List.Subset.refl _)
/-- A projection under which the written lines have degree at most `t`
and variables degree at most one. A step with `k` factors costs at most
`(k+1)t` degree, independently of the number of earlier such steps. -/
public theorem RangeProof.project {A : Set ((I → Bool) → K)} (pr : RangeProof F B k ls)
    (z : (I → Bool) → V → K) (room : t + 1 ≤ D) (budget : (k + 1) * t ≤ D)
    (low : ∀ f ∈ ls, (fun x => eval (z x) f) ∈ lowDegree K I t)
    (symb : ∀ l, (fun x => eval (z x) (X l : MvPolynomial V K)) ∈ lowDegree K I 1)
    (init : ∀ f ∈ F, f ∈ ls → (fun x => eval (z x) f) ∈ A)
    (aux : ∀ f ∈ B, ∀ x, eval (z x) f = 0) :
    ∀ f ∈ ls, (fun x => eval (z x) f) ∈ cubeDerivable A D := by
  have base {ps : List (MvPolynomial V K)} (l : ∀ f ∈ ps, im z f ∈ lowDegree K I t)
      (a : ∀ f ∈ F, f ∈ ps → im z f ∈ A) :
      ∀ f ∈ F, f ∈ ps → im z f ∈ cubeDerivable A D :=
    fun f hf hp => mem_cubeDerivable_of_mem (a f hf hp)
      (lowDegree_mono (by omega : t ≤ D) (l f hp))
  induction pr with
  | start p => exact ordinary z room p low symb (base low init)
  | extend _ proof ih =>
    obtain ⟨front, back⟩ := List.forall_mem_append.mp low
    have old := ih back (fun f hf hp => init f hf (List.mem_append_right _ hp))
    refine List.forall_mem_append.mpr ⟨ordinary z room proof front symb ?_, old⟩
    intro f hf hp
    rcases List.mem_append.mp hf with h | h
    · exact base low init _ h (List.mem_append_left _ hp)
    · exact old f h
  | step _ g L len prior ok cert ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp low
    have old := ih rest (fun f hf hp => init f hf (List.mem_cons_of_mem _ hp))
    refine List.forall_mem_cons.mpr ⟨undo (t := t) z L g here
      (fun f hf => ⟨rest _ (prior f hf), old _ (prior f hf)⟩) ?_
      (fun x => ok.eval_eq_zero (fun p hp => aux p hp x) _ cert), old⟩
    rw [Nat.add_mul, one_mul] at budget
    have := Nat.mul_le_mul_right t len
    omega

end
end Cslib.Logic.PL.PC
