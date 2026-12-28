/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NonlinearCost.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis
import CslibFrontier.Computability.Circuit.Simulation

/-!
# Replacing binary Boolean gates by Zhegalkin circuits

In a two-input truth table the XOR of the four entries is the coefficient of the
product in the algebraic normal form. This coefficient is zero exactly for affine
gates. Constants, projections and XOR use no conjunctions, so simulation charges
one conjunction for each nonaffine operation, including when its inputs coincide.

## Main results

* `exists_zhegalkin_of_binary` preserves the output and the number of nonlinear gates
  when replacing an arbitrary fan-in two basis by XOR, AND and one.
-/

public section

namespace Cslib.Circuits.Boolean.WitnessProjection

open BitString

variable {n : ℕ}

private def Realizes (f : BooleanFunction n) (k : ℕ) : Prop :=
  ∃ c : Circuit Zhegalkin.signature n 1, c.Computes Zhegalkin.interpretation (single f) ∧
    c.program.cost Zhegalkin.andCost = k

private theorem Realizes.xor {f g : BooleanFunction n} {k l : ℕ}
    (hf : Realizes f k) (hg : Realizes g l) : Realizes (fun x => f x ^^ g x) (k + l) := by
  obtain ⟨c, hc, hc'⟩ := hf
  obtain ⟨d, hd, hd'⟩ := hg
  let add := Circuit.oneGate (σ := Zhegalkin.signature) .xor id
  refine ⟨add.comp (c.append d), fun x => ?_, ?_⟩
  · rw [Circuit.eval_comp, Circuit.eval_append, hc, hd]
    rfl
  · rw [Circuit.cost_program_comp, Circuit.cost_program_append, hc', hd']
    rfl

private theorem realizes_const (b : Bool) : Realizes (n := n) (fun _ => b) 0 := by
  have one : Realizes (n := n) (fun _ => true) 0 :=
    ⟨Circuit.oneGate (σ := Zhegalkin.signature) .one Fin.elim0, fun _ => rfl, rfl⟩
  cases b
  · exact one.xor one
  · exact one

private theorem realizes_linear (i : Fin n) (b : Bool) :
    Realizes (fun x => b && x i) 0 := by
  cases b
  · exact realizes_const false
  · simpa using (show Realizes (fun x => x i) 0 from
      ⟨Circuit.wiring _ (fun _ => i), fun _ => rfl, rfl⟩)

private theorem realizes_pair (f : BooleanFunction 2) :
    Realizes f (if IsAffine f then 0 else 1) := by
  let a := f ![false, false]
  let b := f ![false, true]
  let c := f ![true, false]
  let q := a ^^ b ^^ c ^^ f ![true, true]
  have product : Realizes (n := 2) (fun x => q && (x 0 && x 1)) q.toNat := by
    cases q
    · exact realizes_const false
    · simpa using (show Realizes (n := 2) (fun x => x 0 && x 1) 1 from
        ⟨Circuit.oneGate (σ := Zhegalkin.signature) .and id, fun _ => rfl, rfl⟩)
  change Realizes f (nonlinearCost (fullInterpretation (k := 2)) (.fn f))
  rw [nonlinearCost_fullBinary]
  conv_lhs => rw [eq_fin2_anf f]
  simpa only [Nat.zero_add] using (((realizes_const a).xor
    (realizes_linear 0 (a ^^ c))).xor (realizes_linear 1 (a ^^ b))).xor product

private theorem realizes_gate (f : BooleanFunction n) (h : n ≤ 2) :
    Realizes f (if IsAffine f then 0 else 1) := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · have he : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [he, ite_eq_left (isAffine_const (Bool.xor_self _))]
    exact realizes_const _
  · have he : f = fun x => f ![false] ^^ ((f ![false] ^^ f ![true]) && x 0) := by
      funext x
      conv_lhs => rw [show x = ![x 0] from funext fun i => (Fin.eq_zero i).symm ▸ rfl]
      cases x 0 <;> simp
    have hl : IsAffine (fun x : Fin 1 → Bool => (f ![false] ^^ f ![true]) && x 0) := by
      apply isAffine_of_add
      intro x y
      cases (f ![false] ^^ f ![true]) <;> rfl
    have ha : IsAffine f := by
      rw [he]
      exact (isAffine_const (Bool.xor_self (f ![false]))).add hl
    rw [ite_eq_left ha, he]
    exact (realizes_const _).xor (realizes_linear _ _)
  · exact realizes_pair f

/-- Simulate a circuit over any basis of fan-in at most two. Each nonaffine gate
contributes exactly one conjunction and every affine gate contributes none. -/
theorem exists_zhegalkin_of_binary {σ : Signature} (I : Interpretation σ Bool)
    (h : ∀ op, σ.Arity op ≤ 2) {n m : ℕ} (c : Circuit σ n m) :
    ∃ d : Circuit Zhegalkin.signature n m, d.eval Zhegalkin.interpretation = c.eval I ∧
      d.program.cost Zhegalkin.andCost = c.program.cost (nonlinearCost I) := by
  choose impl he hw using fun op => realizes_gate (I op) (h op)
  refine ⟨c.simulate impl, c.eval_simulate impl he, ?_⟩
  rw [Circuit.cost_program_simulate, funext hw]
  rfl

end Cslib.Circuits.Boolean.WitnessProjection
