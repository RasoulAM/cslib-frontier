/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial

/-!
# Quasipolynomial-size non-uniform De Morgan circuits (`QP/qpoly` = `SIZE(2^{polylog n})`)

This lightweight module defines non-uniform quasipolynomial-size De Morgan circuit classes
(`Cslib.Circuits.Boolean.QuasiPolySize` and `QuasiPolySizeOn`) mirroring
`CslibFrontier.Computability.Circuit.Boolean.PPoly`, so downstream circuit-lower-bound and
complexity modules can import `SIZE(2^{polylog n})` (`QP/qpoly`) without pulling in Merlin-Arthur
or `EXPSPACE` machinery.

## Scope note

In standard Karp-Lipton advice notation, `QuasiPolySize` is `SIZE(2^{polylog n}) = QP/qpoly`
(quasipolynomial time with quasipolynomial-length advice), which is strictly larger than
`QP/poly = DTIME(2^{polylog n})/poly` (polynomial-length advice `n^{O(1)}`). The module path
`QuasiPPoly` is historical; all declarations use `QuasiPolySize` / `QuasiPolySizeOn` to avoid
confusing quasipolynomial-size circuits with `QP/poly`.

## Main definitions

* `Cslib.Circuits.Boolean.QuasiPolySize`: languages over `Bool` with De Morgan circuits of size
  `c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)` (`SIZE(2^{polylog n}) = QP/qpoly`).
* `Cslib.Circuits.Boolean.QuasiPolySizeOn`: decision problems with quasipolynomial-size circuits
  under an encoding `enc`.

## Main results

* `Cslib.Circuits.Boolean.mem_QuasiPolySizeOn_encBits_iff`: over `encBits`, `QuasiPolySizeOn`
  coincides with `QuasiPolySize`.
* `Cslib.Circuits.Boolean.PPoly_subset_QuasiPolySize`,
  `Cslib.Circuits.Boolean.PPolyOn_subset_QuasiPolySizeOn`: `P/poly ⊆ QP/qpoly`
  (`SIZE(2^{polylog n})`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-- **Quasipolynomial-size non-uniform De Morgan circuits (`QP/qpoly` = `SIZE(2^{polylog n})`)**:
languages over `Bool` decided at every input length `n` by De Morgan circuits of size at most
`c * 2 ^ ((Nat.log 2 (n + 2)) ^ k)` for constants `c k : ℕ`. Strictly larger than
`QP/poly = DTIME(2^{polylog n})/poly`. -/
@[expose] def QuasiPolySize : Set (Language Bool) :=
  {L | ∃ c k : ℕ, L ∈ SIZE fun n => c * 2 ^ (Nat.log 2 (n + 2)) ^ k}

/-- **Problems with quasipolynomial-size circuits (`QP/qpoly` = `SIZE(2^{polylog n})`)** under an
encoding `enc` (strictly larger than `QP/poly`). -/
@[expose] def QuasiPolySizeOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ QuasiPolySize, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Over bitstrings (`encBits`), membership in `QuasiPolySizeOn encBits` is `QuasiPolySize`. -/
@[simp] theorem mem_QuasiPolySizeOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ QuasiPolySizeOn encBits ↔ A ∈ QuasiPolySize :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- **`P/poly ⊆ QP/qpoly` (`SIZE(2^{polylog n})`)**: polynomial-size circuits are
quasipolynomial-size circuits. -/
theorem PPoly_subset_QuasiPolySize : PPoly ⊆ QuasiPolySize := by
  intro L hL
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hL)
  obtain ⟨C, hC⟩ := exists_mul_two_pow_log_pow_ge c (2 * d) 1
  refine ⟨C, 2, fun n => (hcd n).trans ?_⟩
  have hpow : (n + 1) ^ d ≤ 2 ^ (2 * d * (Nat.log 2 (n + 2)) ^ 1) := by
    simpa only [pow_one] using succ_pow_le_two_pow_two_mul_log n d
  exact (Nat.mul_le_mul_left c hpow).trans (hC n)

/-- **`PPolyOn enc ⊆ QuasiPolySizeOn enc`**. -/
theorem PPolyOn_subset_QuasiPolySizeOn {α : Type*} {enc : α ↪ List Bool} :
    PPolyOn enc ⊆ QuasiPolySizeOn enc :=
  fun _ ⟨L, hL, h⟩ => ⟨L, PPoly_subset_QuasiPolySize hL, h⟩

/-- Non-vacuity positive and negative boundary witness for `QuasiPolySize` / `QuasiPolySizeOn`:
the negation language `{w | w.head? = some false}` lies in `QuasiPolySize` (and
`QuasiPolySizeOn encBits`), separates `[false] ∈ L` from `[true] ∉ L`, and does not lie in
zero-gate `SIZE (fun _ => 0)`. -/
private example :
    let L : Language Bool := {w | w.head? = some false}
    [false] ∈ L ∧ [true] ∉ L ∧
    L ∈ QuasiPolySize ∧
    (L : Set (List Bool)) ∈ QuasiPolySizeOn encBits ∧
    L ∉ SIZE (fun _ => 0) := by
  intro L
  have hL_in : L ∈ QuasiPolySize := by
    refine ⟨1, 0, fun n => ?_⟩
    cases n with
    | zero =>
      let p₀ : Program Boolean.signature 0 1 := Program.empty.gate ⟨.const false, Fin.elim0⟩
      let c₀ : Circuit Boolean.signature 0 1 := ⟨p₀, fun _ => .gate (Fin.last 0)⟩
      refine (complexity_le_of_computes c₀ fun x => funext fun o => ?_).trans (by simp [c₀])
      rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
      have hev : c₀.eval interpretation x 0 = false := by
        change p₀.eval interpretation x (Fin.last 0) = false
        dsimp only [p₀]
        rw [Program.eval_gate_last]
        rfl
      rw [hev, List.ofFn_zero]
      exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
    | succ m =>
      let p₁ : Program Boolean.signature (m + 1) 1 := Program.empty.gate ⟨.not, ![.input 0]⟩
      let c₁ : Circuit Boolean.signature (m + 1) 1 := ⟨p₁, fun _ => .gate (Fin.last 0)⟩
      refine (complexity_le_of_computes c₁ fun x => funext fun o => ?_).trans (by simp [c₁])
      rw [Subsingleton.elim o 0, single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff]
      have hev : c₁.eval interpretation x 0 = !x 0 := by
        change p₁.eval interpretation x (Fin.last 0) = !x 0
        dsimp only [p₁]
        rw [Program.eval_gate_last]
        rfl
      rw [hev, List.ofFn_succ]
      change (!x 0) = true ↔ some (x 0) = some false
      cases x 0 <;> decide
  refine ⟨rfl, fun h => Bool.noConfusion (Option.some.inj h), hL_in,
    mem_QuasiPolySizeOn_encBits_iff.mpr hL_in, fun h0 => ?_⟩
  obtain ⟨c, hc, hsz⟩ := complexity_le_iff.mp (h0 1)
  have h0g : c.size = 0 := Nat.eq_zero_of_le_zero hsz
  cases hout : c.outputs 0 with
  | gate j => exact absurd j.isLt (by omega)
  | input i =>
    have h1 := congrFun (hc ![false]) 0
    rw [single_apply, Bool.eq_iff_iff, Language.slice_eq_true_iff] at h1
    simp only [Circuit.eval, Program.trace, Function.comp_apply, hout, Wire.elim,
      Subsingleton.elim i 0, Matrix.cons_val_zero, Bool.false_eq_true, false_iff] at h1
    exact h1 rfl

end Cslib.Circuits.Boolean
