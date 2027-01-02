/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.FirstOrder.Atom

/-!
# Wiring atomic facts for first-order model checking

Both the formula compiler and the finite-variable circuit compiler read a relation atom from
an input wire or replace it with a Boolean constant. Only the input wires need numbering:
the language of the fixed numerical relations may be infinite.

## Main definitions

* `Cslib.Circuits.Boolean.ModelChecking.SpecMatches`: agreement of the wiring and input bits
  with a structure on `Fin n`.
* `Cslib.Circuits.Boolean.ModelChecking.relationalSpec`: one input per atomic fact.
* `Cslib.Circuits.Boolean.ModelChecking.sumSpec`: input tables for the left language and
  fixed numerical relations for the right language.

## Main results

* `Cslib.Circuits.Boolean.ModelChecking.specMatches_relationalSpec_model`: the input wires
  give the relations of the model induced by an assignment of truth values to atoms.
* `Cslib.Circuits.Boolean.ModelChecking.specMatches_sumSpec`: the mixed wiring gives the
  relations of the sum structure.
-/

public section

namespace Cslib.Circuits.Boolean.ModelChecking

open FirstOrder FirstOrder.Language
open Cslib.Logic.FO (Atom atomStructure atomsOf)

variable {L : Language} {n N : ℕ}

/-- Agreement between an atom specification `spec : Atom L n → Fin N ⊕ Bool`, a circuit input
`x : Fin N → Bool`, and an `L`-structure on `Fin n`: every atomic fact `R(t)` holds in the
structure iff its wire reads `true` (for input atoms `.inl i`) or its constant is `true`
(for hard-wired atoms `.inr b`). -/
@[expose] def SpecMatches (spec : Atom L n → Fin N ⊕ Bool) (x : Fin N → Bool)
    [L.Structure (Fin n)] : Prop :=
  ∀ {l : ℕ} (R : L.Relations l) (t : Fin l → Fin n),
    Structure.RelMap R t ↔ (match spec ⟨⟨l, R⟩, t⟩ with | .inl i => x i | .inr b => b) = true

/-- Read every atomic fact from its input position in the enumeration `e`. -/
@[expose] def relationalSpec (e : Atom L n ≃ Fin N) : Atom L n → Fin N ⊕ Bool :=
  fun a => .inl (e a)

/-- Enumerating the truth table of `x` gives the relations of `Model x`. -/
theorem specMatches_relationalSpec_model [L.IsRelational] (e : Atom L n ≃ Fin N)
    (x : Atom L n → Bool) :
    @SpecMatches L n N (relationalSpec e) (x ∘ e.symm) (atomStructure x) := by
  intro l R t
  let α : Atom L n := ⟨⟨l, R⟩, t⟩
  change x α = true ↔ (x ∘ e.symm) (e α) = true
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

variable {L_in L_num : Language}

/-- Read only `L_in`-atoms from the input, taking all `L_num`-atoms from `num`. -/
@[expose] def sumSpec (e : Atom L_in n ≃ Fin N) (num : Atom L_num n → Bool) :
    Atom (L_in.sum L_num) n → Fin N ⊕ Bool
  | ⟨⟨l, .inl R⟩, t⟩ => relationalSpec e ⟨⟨l, R⟩, t⟩
  | ⟨⟨l, .inr R⟩, t⟩ => .inr (num ⟨⟨l, R⟩, t⟩)

/-- Feeding the atomic facts of `s` to `sumSpec` realizes the sum of `s` and `numStruct`. -/
theorem specMatches_sumSpec (e : Atom L_in n ≃ Fin N) (s : L_in.Structure (Fin n))
    (numStruct : L_num.Structure (Fin n)) :
    letI : L_in.Structure (Fin n) := s
    letI : L_num.Structure (Fin n) := numStruct
    SpecMatches (sumSpec e (atomsOf (L := L_num) (Equiv.refl _)))
      (atomsOf (L := L_in) (Equiv.refl _) ∘ e.symm) := by
  classical
  let : L_in.Structure (Fin n) := s
  let : L_num.Structure (Fin n) := numStruct
  intro l R t
  cases R with
  | inl R =>
    let α : Atom L_in n := ⟨⟨l, R⟩, t⟩
    change s.RelMap R t ↔ atomsOf (L := L_in) (Equiv.refl _) (e.symm (e α)) = true
    rw [Equiv.symm_apply_apply]
    simp only [α, atomsOf, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
    exact decide_eq_true_iff.symm
  | inr R =>
    change numStruct.RelMap R t ↔ atomsOf (L := L_num) (Equiv.refl _) ⟨⟨l, R⟩, t⟩ = true
    simp only [atomsOf, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp]
    exact decide_eq_true_iff.symm

end Cslib.Circuits.Boolean.ModelChecking
