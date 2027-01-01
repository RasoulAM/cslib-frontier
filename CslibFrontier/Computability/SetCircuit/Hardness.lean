/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Basic
public import CslibFrontier.Computability.Reduction.Computable
public import CslibFrontier.Foundations.Computability.KleenePostJump
public import Mathlib.Computability.RE
import CslibFrontier.Computability.SetCircuit.Hardness.OfWitness
import CslibFrontier.Computability.SetCircuit.Hardness.Witness
import CslibFrontier.Computability.SetCircuit.UpperBound
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Halting

/-!
# Membership with two complex multiplications and one complex addition is complete for `TT(K)`

The membership problem for circuits over sets of natural numbers with at most two complex
multiplications and one complex addition, `MC_{2,1}`, is hard for the class of sets
truth-table reducible to the halting problem, under computable many-one reductions, even when
the queried number is `0`. This is the lower bound of Theorem 3.1 of
[Anonymous][Anonymous2026SetCircuits]. As a consequence, the unrestricted membership problem
`MC(∪, ∩, ‾, +, ×)` of [McKenzie and Wagner][McKenzieWagner2007] is hard for the same class.
The halting problem and its complement both reduce to it, so it is neither computably
enumerable nor co-computably enumerable. The same holds for `MC_{2,1}`.

With the matching upper bound, that `MC` is truth-table reducible to the halting problem
[Barth et al., Corollary 16(3)][Barth2017EmptinessIntegerCircuits]
(`Cslib.SetCircuit.ttReducible_MC_halting`), `MC_{2,1}` and `MC` are complete for `TT(K)` under
computable many-one reductions: this is Theorem 3.1 of [Anonymous][Anonymous2026SetCircuits]
for `MC_{2,1}` and its Corollary 3.3 for `MC`, with the upper bound Lemma 3.4 there.

The proof plugs the witness circuit of Lemma 3.5 (`Cslib.SetCircuit.Hardness.exists_witness`)
into the reductions `Cslib.SetCircuit.exists_reduction_of_witness` and
`Cslib.SetCircuit.exists_reduction_of_witness_spec`.

## Main results

* `Cslib.SetCircuit.exists_reduction_MCRestricted`: every set truth-table reducible to the
  halting problem many-one reduces to `MC_{2,1}` with query `0`.
* `Cslib.SetCircuit.exists_reduction_MC`: the same for the unrestricted problem `MC`.
* `Cslib.SetCircuit.ttReducible_halting_iff_exists_reduction_MCRestricted`,
  `Cslib.SetCircuit.ttReducible_halting_iff_exists_reduction_MC`: **Theorem 3.1** and
  **Corollary 3.3**, the sets truth-table reducible to the halting problem are exactly the sets
  that many-one reduce to `MC_{2,1}`, or to `MC`, with query `0`.
* `Cslib.SetCircuit.exists_reduction_exists_circuit`: the same for the circuits of the circuit
  framework over `sig`, through their codes.
* `Cslib.SetCircuit.manyOneReducible_halting_MC`,
  `Cslib.SetCircuit.manyOneReducible_not_halting_MC`: the halting problem and its complement
  reduce to `MC`; likewise `Cslib.SetCircuit.manyOneReducible_halting_MCRestricted`,
  `Cslib.SetCircuit.manyOneReducible_not_halting_MCRestricted`.
* `Cslib.SetCircuit.not_rePred_MC`, `Cslib.SetCircuit.not_rePred_not_MC`: `MC` is neither
  computably enumerable nor co-computably enumerable; likewise
  `Cslib.SetCircuit.not_rePred_MCRestricted`, `Cslib.SetCircuit.not_rePred_not_MCRestricted`.

## References

* [D. Barth, M. Beck, T. Dose, C. Glaßer, L. Michler, M. Technau, *Emptiness problems for integer
  circuits*][Barth2017EmptinessIntegerCircuits]
* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
* [P. McKenzie and K. W. Wagner, *The complexity of membership problems for circuits over sets of
  natural numbers*][McKenzieWagner2007]
-/

public section

namespace Cslib.SetCircuit

open Nat.RecursiveIn.KleenePost (halting)

/-- **Theorem 3.1** (lower bound). Every set truth-table reducible to the halting problem many-one
reduces to membership for circuits with at most two complex multiplications and one complex
addition, with the queried number always `0`. -/
theorem exists_reduction_MCRestricted {α : Type*} [Primcodable α] {A : Set α}
    (hA : Complexity.TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MCRestricted 2 1 :=
  let ⟨B, hB, hk, hl, h, hh, hred⟩ := Hardness.exists_witness
  exists_reduction_of_witness B hB hk hl h hh hred hA

/-- **Theorem 3.1** (lower bound) for the circuits `Cslib.Circuits.Circuit sig 0 1` of the
circuit framework: every set truth-table reducible to the halting problem is the set of `a` whose
computably constructed gate list `f a` is the code of a circuit whose output contains `0` and which
has at most two complex multiplications and one complex addition. -/
theorem exists_reduction_exists_circuit {α : Type*} [Primcodable α] {A : Set α}
    (hA : Complexity.TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔
      ∃ c : Circuits.Circuit sig 0 1, c.code = (f a).code ∧ 0 ∈ c.eval interp Fin.elim0 0 ∧
        complexCount .mul c.program ≤ 2 ∧ complexCount .add c.program ≤ 1 :=
  let ⟨f, hf, hred⟩ := exists_reduction_MCRestricted hA
  ⟨f, hf, fun a => (hred a).trans mem_MCRestricted_iff_exists_circuit⟩

/-- **Corollary 3.3** (lower bound), for the unrestricted membership problem `MC(∪, ∩, ‾, +, ×)`:
every set truth-table reducible to the halting problem many-one reduces to it, with the queried
number always `0`. -/
theorem exists_reduction_MC {α : Type*} [Primcodable α] {A : Set α}
    (hA : Complexity.TTReducible A halting) :
    ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MC :=
  let ⟨B, hB, _, _, h, hh, hred⟩ := Hardness.exists_witness
  let ⟨f, hf, H⟩ := exists_reduction_of_witness_spec B hB h hh hred hA
  ⟨f, hf, fun a =>
    let ⟨hwf, _, _, hA⟩ := H a
    hA.trans ⟨fun h0 => ⟨hwf, h0⟩, And.right⟩⟩

/-! ### Consequences -/

private theorem computable_instance {α : Type*} [Primcodable α] {f : α → Circuit}
    (hf : Computable f) : Computable fun a => (⟨f a, 0⟩ : Instance) :=
  (Primrec.of_equiv_symm (e := Instance.equivProd)).to_comp.comp (hf.pair (Computable.const 0))

/-- A many-one reduction, with query `0`, of a set truth-table reducible to the halting problem. -/
private theorem manyOneReducible_of_exists {α : Type*} [Primcodable α] {A : Set α}
    {S : Set Instance}
    (h : ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ S) :
    ManyOneReducible (· ∈ A) (· ∈ S) :=
  let ⟨_, hf, H⟩ := h
  ⟨_, computable_instance hf, H⟩

/-- **Theorem 3.1**: `MC_{2,1}` is complete for the sets truth-table reducible to the halting
problem under computable many-one reductions, which can always use the query `0`. -/
theorem ttReducible_halting_iff_exists_reduction_MCRestricted {α : Type*} [Primcodable α]
    {A : Set α} : Complexity.TTReducible A halting ↔
      ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MCRestricted 2 1 :=
  ⟨exists_reduction_MCRestricted, fun h => .of_manyOneReducible_left
    (manyOneReducible_of_exists h) (ttReducible_MCRestricted_halting 2 1)⟩

/-- **Corollary 3.3** (completeness of the unrestricted problem): `MC(∪, ∩, ‾, +, ×)` is complete
for the sets truth-table reducible to the halting problem under computable many-one reductions,
which can always use the query `0`. In the source this follows from Theorem 3.1 by the many-one
equivalence of `MC_{2,1}` and `MC` together with the upper bound Lemma 3.4. -/
theorem ttReducible_halting_iff_exists_reduction_MC {α : Type*} [Primcodable α] {A : Set α} :
    Complexity.TTReducible A halting ↔
      ∃ f : α → Circuit, Computable f ∧ ∀ a, a ∈ A ↔ (⟨f a, 0⟩ : Instance) ∈ MC :=
  ⟨exists_reduction_MC, fun h => .of_manyOneReducible_left (manyOneReducible_of_exists h)
    ttReducible_MC_halting⟩

/-- The halting problem many-one reduces to `MC_{2,1}`. -/
theorem manyOneReducible_halting_MCRestricted :
    ManyOneReducible (· ∈ halting) (· ∈ MCRestricted 2 1) :=
  manyOneReducible_of_exists (exists_reduction_MCRestricted (.refl _))

/-- The complement of the halting problem many-one reduces to `MC_{2,1}`. -/
theorem manyOneReducible_not_halting_MCRestricted :
    ManyOneReducible (· ∉ halting) (· ∈ MCRestricted 2 1) :=
  manyOneReducible_of_exists (A := haltingᶜ) (exists_reduction_MCRestricted (.compl_left (.refl _)))

/-- The halting problem many-one reduces to the membership problem `MC(∪, ∩, ‾, +, ×)`. -/
theorem manyOneReducible_halting_MC : ManyOneReducible (· ∈ halting) (· ∈ MC) :=
  manyOneReducible_of_exists (exists_reduction_MC (.refl _))

/-- The complement of the halting problem many-one reduces to `MC(∪, ∩, ‾, +, ×)`. -/
theorem manyOneReducible_not_halting_MC : ManyOneReducible (· ∉ halting) (· ∈ MC) :=
  manyOneReducible_of_exists (A := haltingᶜ) (exists_reduction_MC (.compl_left (.refl _)))

/-- The halting problem `halting` is not co-c.e.: the complement of the halting problem for
`Nat.Partrec.Code` at input `0` many-one reduces to its complement. -/
private theorem not_rePred_not_mem_halting : ¬REPred (· ∉ halting) := fun hre => by
  obtain ⟨K, hK, hKdom⟩ := Nat.RecursiveIn.KleenePost.exists_primrec_dom_iff_mem_halting
    (F := fun c : Nat.Partrec.Code => c.eval 0)
    (Nat.Partrec.Code.eval_part.comp Computable.id (Computable.const 0))
  exact ComputablePred.halting_problem_not_re 0 <|
    (hre.comp hK.to_comp).of_eq fun c => by rw [hKdom]

private theorem rePred_of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : ManyOneReducible p q) (hq : REPred q) : REPred p :=
  let ⟨_, hf, hpq⟩ := h
  (hq.comp hf).of_eq fun a => (hpq a).symm

private theorem manyOneReducible_not {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (h : ManyOneReducible p q) :
    ManyOneReducible (¬p ·) (¬q ·) :=
  let ⟨f, hf, hpq⟩ := h
  ⟨f, hf, fun a => not_congr (hpq a)⟩

/-- `MC_{2,1}` is not computably enumerable. -/
theorem not_rePred_MCRestricted : ¬REPred (· ∈ MCRestricted 2 1) := fun hre =>
  not_rePred_not_mem_halting <|
    rePred_of_manyOneReducible manyOneReducible_not_halting_MCRestricted hre

/-- The complement of `MC_{2,1}` is not computably enumerable. -/
theorem not_rePred_not_MCRestricted : ¬REPred (· ∉ MCRestricted 2 1) := fun hre =>
  not_rePred_not_mem_halting <|
    rePred_of_manyOneReducible (manyOneReducible_not manyOneReducible_halting_MCRestricted) hre

/-- The membership problem `MC(∪, ∩, ‾, +, ×)` is not computably enumerable. -/
theorem not_rePred_MC : ¬REPred (· ∈ MC) := fun hre =>
  not_rePred_not_mem_halting <| rePred_of_manyOneReducible manyOneReducible_not_halting_MC hre

/-- The complement of the membership problem `MC(∪, ∩, ‾, +, ×)` is not computably enumerable. -/
theorem not_rePred_not_MC : ¬REPred (· ∉ MC) := fun hre =>
  not_rePred_not_mem_halting <|
    rePred_of_manyOneReducible (manyOneReducible_not manyOneReducible_halting_MC) hre

end Cslib.SetCircuit
