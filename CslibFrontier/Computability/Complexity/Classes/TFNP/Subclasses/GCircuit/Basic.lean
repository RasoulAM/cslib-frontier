/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Algebra.Order.Floor.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Foundations.Data.Rat.Basic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized circuits and the `Poly3GCircuit` search problem

This module defines the nine-gate generalized circuit model and the `FNP` search problem
`Poly3GCircuit` of Chen, Deng, and Teng [ChenDengTeng2009] (Section 4.2, Figure 2, Theorem 4.7,
and Appendix B).

## Model and well-formedness

A generalized circuit `S : GCircuitCode` specifies a node count `numNodes` (`K = |V|`, encoded in
unary) and a list of gates `gates : List GCircuitGate`. Each gate has one of nine kinds
(`GCircuit.GateKind`): constant (`const`, `G_ζ`), constant scaling (`mulConst`, `G_{×ζ}`), copy
(`copy`, `G_=`), addition (`add`, `G_+`), subtraction (`sub`, `G_-`), brittle comparator (`lt`,
`G_<`), and Boolean logic gates (`or`, `G_∨`; `and`, `G_∧`; `not`, `G_¬`). Unlike Boolean circuits,
directed cycles among gates are allowed.

`GCircuitCode.WellFormed` enforces `4 ≤ K`, distinct gate output nodes (`v ≠ v'`), valid node
indices `< K`, `in1 ≠ in2` on binary gates, `in2 ≠ out` on `sub` (avoiding the column collision in
Figure 3's Class `L` subtraction gadget), `0 ≤ alpha ≤ 1 / K` on `const`, and `0 ≤ alpha ≤ 1` on
`mulConst`.

## Semantics, dyadic rounding, and dummy-node padding

For any ordered field `F` (specializing to both `ℚ` for `FNP` witnesses and `ℝ` for bimatrix Nash
reductions), `GCircuit.BoolValEps K ε b val` encodes `val =_{B, ε} 0` (`b = false`, `0 ≤ val ≤ ε`)
and `val =_{B, ε} 1` (`b = true`, `1 / K - ε ≤ val ≤ 1 / K + ε`). To track Boolean input margins
separately from output tolerances, `GCircuit.SatGateWith K ε_in ε_out` tests Boolean gate inputs at
`ε_in` and enforces outputs and arithmetic constraints at `ε_out`; `GCircuit.SatGate K ε` is the
diagonal specialization `SatGateWith K ε ε`, matching Figure 2 of [ChenDengTeng2009] verbatim.

We establish four foundational properties:
1. Mutual exclusivity of `BoolValEps` (`GCircuit.boolValEps_disjoint`) for `2 ≤ K`, `ε ≤ 1 / K ^ 3`.
2. Variance/monotonicity (`GCircuit.IsApproxSolutionWith.mono`) and perturbation stability
   (`GCircuit.IsApproxSolutionWith.of_approx`).
3. Dyadic rounding (`GCircuit.IsApproxSolutionWith.roundGrid`): rounding any
   `1 / (2 * K ^ 3)`-solution with `3 / (2 * K ^ 3)` Boolean input margin to multiples of
   `1 / (8 * K ^ 3)` yields a rational `1 / K ^ 3`-solution whose `encList encRat` bit-length is at
   most `K * (18 * K.size + 29)` (`O(K log K)`), fitting inside `gcircuitWitnessPoly`.
4. Dummy-node padding (`GCircuit.IsApproxSolution.padDummyNodes`, Appendix B of
   [ChenDengTeng2009], correcting the printed typo that scaled `G_{×ζ}` alongside `G_ζ`: only
   `const` scales by `K ^ (1 - b)`, while `mulConst` keeps its dimensionless multiplier `alpha`).
5. Native multi-tape Turing-machine `FNP` membership (`Poly3GCircuit_mem_FNP`).

## Main definitions

* `Cslib.Complexity.GCircuit.GateKind`, `Cslib.Complexity.GCircuit.encGateKind`.
* `Cslib.Complexity.GCircuit.GCircuitGate`, `Cslib.Complexity.GCircuit.encGCircuitGate`.
* `Cslib.Complexity.GCircuitCode`, `Cslib.Complexity.encGCircuit`,
  `Cslib.Complexity.GCircuitCode.WellFormed`, `Cslib.Complexity.GCircuitCode.wellFormedB`.
* `Cslib.Complexity.GCircuit.BoolValEps`, `Cslib.Complexity.GCircuit.SatGateWith`,
  `Cslib.Complexity.GCircuit.SatGate`, `Cslib.Complexity.GCircuit.IsApproxSolutionWith`,
  `Cslib.Complexity.GCircuit.IsApproxSolution`.
* `Cslib.Complexity.GCircuit.roundGridVal`, `Cslib.Complexity.GCircuit.roundGridList`,
  `Cslib.Complexity.GCircuitCode.padNodes`, `Cslib.Complexity.Poly3GCircuit`.

## Main results

* `Cslib.Complexity.GCircuit.boolValEps_disjoint`: Boolean `0` and `1` intervals are disjoint for
  `2 ≤ K` and `ε ≤ 1 / K ^ 3`.
* `Cslib.Complexity.GCircuit.IsApproxSolutionWith.mono`,
  `Cslib.Complexity.GCircuit.IsApproxSolutionWith.of_approx`: tolerance monotonicity and
  perturbation stability.
* `Cslib.Complexity.GCircuit.IsApproxSolutionWith.roundGrid`: dyadic grid rounding produces a
  polynomially bounded rational `1 / K ^ 3`-solution of `O(K log K)` bit-length.
* `Cslib.Complexity.GCircuit.IsApproxSolution.padDummyNodes`: Appendix B dummy-node precision
  amplification from `K ^ b` nodes (`1 / K ^ (3 * b)`) to `1 / K ^ (2 * b + 1)`.
* `Cslib.Complexity.Poly3GCircuit_mem_FNP`: `Poly3GCircuit ∈ FNP encGCircuit`.

## References

* [X. Chen, X. Deng, and S.-H. Teng, *Settling the Complexity of Computing Two-Player Nash
  Equilibria*][ChenDengTeng2009], Section 4.2 (Figure 2, Theorem 4.7) and Appendix B.
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009] (historical background).
* [C. Daskalakis, P. W. Goldberg, and C. H. Papadimitriou, *The Complexity of Computing a Nash
  Equilibrium*][DaskalakisGoldbergPapadimitriou2009CACM] (expository background).
* [P. W. Goldberg and C. H. Papadimitriou, *Reducibility Among Equilibrium
  Problems*][GoldbergPapadimitriou2006] (historical background).
* Reuses in-repo `TFNP`, inductive/structure/rational encodings, rational decoder, and
  polynomial-time arithmetic infrastructure authored by Christian Reitwiessner, Edward Lockhart,
  Karn Seth, Matthew Doty, OpenAI, and Samuel Schlesinger.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

namespace GCircuit

/-! ### Generalized circuit syntax and binary encoding -/

/-- The nine gate types of a generalized circuit (Section 4.2 of [ChenDengTeng2009]). -/
inductive GateKind where
  /-- Constant assignment `G_ζ` (`x[v] = α ± ε`). -/
  | const
  /-- Constant multiplication `G_{×ζ}` (`x[v] = min(α x[v₁], 1/K) ± ε`). -/
  | mulConst
  /-- Copy gate `G_=` (`x[v] = min(x[v₁], 1/K) ± ε`). -/
  | copy
  /-- Addition gate `G_+` (`x[v] = min(x[v₁] + x[v₂], 1/K) ± ε`). -/
  | add
  /-- Subtraction gate `G_-` (`min(x[v₁] - x[v₂], 1/K) - ε ≤ x[v] ≤ max(x[v₁] - x[v₂], 0) + ε`). -/
  | sub
  /-- Brittle comparator `G_<`. -/
  | lt
  /-- Logical OR gate `G_∨`. -/
  | or
  /-- Logical AND gate `G_∧`. -/
  | and
  /-- Logical NOT gate `G_¬`. -/
  | not
  deriving DecidableEq, Repr, Inhabited

/-- Right-nested sum encoding of `GateKind`. -/
enc_inductive encGateKind : GateKind where
  | const
  | mulConst
  | copy
  | add
  | sub
  | lt
  | or
  | and
  | not

attribute [nolint defsWithUnderscore] encGateKind_toSum encGateKind_elim

/-- A single gate `(kind, in1, in2, out, alpha)` in a generalized circuit. Unused node slots or
parameters default to `0`. -/
@[ext]
structure GCircuitGate where
  /-- Type of the gate. -/
  kind : GateKind
  /-- First input node index (`v₁`). -/
  in1 : ℕ
  /-- Second input node index (`v₂`). -/
  in2 : ℕ
  /-- Output node index (`v`). -/
  out : ℕ
  /-- Rational constant parameter `α` (used by `const` and `mulConst`). -/
  alpha : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GCircuitGate`: `kind` via `encGateKind`, binary node indices via `encNat`,
and rational parameter `alpha` via `encRat`. -/
enc_structure encGCircuitGate : GCircuitGate where
  kind : encGateKind,
  in1 : encNat,
  in2 : encNat,
  out : encNat,
  alpha : encRat

/-- Well-formedness predicate for a single gate in a `K`-node generalized circuit: valid node
indices `< K`, `in1 ≠ in2` for binary gates, `in2 ≠ out` for `sub` (Class `L` column collision
guard), `0 ≤ alpha ≤ 1 / K` for `const`, and `0 ≤ alpha ≤ 1` for `mulConst`. -/
def GCircuitGate.WellFormed (K : ℕ) (g : GCircuitGate) : Prop :=
  g.out < K ∧
    match g.kind with
    | .const => 0 ≤ g.alpha ∧ g.alpha ≤ (1 : ℚ) / (K : ℚ)
    | .mulConst => g.in1 < K ∧ 0 ≤ g.alpha ∧ g.alpha ≤ 1
    | .copy | .not => g.in1 < K
    | .add | .lt | .or | .and => g.in1 < K ∧ g.in2 < K ∧ g.in1 ≠ g.in2
    | .sub => g.in1 < K ∧ g.in2 < K ∧ g.in1 ≠ g.in2 ∧ g.in2 ≠ g.out

/-- Unfolding lemma for `GCircuitGate.WellFormed`. -/
theorem GCircuitGate.wellFormed_iff (K : ℕ) (g : GCircuitGate) :
    g.WellFormed K ↔
      g.out < K ∧
        match g.kind with
        | .const => 0 ≤ g.alpha ∧ g.alpha ≤ (1 : ℚ) / (K : ℚ)
        | .mulConst => g.in1 < K ∧ 0 ≤ g.alpha ∧ g.alpha ≤ 1
        | .copy | .not => g.in1 < K
        | .add | .lt | .or | .and => g.in1 < K ∧ g.in2 < K ∧ g.in1 ≠ g.in2
        | .sub => g.in1 < K ∧ g.in2 < K ∧ g.in1 ≠ g.in2 ∧ g.in2 ≠ g.out :=
  Iff.rfl

/-- Scale the constant parameter of a `const` gate by `1 / m`, leaving all other gates (including
dimensionless `mulConst` multipliers) unchanged. -/
@[expose] def GCircuitGate.scaleConst (m : ℕ) (g : GCircuitGate) : GCircuitGate :=
  match g.kind with
  | .const => { g with alpha := g.alpha / (m : ℚ) }
  | _ => g

@[simp, scoped grind =]
theorem GCircuitGate.scaleConst_kind (m : ℕ) (g : GCircuitGate) :
    (g.scaleConst m).kind = g.kind := by
  cases h : g.kind <;> simp [scaleConst, h]

@[simp, scoped grind =]
theorem GCircuitGate.scaleConst_out (m : ℕ) (g : GCircuitGate) :
    (g.scaleConst m).out = g.out := by
  cases h : g.kind <;> simp [scaleConst, h]

@[simp, scoped grind =]
theorem GCircuitGate.scaleConst_in1 (m : ℕ) (g : GCircuitGate) :
    (g.scaleConst m).in1 = g.in1 := by
  cases h : g.kind <;> simp [scaleConst, h]

@[simp, scoped grind =]
theorem GCircuitGate.scaleConst_in2 (m : ℕ) (g : GCircuitGate) :
    (g.scaleConst m).in2 = g.in2 := by
  cases h : g.kind <;> simp [scaleConst, h]

end GCircuit

open GCircuit

/-- An explicitly presented generalized circuit `S = (V, T)` with `V = {0, ..., numNodes - 1}`
(encoded in unary) and gate list `gates`. -/
@[ext]
structure GCircuitCode where
  /-- Number of circuit nodes `K = |V|`, encoded in unary. -/
  numNodes : ℕ
  /-- List of generalized gates `T`. -/
  gates : List GCircuitGate
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `GCircuitCode`: unary node count `numNodes`, followed by the framed list of
gates under `encGCircuitGate`. -/
enc_structure encGCircuit : GCircuitCode where
  numNodes : encUnary,
  gates : (encList encGCircuitGate)

/-- The node count `S.numNodes` is bounded by the encoded bit-length of `S`. -/
theorem GCircuitCode.numNodes_le_length_encGCircuit (S : GCircuitCode) :
    S.numNodes ≤ (encGCircuit S).length := by
  simpa [encUnary_apply] using encGCircuit_numNodes_length_le S

scoped grind_pattern GCircuitCode.numNodes_le_length_encGCircuit => encGCircuit S

namespace GCircuitCode

/-- Syntactic well-formedness of a generalized circuit `S`: `4 ≤ S.numNodes`, distinct gate output
nodes, and every gate satisfies `GCircuitGate.WellFormed S.numNodes`. -/
def WellFormed (S : GCircuitCode) : Prop :=
  4 ≤ S.numNodes ∧ (S.gates.map GCircuitGate.out).Nodup ∧
    ∀ g ∈ S.gates, g.WellFormed S.numNodes

/-- Unfolding lemma for `GCircuitCode.WellFormed`. -/
theorem wellFormed_iff (S : GCircuitCode) :
    S.WellFormed ↔ 4 ≤ S.numNodes ∧ (S.gates.map GCircuitGate.out).Nodup ∧
      ∀ g ∈ S.gates, g.WellFormed S.numNodes :=
  Iff.rfl

/-- Decidable check for a single gate's well-formedness in a `K`-node circuit. -/
@[expose] def wellFormedGateB (K : ℕ) (g : GCircuitGate) : Bool :=
  let invK : ℚ := (1 : ℚ) / (K : ℚ)
  decide (g.out < K) &&
    if encGateKind_const_matches g.kind then
      decide ((0 : ℚ) ≤ g.alpha) && decide (g.alpha ≤ invK)
    else if encGateKind_mulConst_matches g.kind then
      decide (g.in1 < K) && decide ((0 : ℚ) ≤ g.alpha) && decide (g.alpha ≤ 1)
    else if encGateKind_copy_matches g.kind || encGateKind_not_matches g.kind then
      decide (g.in1 < K)
    else if encGateKind_sub_matches g.kind then
      decide (g.in1 < K) && decide (g.in2 < K) && decide (g.in1 ≠ g.in2) && decide (g.in2 ≠ g.out)
    else
      decide (g.in1 < K) && decide (g.in2 < K) && decide (g.in1 ≠ g.in2)

/-- Decidable well-formedness check for `GCircuitCode`. -/
@[expose] def wellFormedB (S : GCircuitCode) : Bool :=
  decide (4 ≤ S.numNodes) &&
    (S.gates.zipIdx.all fun x =>
      S.gates.zipIdx.all fun y => decide (x.2 = y.2) || decide (x.1.out ≠ y.1.out)) &&
    S.gates.all (wellFormedGateB S.numNodes)

theorem wellFormedGate_iff_wellFormedGateB (K : ℕ) (g : GCircuitGate) :
    g.WellFormed K ↔ wellFormedGateB K g = true := by
  cases h : g.kind <;>
    simp [GCircuitGate.WellFormed, wellFormedGateB, h, encGateKind_const_matches,
      encGateKind_mulConst_matches, encGateKind_copy_matches, encGateKind_not_matches,
      encGateKind_sub_matches, and_assoc]

theorem wellFormed_iff_wellFormedB (S : GCircuitCode) :
    S.WellFormed ↔ S.wellFormedB = true := by
  have hnodup : (S.gates.map GCircuitGate.out).Nodup ↔
      (S.gates.zipIdx.all fun x =>
        S.gates.zipIdx.all fun y => decide (x.2 = y.2) || decide (x.1.out ≠ y.1.out)) = true := by
    rw [List.nodup_iff_injective_getElem, List.all_eq_true]
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
    constructor
    · intro hinj x hx y hy
      by_cases hij : x.2 = y.2
      · exact Or.inl hij
      · right
        intro heq
        have hi' : x.2 < S.gates.length := by
          simpa using Option.isSome_iff_exists.mpr ⟨x.1, hx⟩
        have hj' : y.2 < S.gates.length := by
          simpa using Option.isSome_iff_exists.mpr ⟨y.1, hy⟩
        have hxi : S.gates[x.2] = x.1 :=
          Option.some_injective _ (by rw [← hx, List.getElem?_eq_getElem hi'])
        have hyj : S.gates[y.2] = y.1 :=
          Option.some_injective _ (by rw [← hy, List.getElem?_eq_getElem hj'])
        have hmaps : (S.gates.map GCircuitGate.out)[x.2]'(by simpa using hi') =
            (S.gates.map GCircuitGate.out)[y.2]'(by simpa using hj') := by
          simp [hxi, hyj, heq]
        exact hij (congrArg Fin.val (hinj (a₁ := ⟨x.2, by simpa using hi'⟩)
          (a₂ := ⟨y.2, by simpa using hj'⟩) hmaps))
    · intro hall i j heq
      have hi : i.val < S.gates.length := by simpa using i.isLt
      have hj : j.val < S.gates.length := by simpa using j.isLt
      have hpair := hall (S.gates[i.val], i.val) (List.getElem?_eq_getElem hi)
        (S.gates[j.val], j.val) (List.getElem?_eq_getElem hj)
      rcases hpair with hij | hne
      · exact Fin.ext hij
      · exact absurd (by simpa using heq) hne
  simp only [WellFormed, wellFormedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    ← wellFormedGate_iff_wellFormedGateB, hnodup, and_assoc]

/-- Pad `S` to `m * S.numNodes` nodes by adding `(m - 1) * S.numNodes` dummy nodes and scaling each
`const` gate's `alpha` by `1 / m` (Appendix B of [ChenDengTeng2009], keeping `mulConst` unchanged).
-/
@[expose] def padNodes (S : GCircuitCode) (m : ℕ) : GCircuitCode where
  numNodes := m * S.numNodes
  gates := S.gates.map (GCircuitGate.scaleConst m)

@[simp, scoped grind =]
theorem numNodes_padNodes (S : GCircuitCode) (m : ℕ) :
    (S.padNodes m).numNodes = m * S.numNodes := rfl

@[simp, scoped grind =]
theorem gates_padNodes (S : GCircuitCode) (m : ℕ) :
    (S.padNodes m).gates = S.gates.map (GCircuitGate.scaleConst m) := rfl

/-- Padding by any positive multiplier `1 ≤ m` preserves syntactic well-formedness. -/
theorem WellFormed.padNodes {S : GCircuitCode} (hS : S.WellFormed) {m : ℕ} (hm : 1 ≤ m) :
    (S.padNodes m).WellFormed := by
  obtain ⟨h4, hnodup, hgates⟩ := hS
  have hle : S.numNodes ≤ m * S.numNodes := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by simp only [numNodes_padNodes]; omega, ?_, ?_⟩
  · have hmap : ((S.padNodes m).gates.map GCircuitGate.out) = S.gates.map GCircuitGate.out := by
      simp [GCircuitCode.padNodes, Function.comp_def]
    rwa [hmap]
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨hout, hkind⟩ := hgates g hg
    simp only [numNodes_padNodes]
    refine ⟨lt_of_lt_of_le (by simpa using hout) hle, ?_⟩
    have hmpos : (0 : ℚ) < (m : ℚ) := by positivity
    cases hk : g.kind <;> simp only [GCircuitGate.scaleConst, hk] at hkind ⊢
    · rcases hkind with ⟨h0, h1⟩
      refine ⟨div_nonneg h0 hmpos.le, ?_⟩
      have hdiv := div_le_div_of_nonneg_right h1 hmpos.le
      simpa only [div_div, Nat.cast_mul, mul_comm (S.numNodes : ℚ)] using hdiv
    · exact ⟨lt_of_lt_of_le hkind.1 hle, hkind.2⟩
    · exact lt_of_lt_of_le hkind hle
    · exact ⟨lt_of_lt_of_le hkind.1 hle, lt_of_lt_of_le hkind.2.1 hle, hkind.2.2⟩
    · exact ⟨lt_of_lt_of_le hkind.1 hle, lt_of_lt_of_le hkind.2.1 hle, hkind.2.2.1, hkind.2.2.2⟩
    · exact ⟨lt_of_lt_of_le hkind.1 hle, lt_of_lt_of_le hkind.2.1 hle, hkind.2.2⟩
    · exact ⟨lt_of_lt_of_le hkind.1 hle, lt_of_lt_of_le hkind.2.1 hle, hkind.2.2⟩
    · exact ⟨lt_of_lt_of_le hkind.1 hle, lt_of_lt_of_le hkind.2.1 hle, hkind.2.2⟩
    · exact lt_of_lt_of_le hkind hle

end GCircuitCode

namespace GCircuit

/-! ### Generalized circuit semantics over an ordered field `F` -/

section Semantics

variable {F : Type*} [Field F] [LinearOrder F]

/-- Boolean value encoding `val =_{B, ε} b` at scale `1 / K` (Section 4.2 of [ChenDengTeng2009]):
`false` corresponds to `[0, ε]` and `true` corresponds to `[1 / K - ε, 1 / K + ε]`. -/
def BoolValEps (K : ℕ) (ε : F) : Bool → F → Prop
  | false, val => 0 ≤ val ∧ val ≤ ε
  | true, val => (1 : F) / (K : F) - ε ≤ val ∧ val ≤ (1 : F) / (K : F) + ε

@[simp, scoped grind =]
theorem boolValEps_false_iff (K : ℕ) (ε val : F) :
    BoolValEps K ε false val ↔ 0 ≤ val ∧ val ≤ ε :=
  Iff.rfl

@[simp, scoped grind =]
theorem boolValEps_true_iff (K : ℕ) (ε val : F) :
    BoolValEps K ε true val ↔ (1 : F) / (K : F) - ε ≤ val ∧ val ≤ (1 : F) / (K : F) + ε :=
  Iff.rfl

/-- `BoolValEps` is covariant in the tolerance `ε`. -/
theorem BoolValEps.mono [IsStrictOrderedRing F] {K : ℕ} {ε₁ ε₂ val : F} {b : Bool}
    (hε : ε₁ ≤ ε₂) (h : BoolValEps K ε₁ b val) : BoolValEps K ε₂ b val := by
  cases b with
  | false => exact ⟨h.1, h.2.trans hε⟩
  | true => exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Mutual exclusivity of Boolean `0` and `1` intervals whenever `2 * ε < 1 / K`. -/
theorem boolValEps_disjoint_of_two_mul_lt [IsStrictOrderedRing F] {K : ℕ} {ε val : F}
    (hsep : 2 * ε < (1 : F) / (K : F)) :
    ¬ (BoolValEps K ε false val ∧ BoolValEps K ε true val) := by
  rintro ⟨⟨-, h0⟩, ⟨h1, -⟩⟩
  linarith

/-- Mutual exclusivity of Boolean `0` and `1` intervals for `2 ≤ K` and `ε ≤ 1 / K ^ 3`
(in particular, for every well-formed circuit where `4 ≤ K`). -/
theorem boolValEps_disjoint [IsStrictOrderedRing F] {K : ℕ} {ε val : F} (hK : 2 ≤ K)
    (hε : ε ≤ (1 : F) / (K : F) ^ 3) :
    ¬ (BoolValEps K ε false val ∧ BoolValEps K ε true val) := by
  apply boolValEps_disjoint_of_two_mul_lt
  have hKpos : (0 : F) < (K : F) := by positivity
  have hK2 : (2 : F) ≤ (K : F) := by exact_mod_cast hK
  have h2lt : (2 : F) < (K : F) ^ 2 := by nlinarith
  have hlt : 2 * ((1 : F) / (K : F) ^ 3) < (1 : F) / (K : F) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hKpos]
    nlinarith
  linarith

/-- Perturbing a nonnegative value by at most `δ` widens its `BoolValEps` tolerance by `δ`. -/
theorem BoolValEps.of_abs_sub_le [IsStrictOrderedRing F] {K : ℕ} {ε δ val val' : F} {b : Bool}
    (hnn : 0 ≤ val') (hdiff : |val' - val| ≤ δ) (h : BoolValEps K ε b val) :
    BoolValEps K (ε + δ) b val' := by
  have ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hdiff
  cases b with
  | false => exact ⟨hnn, by linarith [h.2]⟩
  | true => exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Two-tolerance gate constraint `SatGateWith K ε_in ε_out g x`: Boolean gate inputs are tested at
`ε_in` and all outputs and arithmetic constraints hold at `ε_out`. -/
def SatGateWith (K : ℕ) (ε_in ε_out : F) (g : GCircuitGate) (x : ℕ → F) : Prop :=
  match g.kind with
  | .const =>
      (g.alpha : F) - ε_out ≤ x g.out ∧ x g.out ≤ (g.alpha : F) + ε_out
  | .mulConst =>
      min ((g.alpha : F) * x g.in1) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
        x g.out ≤ min ((g.alpha : F) * x g.in1) ((1 : F) / (K : F)) + ε_out
  | .copy =>
      min (x g.in1) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
        x g.out ≤ min (x g.in1) ((1 : F) / (K : F)) + ε_out
  | .add =>
      min (x g.in1 + x g.in2) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
        x g.out ≤ min (x g.in1 + x g.in2) ((1 : F) / (K : F)) + ε_out
  | .sub =>
      min (x g.in1 - x g.in2) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
        x g.out ≤ max (x g.in1 - x g.in2) 0 + ε_out
  | .lt =>
      (x g.in1 < x g.in2 - ε_out → BoolValEps K ε_out true (x g.out)) ∧
        (x g.in2 + ε_out < x g.in1 → BoolValEps K ε_out false (x g.out))
  | .or =>
      ((BoolValEps K ε_in true (x g.in1) ∨ BoolValEps K ε_in true (x g.in2)) →
          BoolValEps K ε_out true (x g.out)) ∧
        ((BoolValEps K ε_in false (x g.in1) ∧ BoolValEps K ε_in false (x g.in2)) →
          BoolValEps K ε_out false (x g.out))
  | .and =>
      ((BoolValEps K ε_in false (x g.in1) ∨ BoolValEps K ε_in false (x g.in2)) →
          BoolValEps K ε_out false (x g.out)) ∧
        ((BoolValEps K ε_in true (x g.in1) ∧ BoolValEps K ε_in true (x g.in2)) →
          BoolValEps K ε_out true (x g.out))
  | .not =>
      (BoolValEps K ε_in true (x g.in1) → BoolValEps K ε_out false (x g.out)) ∧
        (BoolValEps K ε_in false (x g.in1) → BoolValEps K ε_out true (x g.out))

/-- Standard single-tolerance gate constraint `P[T, ε]` (Figure 2 of [ChenDengTeng2009]). -/
def SatGate (K : ℕ) (ε : F) (g : GCircuitGate) (x : ℕ → F) : Prop :=
  SatGateWith K ε ε g x

/-- Unfolding lemma for `SatGate`. -/
theorem satGate_iff (K : ℕ) (ε : F) (g : GCircuitGate) (x : ℕ → F) :
    SatGate K ε g x ↔ SatGateWith K ε ε g x :=
  Iff.rfl

/-- Unfolding lemma for `SatGateWith`. -/
theorem satGateWith_iff (K : ℕ) (ε_in ε_out : F) (g : GCircuitGate) (x : ℕ → F) :
    SatGateWith K ε_in ε_out g x ↔
      match g.kind with
      | .const =>
          (g.alpha : F) - ε_out ≤ x g.out ∧ x g.out ≤ (g.alpha : F) + ε_out
      | .mulConst =>
          min ((g.alpha : F) * x g.in1) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
            x g.out ≤ min ((g.alpha : F) * x g.in1) ((1 : F) / (K : F)) + ε_out
      | .copy =>
          min (x g.in1) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
            x g.out ≤ min (x g.in1) ((1 : F) / (K : F)) + ε_out
      | .add =>
          min (x g.in1 + x g.in2) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
            x g.out ≤ min (x g.in1 + x g.in2) ((1 : F) / (K : F)) + ε_out
      | .sub =>
          min (x g.in1 - x g.in2) ((1 : F) / (K : F)) - ε_out ≤ x g.out ∧
            x g.out ≤ max (x g.in1 - x g.in2) 0 + ε_out
      | .lt =>
          (x g.in1 < x g.in2 - ε_out → BoolValEps K ε_out true (x g.out)) ∧
            (x g.in2 + ε_out < x g.in1 → BoolValEps K ε_out false (x g.out))
      | .or =>
          ((BoolValEps K ε_in true (x g.in1) ∨ BoolValEps K ε_in true (x g.in2)) →
              BoolValEps K ε_out true (x g.out)) ∧
            ((BoolValEps K ε_in false (x g.in1) ∧ BoolValEps K ε_in false (x g.in2)) →
              BoolValEps K ε_out false (x g.out))
      | .and =>
          ((BoolValEps K ε_in false (x g.in1) ∨ BoolValEps K ε_in false (x g.in2)) →
              BoolValEps K ε_out false (x g.out)) ∧
            ((BoolValEps K ε_in true (x g.in1) ∧ BoolValEps K ε_in true (x g.in2)) →
              BoolValEps K ε_out true (x g.out))
      | .not =>
          (BoolValEps K ε_in true (x g.in1) → BoolValEps K ε_out false (x g.out)) ∧
            (BoolValEps K ε_in false (x g.in1) → BoolValEps K ε_out true (x g.out)) :=
  Iff.rfl

/-- Two-tolerance approximate solution of `S`: every node lies in `[0, 1 / K + ε_out]` and every
gate satisfies `SatGateWith S.numNodes ε_in ε_out`. -/
def IsApproxSolutionWith (S : GCircuitCode) (ε_in ε_out : F) (x : ℕ → F) : Prop :=
  (∀ v < S.numNodes, 0 ≤ x v ∧ x v ≤ (1 : F) / (S.numNodes : F) + ε_out) ∧
    ∀ g ∈ S.gates, SatGateWith S.numNodes ε_in ε_out g x

/-- Unfolding lemma for `IsApproxSolutionWith`. -/
theorem isApproxSolutionWith_iff (S : GCircuitCode) (ε_in ε_out : F) (x : ℕ → F) :
    IsApproxSolutionWith S ε_in ε_out x ↔
      (∀ v < S.numNodes, 0 ≤ x v ∧ x v ≤ (1 : F) / (S.numNodes : F) + ε_out) ∧
        ∀ g ∈ S.gates, SatGateWith S.numNodes ε_in ε_out g x :=
  Iff.rfl

/-- Standard `ε`-approximate solution of a generalized circuit (Section 4.2 of
[ChenDengTeng2009]). -/
def IsApproxSolution (S : GCircuitCode) (ε : F) (x : ℕ → F) : Prop :=
  IsApproxSolutionWith S ε ε x

/-- Unfolding lemma for `IsApproxSolution`. -/
theorem isApproxSolution_iff (S : GCircuitCode) (ε : F) (x : ℕ → F) :
    IsApproxSolution S ε x ↔
      (∀ v < S.numNodes, 0 ≤ x v ∧ x v ≤ (1 : F) / (S.numNodes : F) + ε) ∧
        ∀ g ∈ S.gates, SatGate S.numNodes ε g x :=
  Iff.rfl

/-- `SatGateWith` is contravariant in `ε_in` and covariant in `ε_out`. -/
theorem SatGateWith.mono [IsStrictOrderedRing F] {K : ℕ} {ε_in ε_in' ε_out ε_out' : F}
    {g : GCircuitGate} {x : ℕ → F} (hin : ε_in' ≤ ε_in) (hout : ε_out ≤ ε_out')
    (h : SatGateWith K ε_in ε_out g x) : SatGateWith K ε_in' ε_out' g x := by
  cases hk : g.kind <;> simp only [SatGateWith, hk] at h ⊢
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨fun hlt => (h.1 (by linarith)).mono hout, fun hgt => (h.2 (by linarith)).mono hout⟩
  · exact ⟨fun hor => (h.1 (hor.imp (·.mono hin) (·.mono hin))).mono hout,
      fun hand => (h.2 ⟨hand.1.mono hin, hand.2.mono hin⟩).mono hout⟩
  · exact ⟨fun hor => (h.1 (hor.imp (·.mono hin) (·.mono hin))).mono hout,
      fun hand => (h.2 ⟨hand.1.mono hin, hand.2.mono hin⟩).mono hout⟩
  · exact ⟨fun ht => (h.1 (ht.mono hin)).mono hout, fun hf => (h.2 (hf.mono hin)).mono hout⟩

/-- `IsApproxSolutionWith` is contravariant in `ε_in` and covariant in `ε_out`. -/
theorem IsApproxSolutionWith.mono [IsStrictOrderedRing F] {S : GCircuitCode}
    {ε_in ε_in' ε_out ε_out' : F} {x : ℕ → F} (hin : ε_in' ≤ ε_in) (hout : ε_out ≤ ε_out')
    (h : IsApproxSolutionWith S ε_in ε_out x) : IsApproxSolutionWith S ε_in' ε_out' x :=
  ⟨fun v hv => ⟨(h.1 v hv).1, by linarith [(h.1 v hv).2]⟩,
    fun g hg => (h.2 g hg).mono hin hout⟩

/-- Any two-tolerance solution with `ε_out ≤ ε ≤ ε_in` is a standard `ε`-approximate solution. -/
theorem IsApproxSolution.of_approxWith [IsStrictOrderedRing F] {S : GCircuitCode}
    {ε_in ε_out ε : F} {x : ℕ → F} (hout : ε_out ≤ ε) (hin : ε ≤ ε_in)
    (h : IsApproxSolutionWith S ε_in ε_out x) : IsApproxSolution S ε x :=
  h.mono hin hout

/-- Transfer `BoolValEps` along `Rat.cast : ℚ → F`. -/
theorem boolValEps_ratCast_iff [IsStrictOrderedRing F] (K : ℕ) (ε : ℚ) (b : Bool) (val : ℚ) :
    BoolValEps K (ε : F) b (val : F) ↔ BoolValEps K ε b val := by
  have hinv : (1 : F) / (K : F) = (((1 : ℚ) / (K : ℚ) : ℚ) : F) := by push_cast; rfl
  cases b with
  | false => simp [BoolValEps]
  | true =>
    simp only [BoolValEps, hinv, ← Rat.cast_sub, ← Rat.cast_add, Rat.cast_le]

/-- Transfer `SatGateWith` along `Rat.cast : ℚ → F`. -/
theorem satGateWith_ratCast_iff [IsStrictOrderedRing F] (K : ℕ) (ε_in ε_out : ℚ)
    (g : GCircuitGate) (x : ℕ → ℚ) :
    SatGateWith K (ε_in : F) (ε_out : F) g (fun v => (x v : F)) ↔
      SatGateWith K ε_in ε_out g x := by
  have hinv : (1 : F) / (K : F) = (((1 : ℚ) / (K : ℚ) : ℚ) : F) := by push_cast; rfl
  have h0 : (0 : F) = ((0 : ℚ) : F) := by simp
  cases hk : g.kind <;>
    simp only [SatGateWith, hk, hinv, h0, boolValEps_ratCast_iff, ← Rat.cast_mul, ← Rat.cast_add,
      ← Rat.cast_sub, ← Rat.cast_min, ← Rat.cast_max, Rat.cast_le, Rat.cast_lt, Rat.cast_id]

/-- Transfer `IsApproxSolutionWith` along `Rat.cast : ℚ → F`. -/
theorem isApproxSolutionWith_ratCast_iff [IsStrictOrderedRing F] (S : GCircuitCode)
    (ε_in ε_out : ℚ) (x : ℕ → ℚ) :
    IsApproxSolutionWith S (ε_in : F) (ε_out : F) (fun v => (x v : F)) ↔
      IsApproxSolutionWith S ε_in ε_out x := by
  have hinv : (1 : F) / (S.numNodes : F) = (((1 : ℚ) / (S.numNodes : ℚ) : ℚ) : F) := by
    push_cast; rfl
  simp only [IsApproxSolutionWith, satGateWith_ratCast_iff, hinv, ← Rat.cast_add, Rat.cast_le,
    Rat.cast_nonneg]

/-! ### Perturbation stability and dyadic `1 / (8 * K ^ 3)` grid rounding -/

private lemma satGate_of_approx [IsStrictOrderedRing F] {K : ℕ} {ε_in ε_out ε δ : F}
    {g : GCircuitGate} {x x' : ℕ → F} (hg : g.WellFormed K)
    (h1 : ε_out + 3 * δ ≤ ε) (h2 : ε + δ ≤ ε_in)
    (hnnx : ∀ v < K, 0 ≤ x v) (hnn : ∀ v < K, 0 ≤ x' v) (hdiff : ∀ v < K, |x' v - x v| ≤ δ)
    (hsat : SatGateWith K ε_in ε_out g x) :
    SatGate K ε g x' := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdiff g.out hg.1)
  have hdv := abs_sub_le_iff.mp (hdiff g.out hg.1)
  have hnnv : 0 ≤ x' g.out := hnn g.out hg.1
  have hmin_le (a b : F) :
      |min a ((1 : F) / (K : F)) - min b ((1 : F) / (K : F))| ≤ |a - b| := by
    simpa using abs_min_sub_min_le_max a ((1 : F) / (K : F)) b ((1 : F) / (K : F))
  have b_back : ∀ v < K, ∀ b, BoolValEps K ε b (x' v) → BoolValEps K ε_in b (x v) :=
    fun v hv b hb => (hb.of_abs_sub_le (hnnx v hv) (by rw [abs_sub_comm]; exact hdiff v hv)).mono h2
  have b_fwd : ∀ b, BoolValEps K ε_out b (x g.out) → BoolValEps K ε b (x' g.out) :=
    fun b hb => (hb.of_abs_sub_le hnnv (hdiff g.out hg.1)).mono (by linarith)
  obtain ⟨-, hgk⟩ := hg
  cases hk : g.kind <;> simp only [SatGate, SatGateWith, hk] at hgk hsat ⊢
  · exact ⟨by linarith [hsat.1, hdv.1], by linarith [hsat.2, hdv.2]⟩
  · have hα0 : (0 : F) ≤ (g.alpha : F) := by exact_mod_cast hgk.2.1
    have hα1 : (g.alpha : F) ≤ 1 := by exact_mod_cast hgk.2.2
    have hmul : |(g.alpha : F) * x' g.in1 - (g.alpha : F) * x g.in1| ≤ δ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hα0]
      exact (mul_le_mul_of_nonneg_left (hdiff g.in1 hgk.1) hα0).trans (by nlinarith)
    have hmin := abs_sub_le_iff.mp ((hmin_le _ _).trans hmul)
    exact ⟨by linarith [hsat.1, hdv.1, hmin.1], by linarith [hsat.2, hdv.2, hmin.2]⟩
  · have hmin := abs_sub_le_iff.mp ((hmin_le _ _).trans (hdiff g.in1 hgk))
    exact ⟨by linarith [hsat.1, hdv.1, hmin.1], by linarith [hsat.2, hdv.2, hmin.2]⟩
  · have hsum : |(x' g.in1 + x' g.in2) - (x g.in1 + x g.in2)| ≤ 2 * δ := by
      have heq : (x' g.in1 + x' g.in2) - (x g.in1 + x g.in2) =
          (x' g.in1 - x g.in1) + (x' g.in2 - x g.in2) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith [hdiff g.in1 hgk.1, hdiff g.in2 hgk.2.1])
    have hmin := abs_sub_le_iff.mp ((hmin_le _ _).trans hsum)
    exact ⟨by linarith [hsat.1, hdv.1, hmin.1], by linarith [hsat.2, hdv.2, hmin.2]⟩
  · have hsub : |(x' g.in1 - x' g.in2) - (x g.in1 - x g.in2)| ≤ 2 * δ := by
      have heq : (x' g.in1 - x' g.in2) - (x g.in1 - x g.in2) =
          (x' g.in1 - x g.in1) - (x' g.in2 - x g.in2) := by ring
      rw [heq]
      exact (abs_sub _ _).trans (by linarith [hdiff g.in1 hgk.1, hdiff g.in2 hgk.2.1])
    have hmin := abs_sub_le_iff.mp ((hmin_le _ _).trans hsub)
    have hmax := abs_sub_le_iff.mp ((abs_max_sub_max_le_abs _ _ (0 : F)).trans hsub)
    exact ⟨by linarith [hsat.1, hdv.1, hmin.1], by linarith [hsat.2, hdv.2, hmax.2]⟩
  · have hd1 := abs_sub_le_iff.mp (hdiff g.in1 hgk.1)
    have hd2 := abs_sub_le_iff.mp (hdiff g.in2 hgk.2.1)
    exact ⟨fun hlt => b_fwd true (hsat.1 (by linarith)),
      fun hgt => b_fwd false (hsat.2 (by linarith))⟩
  · exact ⟨fun hor =>
        b_fwd true (hsat.1 (hor.imp (b_back _ hgk.1 true) (b_back _ hgk.2.1 true))),
      fun hand =>
        b_fwd false (hsat.2 ⟨b_back _ hgk.1 false hand.1, b_back _ hgk.2.1 false hand.2⟩)⟩
  · exact ⟨fun hor =>
        b_fwd false (hsat.1 (hor.imp (b_back _ hgk.1 false) (b_back _ hgk.2.1 false))),
      fun hand =>
        b_fwd true (hsat.2 ⟨b_back _ hgk.1 true hand.1, b_back _ hgk.2.1 true hand.2⟩)⟩
  · exact ⟨fun ht => b_fwd false (hsat.1 (b_back _ hgk true ht)),
      fun hf => b_fwd true (hsat.2 (b_back _ hgk false hf))⟩

/-- **Perturbation stability**: perturbing a two-tolerance approximate solution `x` of a
well-formed generalized circuit `S` by at most `δ` on every node (staying nonnegative) produces a
standard `ε`-approximate solution whenever `ε_out + 3 * δ ≤ ε` and `ε + δ ≤ ε_in`. -/
theorem IsApproxSolutionWith.of_approx [IsStrictOrderedRing F] {S : GCircuitCode}
    {ε_in ε_out ε δ : F} {x x' : ℕ → F} (hS : S.WellFormed)
    (h1 : ε_out + 3 * δ ≤ ε) (h2 : ε + δ ≤ ε_in)
    (hnn : ∀ v < S.numNodes, 0 ≤ x' v) (hdiff : ∀ v < S.numNodes, |x' v - x v| ≤ δ)
    (hx : IsApproxSolutionWith S ε_in ε_out x) :
    IsApproxSolution S ε x' := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdiff 0 (by have := hS.1; omega))
  refine ⟨fun v hv => ⟨hnn v hv, ?_⟩, fun g hg => ?_⟩
  · have hd := (abs_sub_le_iff.mp (hdiff v hv)).1
    linarith [(hx.1 v hv).2]
  · exact satGate_of_approx (hS.2.2 g hg) h1 h2 (fun v hv => (hx.1 v hv).1) hnn hdiff (hx.2 g hg)

/-- Round a field element `val` down to the nearest multiple of `1 / (8 * K ^ 3)`. -/
@[expose] def roundGridVal [FloorRing F] (K : ℕ) (val : F) : ℚ :=
  ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : ℚ) / (8 * (K : ℚ) ^ 3)

/-- Round the first `K` coordinates of `x : ℕ → F` onto the `1 / (8 * K ^ 3)` dyadic grid. -/
@[expose] def roundGridList [FloorRing F] (K : ℕ) (x : ℕ → F) : List ℚ :=
  (List.range K).map fun v => roundGridVal K (x v)

@[simp, scoped grind =]
theorem length_roundGridList [FloorRing F] (K : ℕ) (x : ℕ → F) :
    (roundGridList K x).length = K := by
  simp [roundGridList]

@[scoped grind =]
theorem getD_roundGridList [FloorRing F] {K v : ℕ} (x : ℕ → F) (hv : v < K) :
    (roundGridList K x).getD v 0 = roundGridVal K (x v) := by
  rw [roundGridList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hv), List.getElem_range]
  rfl

/-- Error and nonnegativity bounds for `roundGridVal K val` when `1 ≤ K` and `0 ≤ val`. -/
theorem roundGridVal_bounds [IsStrictOrderedRing F] [FloorRing F] {K : ℕ} (hK : 1 ≤ K)
    {val : F} (hnn : 0 ≤ val) :
    0 ≤ roundGridVal K val ∧
      |(roundGridVal K val : F) - val| ≤ (1 : F) / (8 * (K : F) ^ 3) := by
  have hMposQ : (0 : ℚ) < 8 * (K : ℚ) ^ 3 := by positivity
  have hMposF : (0 : F) < 8 * (K : F) ^ 3 := by positivity
  have hfl0 : (0 : ℤ) ≤ ⌊(8 * (K : F) ^ 3) * val⌋ := Int.floor_nonneg.mpr (by positivity)
  have hfl_le : ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : F) ≤ (8 * (K : F) ^ 3) * val :=
    Int.floor_le _
  have hlt_fl : (8 * (K : F) ^ 3) * val < ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : F) + 1 :=
    Int.lt_floor_add_one _
  have hcast : (roundGridVal K val : F) =
      ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : F) / (8 * (K : F) ^ 3) := by
    simp [roundGridVal]
  refine ⟨div_nonneg (by exact_mod_cast hfl0) hMposQ.le, ?_⟩
  rw [hcast, abs_sub_le_iff]
  have hle1 : ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : F) / (8 * (K : F) ^ 3) ≤ val :=
    (div_le_iff₀ hMposF).mpr (by linarith)
  have hle2 : val - (1 : F) / (8 * (K : F) ^ 3) ≤
      ((⌊(8 * (K : F) ^ 3) * val⌋ : ℤ) : F) / (8 * (K : F) ^ 3) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hMposF]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Encoded bit-length bound for a single grid-rounded rational `roundGridVal K val`:
`O(log K)` bits (`≤ 9 * K.size + 14`) whenever `0 ≤ val ≤ 1 / K + 1 / (2 * K ^ 3)`. -/
theorem length_encRat_roundGridVal_le [IsStrictOrderedRing F] [FloorRing F] {K : ℕ}
    {val : F} (h0 : 0 ≤ val) (h1 : val ≤ (1 : F) / (K : F) + 1 / (2 * (K : F) ^ 3)) :
    (encRat (roundGridVal K val)).length ≤ 9 * K.size + 14 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [roundGridVal]
  have hKposF : (0 : F) < (K : F) := by positivity
  have hMposF : (0 : F) < 8 * (K : F) ^ 3 := by positivity
  set nZ : ℤ := ⌊(8 * (K : F) ^ 3) * val⌋
  have hn0 : 0 ≤ nZ := Int.floor_nonneg.mpr (by positivity)
  have hmul_le : (8 * (K : F) ^ 3) * val ≤ ((8 * K ^ 2 + 4 : ℕ) : F) := by
    have hstep := mul_le_mul_of_nonneg_left h1 hMposF.le
    have hid : (8 * (K : F) ^ 3) * ((1 : F) / (K : F) + 1 / (2 * (K : F) ^ 3)) =
        ((8 * K ^ 2 + 4 : ℕ) : F) := by
      have hKne : (K : F) ≠ 0 := hKposF.ne'
      push_cast; field_simp [hKne]; ring
    linarith
  have hn_le : nZ ≤ (8 * K ^ 2 + 4 : ℕ) := by
    rw [Int.floor_le_iff]
    have hlt : (8 * (K : F) ^ 3) * val < ((8 * K ^ 2 + 4 : ℕ) : F) + 1 :=
      lt_of_le_of_lt hmul_le (lt_add_one _)
    simpa only [Int.cast_natCast] using hlt
  have hdiv : roundGridVal K val = Rat.divInt nZ ((8 * K ^ 3 : ℕ) : ℤ) := by
    dsimp only [nZ]
    simp [roundGridVal, Rat.divInt_eq_div]
  have hden0 : ((8 * K ^ 3 : ℕ) : ℤ) ≠ 0 := by positivity
  have hnum_le : (roundGridVal K val).num.natAbs ≤ 8 * K ^ 2 + 4 := by
    rw [hdiv]
    exact (Rat.natAbs_num_divInt_le nZ _ hden0).trans (by omega)
  have hden_le : (roundGridVal K val).den ≤ 8 * K ^ 3 := by
    rw [hdiv]
    have habs : ((8 * K ^ 3 : ℕ) : ℤ).natAbs = 8 * K ^ 3 := Int.natAbs_natCast _
    exact (Rat.den_divInt_le nZ _ hden0).trans habs.le
  have hKlt : K < 2 ^ K.size := Nat.lt_size_self K
  have hK3lt : K ^ 3 < 2 ^ (3 * K.size) := by
    calc K ^ 3 < (2 ^ K.size) ^ 3 := Nat.pow_lt_pow_left hKlt (by decide)
      _ = 2 ^ (3 * K.size) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hsz1 : (8 * K ^ 2 + 4).size ≤ 3 * K.size + 4 := by
    refine Nat.size_le.mpr ?_
    have hK2 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK (by decide)
    have hpow : 2 ^ (3 * K.size + 4) = 16 * 2 ^ (3 * K.size) := by
      rw [Nat.pow_add]; ring
    have : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK
    omega
  have hsz2 : (8 * K ^ 3).size ≤ 3 * K.size + 3 := by
    refine Nat.size_le.mpr ?_
    have hpow : 2 ^ (3 * K.size + 3) = 8 * 2 ^ (3 * K.size) := by
      rw [Nat.pow_add]; ring
    omega
  have hlen := length_encRat_le (roundGridVal K val) hnum_le hden_le
  omega

/-- Encoded bit-length bound for `roundGridList K x`: `O(K log K)` bits
(`≤ K * (18 * K.size + 29)`). -/
theorem length_encList_roundGridList_le [IsStrictOrderedRing F] [FloorRing F] {K : ℕ}
    {x : ℕ → F}
    (hx : ∀ v < K, 0 ≤ x v ∧ x v ≤ (1 : F) / (K : F) + 1 / (2 * (K : F) ^ 3)) :
    (encList encRat (roundGridList K x)).length ≤ K * (18 * K.size + 29) := by
  rw [length_encList]
  have hmem : ∀ q ∈ roundGridList K x, 2 * (encRat q).length + 1 ≤ 18 * K.size + 29 := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
    have hvlt : v < K := List.mem_range.mp hv
    have hlen := length_encRat_roundGridVal_le (hx v hvlt).1 (hx v hvlt).2
    omega
  simpa only [length_roundGridList, Nat.cast_id] using List.sum_map_le_length_mul hmem

/-- Polynomial witness length bound `20 * L^2 + 40 * L + 20` for `Poly3GCircuit` in
`L = (encGCircuit S).length`. -/
@[expose] noncomputable def gcircuitWitnessPoly : Polynomial ℕ :=
  Polynomial.C 20 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 20

theorem gcircuitWitnessPoly_eval (L : ℕ) :
    gcircuitWitnessPoly.eval L = 20 * L ^ 2 + 40 * L + 20 := by
  simp only [gcircuitWitnessPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

/-- **Dyadic grid rounding** (CDT `Poly_3-Gcircuit` polynomial-length witness preservation):
rounding any `1 / (2 * K ^ 3)`-solution with `3 / (2 * K ^ 3)` Boolean input margin onto the
`1 / (8 * K ^ 3)` grid produces a rational `1 / K ^ 3`-approximate solution of `O(K log K)`
bit-length fitting inside `gcircuitWitnessPoly`. -/
theorem IsApproxSolutionWith.roundGrid [IsStrictOrderedRing F] [FloorRing F] {S : GCircuitCode}
    {x : ℕ → F} (hS : S.WellFormed)
    (hx : IsApproxSolutionWith S (3 / (2 * (S.numNodes : F) ^ 3))
      (1 / (2 * (S.numNodes : F) ^ 3)) x) :
    let xs := roundGridList S.numNodes x
    xs.length = S.numNodes ∧
      IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0) ∧
      (encList encRat xs).length ≤ S.numNodes * (18 * S.numNodes.size + 29) ∧
      (encList encRat xs).length ≤ gcircuitWitnessPoly.eval (encGCircuit S).length := by
  have hK1 : 1 ≤ S.numNodes := by have := hS.1; omega
  have hKposF : (0 : F) < (S.numNodes : F) := by positivity
  set xs := roundGridList S.numNodes x
  have hlen : xs.length = S.numNodes := length_roundGridList S.numNodes x
  have hsatF : IsApproxSolution S ((1 : F) / (S.numNodes : F) ^ 3)
      (fun v => (xs.getD v 0 : F)) := by
    have hK3pos : (0 : F) < (S.numNodes : F) ^ 3 := by positivity
    have h1 : (1 : F) / (2 * (S.numNodes : F) ^ 3) + 3 * (1 / (8 * (S.numNodes : F) ^ 3)) ≤
        1 / (S.numNodes : F) ^ 3 := by
      have hne : (S.numNodes : F) ^ 3 ≠ 0 := hK3pos.ne'
      have heq : (1 : F) / (2 * (S.numNodes : F) ^ 3) + 3 * (1 / (8 * (S.numNodes : F) ^ 3)) =
          7 / (8 * (S.numNodes : F) ^ 3) := by field_simp [hne]; ring
      rw [heq, div_le_div_iff₀ (by positivity) hK3pos]; linarith
    have h2 : (1 : F) / (S.numNodes : F) ^ 3 + 1 / (8 * (S.numNodes : F) ^ 3) ≤
        3 / (2 * (S.numNodes : F) ^ 3) := by
      have hne : (S.numNodes : F) ^ 3 ≠ 0 := hK3pos.ne'
      have heq : (1 : F) / (S.numNodes : F) ^ 3 + 1 / (8 * (S.numNodes : F) ^ 3) =
          9 / (8 * (S.numNodes : F) ^ 3) := by field_simp [hne]; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    refine hx.of_approx hS h1 h2 (fun v hv => ?_) (fun v hv => ?_)
    · rw [getD_roundGridList x hv]
      exact_mod_cast (roundGridVal_bounds hK1 (hx.1 v hv).1).1
    · rw [getD_roundGridList x hv]
      exact (roundGridVal_bounds hK1 (hx.1 v hv).1).2
  have hsatQ : IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0) := by
    have hcast : (((1 : ℚ) / (S.numNodes : ℚ) ^ 3 : ℚ) : F) = (1 : F) / (S.numNodes : F) ^ 3 := by
      push_cast; rfl
    rw [IsApproxSolution, ← isApproxSolutionWith_ratCast_iff (F := F)]
    simpa only [IsApproxSolution, hcast] using hsatF
  have hbits := length_encList_roundGridList_le hx.1
  have hpoly : (encList encRat xs).length ≤ gcircuitWitnessPoly.eval (encGCircuit S).length := by
    rw [gcircuitWitnessPoly_eval]
    have hKle : S.numNodes ≤ (encGCircuit S).length := S.numNodes_le_length_encGCircuit
    have hsz : S.numNodes.size ≤ S.numNodes := Nat.size_le.mpr (Nat.lt_two_pow_self)
    have hK2 : S.numNodes ^ 2 ≤ (encGCircuit S).length ^ 2 := Nat.pow_le_pow_left hKle 2
    nlinarith
  exact ⟨hlen, hsatQ, hbits, hpoly⟩

/-! ### Dummy-node padding (Appendix B of [ChenDengTeng2009]) -/

private lemma boolValEps_scale [IsStrictOrderedRing F] {K m : ℕ} {ε val : F} {b : Bool}
    (hm : (0 : F) < (m : F)) :
    BoolValEps K ((m : F) * ε) b ((m : F) * val) ↔ BoolValEps (m * K) ε b val := by
  cases b with
  | false =>
    simp only [BoolValEps]
    exact ⟨fun ⟨h0, h1⟩ => ⟨nonneg_of_mul_nonneg_right h0 hm, le_of_mul_le_mul_left h1 hm⟩,
      fun ⟨h0, h1⟩ => ⟨mul_nonneg hm.le h0, mul_le_mul_of_nonneg_left h1 hm.le⟩⟩
  | true =>
    simp only [BoolValEps]
    have hinv : (1 : F) / (K : F) = (m : F) * ((1 : F) / ((m * K : ℕ) : F)) := by
      have hmne : (m : F) ≠ 0 := hm.ne'
      push_cast; field_simp [hmne]
    rw [hinv, ← mul_sub, ← mul_add, mul_le_mul_iff_right₀ hm, mul_le_mul_iff_right₀ hm]

/-- Scaling an approximate solution of `S.padNodes m` by `m` yields an `(m * ε_in', m * ε_out')`-
approximate solution of `S` for any `1 ≤ m` (generalized Appendix B of [ChenDengTeng2009]). -/
theorem IsApproxSolutionWith.of_padNodes [IsStrictOrderedRing F] {S : GCircuitCode} {m : ℕ}
    {ε_in' ε_out' : F} {x' : ℕ → F} (hm : 1 ≤ m)
    (hx' : IsApproxSolutionWith (S.padNodes m) ε_in' ε_out' x') :
    IsApproxSolutionWith S ((m : F) * ε_in') ((m : F) * ε_out') (fun v => (m : F) * x' v) := by
  have hmpos : (0 : F) < (m : F) := by positivity
  have hmne : (m : F) ≠ 0 := hmpos.ne'
  have hinv : (1 : F) / (S.numNodes : F) = (m : F) * ((1 : F) / ((m * S.numNodes : ℕ) : F)) := by
    push_cast; field_simp [hmne]
  refine ⟨fun v hv => ?_, fun g hg => ?_⟩
  · have hv' : v < (S.padNodes m).numNodes :=
      lt_of_lt_of_le hv (Nat.le_mul_of_pos_left _ (by omega))
    obtain ⟨h0, h1⟩ := hx'.1 v hv'
    refine ⟨mul_nonneg hmpos.le h0, ?_⟩
    rw [hinv, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 hmpos.le
  · have hsat := hx'.2 (g.scaleConst m) (List.mem_map_of_mem hg)
    simp only [GCircuitCode.numNodes_padNodes] at hsat
    have hmul_min (a b : F) : (m : F) * min a b = min ((m : F) * a) ((m : F) * b) :=
      Monotone.map_min fun _ _ hab => mul_le_mul_of_nonneg_left hab hmpos.le
    have hmul_max (a b : F) : (m : F) * max a b = max ((m : F) * a) ((m : F) * b) :=
      Monotone.map_max fun _ _ hab => mul_le_mul_of_nonneg_left hab hmpos.le
    cases hk : g.kind <;> simp only [SatGateWith, GCircuitGate.scaleConst, hk] at hsat ⊢
    · have hα : (g.alpha : F) = (m : F) * ((g.alpha / (m : ℚ) : ℚ) : F) := by
        push_cast; field_simp [hmne]
      rw [hα, ← mul_sub, ← mul_add, mul_le_mul_iff_right₀ hmpos, mul_le_mul_iff_right₀ hmpos]
      exact hsat
    · rw [hinv, mul_left_comm (g.alpha : F), ← hmul_min, ← mul_sub, ← mul_add,
        mul_le_mul_iff_right₀ hmpos, mul_le_mul_iff_right₀ hmpos]
      exact hsat
    · rw [hinv, ← hmul_min, ← mul_sub, ← mul_add,
        mul_le_mul_iff_right₀ hmpos, mul_le_mul_iff_right₀ hmpos]
      exact hsat
    · rw [hinv, ← mul_add, ← hmul_min, ← mul_sub, ← mul_add,
        mul_le_mul_iff_right₀ hmpos, mul_le_mul_iff_right₀ hmpos]
      exact hsat
    · rw [hinv, ← mul_sub, ← hmul_min, ← mul_sub, mul_le_mul_iff_right₀ hmpos,
        show (0 : F) = (m : F) * 0 by ring, ← hmul_max, ← mul_add, mul_le_mul_iff_right₀ hmpos]
      exact hsat
    · simp only [boolValEps_scale hmpos, ← mul_sub, ← mul_add, mul_lt_mul_iff_right₀ hmpos]
      exact hsat
    · simp only [boolValEps_scale hmpos]; exact hsat
    · simp only [boolValEps_scale hmpos]; exact hsat
    · simp only [boolValEps_scale hmpos]; exact hsat

/-- **Appendix B dummy-node precision amplification** ([ChenDengTeng2009], Theorem 4.7 proof, p. 51,
with `mulConst` multiplier kept unscaled): for any `1 ≤ b` and `1 ≤ S.numNodes`, any
`1 / (K ^ b) ^ 3`-approximate solution `x'` of `S.padNodes (K ^ (b - 1))` scales to a
`1 / K ^ (2 * b + 1)`-approximate solution `fun v => K ^ (b - 1) * x' v` of `S`. -/
theorem IsApproxSolution.padDummyNodes [IsStrictOrderedRing F] {S : GCircuitCode} {b : ℕ}
    {x' : ℕ → F} (hK : 1 ≤ S.numNodes) (hb : 1 ≤ b)
    (hx' : IsApproxSolution (S.padNodes (S.numNodes ^ (b - 1)))
      ((1 : F) / ((S.padNodes (S.numNodes ^ (b - 1))).numNodes : F) ^ 3) x') :
    IsApproxSolution S ((1 : F) / (S.numNodes : F) ^ (2 * b + 1))
      (fun v => (S.numNodes : F) ^ (b - 1) * x' v) := by
  have hm : 1 ≤ S.numNodes ^ (b - 1) := Nat.one_le_pow _ _ hK
  have hscaled := IsApproxSolutionWith.of_padNodes hm hx'
  have hnodes : (S.padNodes (S.numNodes ^ (b - 1))).numNodes = S.numNodes ^ b := by
    rw [GCircuitCode.numNodes_padNodes, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
  have heps : ((S.numNodes ^ (b - 1) : ℕ) : F) *
      ((1 : F) / ((S.padNodes (S.numNodes ^ (b - 1))).numNodes : F) ^ 3) =
      (1 : F) / (S.numNodes : F) ^ (2 * b + 1) := by
    rw [hnodes]
    have hKne : (S.numNodes : F) ≠ 0 := by positivity
    push_cast
    rw [← pow_mul, mul_one_div, div_eq_div_iff (pow_ne_zero _ hKne) (pow_ne_zero _ hKne),
      one_mul, ← pow_add, show b - 1 + (2 * b + 1) = b * 3 by omega]
  rw [IsApproxSolution, ← heps]
  simpa only [Nat.cast_pow] using hscaled

end Semantics

end GCircuit

/-! ### The `Poly3GCircuit` search problem and `FNP` membership -/

/-- **`Poly3GCircuit` search problem** (Section 4.2 of [ChenDengTeng2009]): given a generalized
circuit `S`, find a polynomially bounded `encList encRat`-encoded rational `1 / K ^ 3`-approximate
solution (or `[]` on malformed `S`). -/
def Poly3GCircuit (S : GCircuitCode) (w : List Bool) : Prop :=
  if S.wellFormedB then
    w.length ≤ gcircuitWitnessPoly.eval (encGCircuit S).length ∧
      ∃ xs : List ℚ, w = encList encRat xs ∧ xs.length = S.numNodes ∧
        IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0)
  else w = []

/-- Unfolding lemma for `Poly3GCircuit` on a well-formed circuit. -/
theorem poly3GCircuit_of_wellFormed {S : GCircuitCode} (hS : S.WellFormed) (w : List Bool) :
    Poly3GCircuit S w ↔
      w.length ≤ gcircuitWitnessPoly.eval (encGCircuit S).length ∧
        ∃ xs : List ℚ, w = encList encRat xs ∧ xs.length = S.numNodes ∧
          IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0) := by
  simp [Poly3GCircuit, S.wellFormed_iff_wellFormedB.mp hS]

/-- Unfolding lemma for `Poly3GCircuit` on a malformed circuit. -/
theorem poly3GCircuit_of_not_wellFormed {S : GCircuitCode} (hS : ¬ S.WellFormed) (w : List Bool) :
    Poly3GCircuit S w ↔ w = [] := by
  have hwf : S.wellFormedB = false :=
    Bool.eq_false_iff.mpr fun h => hS (S.wellFormed_iff_wellFormedB.mpr h)
  simp [Poly3GCircuit, hwf]

/-- Direct bridge from `IsApproxSolutionWith.roundGrid` to a valid `Poly3GCircuit` witness. -/
theorem GCircuit.IsApproxSolutionWith.poly3GCircuit_roundGrid {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [FloorRing F] {S : GCircuitCode} {x : ℕ → F} (hS : S.WellFormed)
    (hx : IsApproxSolutionWith S (3 / (2 * (S.numNodes : F) ^ 3))
      (1 / (2 * (S.numNodes : F) ^ 3)) x) :
    Poly3GCircuit S (encList encRat (roundGridList S.numNodes x)) := by
  obtain ⟨hlen, hsat, -, hpoly⟩ := hx.roundGrid hS
  exact (poly3GCircuit_of_wellFormed hS _).mpr ⟨hpoly, roundGridList S.numNodes x, rfl, hlen, hsat⟩

section Verification

private def boolValEpsB (invK eps : ℚ) (b : Bool) (val : ℚ) : Bool :=
  if b then decide (invK - eps ≤ val) && decide (val ≤ invK + eps)
  else decide ((0 : ℚ) ≤ val) && decide (val ≤ eps)

private def satGateB (invK eps : ℚ) (g : GCircuitGate) (xs : List ℚ) : Bool :=
  let x1 := xs.getD g.in1 0
  let x2 := xs.getD g.in2 0
  let xv := xs.getD g.out 0
  if encGateKind_const_matches g.kind then
    decide (g.alpha - eps ≤ xv) && decide (xv ≤ g.alpha + eps)
  else if encGateKind_mulConst_matches g.kind then
    let m := min (g.alpha * x1) invK
    decide (m - eps ≤ xv) && decide (xv ≤ m + eps)
  else if encGateKind_copy_matches g.kind then
    let m := min x1 invK
    decide (m - eps ≤ xv) && decide (xv ≤ m + eps)
  else if encGateKind_add_matches g.kind then
    let m := min (x1 + x2) invK
    decide (m - eps ≤ xv) && decide (xv ≤ m + eps)
  else if encGateKind_sub_matches g.kind then
    decide (min (x1 - x2) invK - eps ≤ xv) && decide (xv ≤ max (x1 - x2) 0 + eps)
  else if encGateKind_lt_matches g.kind then
    (!decide (x1 < x2 - eps) || boolValEpsB invK eps true xv) &&
      (!decide (x2 + eps < x1) || boolValEpsB invK eps false xv)
  else if encGateKind_or_matches g.kind then
    (!(boolValEpsB invK eps true x1 || boolValEpsB invK eps true x2) ||
        boolValEpsB invK eps true xv) &&
      (!(boolValEpsB invK eps false x1 && boolValEpsB invK eps false x2) ||
        boolValEpsB invK eps false xv)
  else if encGateKind_and_matches g.kind then
    (!(boolValEpsB invK eps false x1 || boolValEpsB invK eps false x2) ||
        boolValEpsB invK eps false xv) &&
      (!(boolValEpsB invK eps true x1 && boolValEpsB invK eps true x2) ||
        boolValEpsB invK eps true xv)
  else
    (!boolValEpsB invK eps true x1 || boolValEpsB invK eps false xv) &&
      (!boolValEpsB invK eps false x1 || boolValEpsB invK eps true xv)

private def ratListDecoder : Decoder (encList encRat) :=
  Decoder.list Decoder.rat

private def verifyPoly3Decoded (S : GCircuitCode) (w : List Bool) (xs : List ℚ) : Bool :=
  let Kq : ℚ := (S.numNodes : ℚ)
  let invK : ℚ := 1 / Kq
  let eps : ℚ := 1 / (Kq * Kq * Kq)
  decide (encList encRat xs = w) &&
    decide (xs.length = S.numNodes) &&
    (xs.all fun q => decide ((0 : ℚ) ≤ q) && decide (q ≤ invK + eps)) &&
    S.gates.all fun g => satGateB invK eps g xs

private def verifyPoly3GCircuit (p : GCircuitCode × List Bool) : Bool :=
  if !p.1.wellFormedB then p.2.isEmpty
  else verifyPoly3Decoded p.1 p.2 (ratListDecoder.decode p.2)

private lemma boolValEpsB_eq_true_iff (K : ℕ) (eps : ℚ) (b : Bool) (val : ℚ) :
    boolValEpsB ((1 : ℚ) / (K : ℚ)) eps b val = true ↔ BoolValEps K eps b val := by
  cases b <;> simp [boolValEpsB, BoolValEps]

private lemma satGateB_eq_true_iff (K : ℕ) (eps : ℚ) (g : GCircuitGate) (xs : List ℚ) :
    satGateB ((1 : ℚ) / (K : ℚ)) eps g xs = true ↔ SatGate K eps g (fun v => xs.getD v 0) := by
  cases hk : g.kind <;>
    simp only [satGateB, SatGate, SatGateWith, hk, encGateKind_const_matches,
      encGateKind_mulConst_matches, encGateKind_copy_matches, encGateKind_add_matches,
      encGateKind_sub_matches, encGateKind_lt_matches, encGateKind_or_matches,
      encGateKind_and_matches, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, boolValEpsB_eq_true_iff,
      Bool.eq_false_iff, ne_eq, Rat.cast_id] <;>
    tauto

private lemma verifyPoly3Decoded_eq_true_iff (S : GCircuitCode) (w : List Bool) (xs : List ℚ) :
    verifyPoly3Decoded S w xs = true ↔
      w = encList encRat xs ∧ xs.length = S.numNodes ∧
        IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0) := by
  have hpow : (S.numNodes : ℚ) * (S.numNodes : ℚ) * (S.numNodes : ℚ) = (S.numNodes : ℚ) ^ 3 := by
    ring
  simp only [verifyPoly3Decoded, hpow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    satGateB_eq_true_iff, IsApproxSolution, IsApproxSolutionWith, SatGate]
  constructor
  · rintro ⟨⟨⟨hew, hlen⟩, hrange⟩, hgates⟩
    refine ⟨hew.symm, hlen, fun v hv => ?_, hgates⟩
    have hmem : xs.getD v 0 ∈ xs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem (by omega)
    exact hrange _ hmem
  · rintro ⟨hew, hlen, hrange, hgates⟩
    refine ⟨⟨⟨hew.symm, hlen⟩, fun q hq => ?_⟩, hgates⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hq
    have hget : xs.getD v 0 = xs[v] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
    exact hget ▸ hrange v (by omega)

private lemma verifyPoly3GCircuit_eq_true_iff (S : GCircuitCode) (w : List Bool) :
    verifyPoly3GCircuit (S, w) = true ↔
      if S.wellFormedB then
        ∃ xs : List ℚ, w = encList encRat xs ∧ xs.length = S.numNodes ∧
          IsApproxSolution S ((1 : ℚ) / (S.numNodes : ℚ) ^ 3) (fun v => xs.getD v 0)
      else w = [] := by
  by_cases hwb : S.wellFormedB = true
  · simp only [verifyPoly3GCircuit, hwb, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [verifyPoly3Decoded_eq_true_iff]
    constructor
    · rintro ⟨hew, hlen, hsat⟩
      exact ⟨ratListDecoder.decode w, hew, hlen, hsat⟩
    · rintro ⟨xs, rfl, hlen, hsat⟩
      rw [ratListDecoder.decode_enc]
      exact ⟨rfl, hlen, hsat⟩
  · have hwf : S.wellFormedB = false := Bool.eq_false_iff.mpr hwb
    simp only [verifyPoly3GCircuit, hwf, Bool.not_false, ite_true, List.isEmpty_iff,
      Bool.false_eq_true, ite_false]

@[local fun_prop]
private theorem wellFormedGateB_polytime {α : Type} {encIn : α ↪ List Bool}
    {K : α → ℕ} {g : α → GCircuitGate}
    (hK : ComputableInPolyTime K encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGCircuitGate) :
    ComputableInPolyTime (fun x => GCircuitCode.wellFormedGateB (K x) (g x)) encIn encBool := by
  have _ : ComputableInPolyTime (fun x => (K x : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hK)
  have _ : ComputableInPolyTime K encIn encNat := unary_to_binary.comp hK
  polytime [GCircuitCode.wellFormedGateB]

@[local fun_prop]
private theorem wellFormedB_polytime :
    ComputableInPolyTime GCircuitCode.wellFormedB encGCircuit encBool := by
  polytime [GCircuitCode.wellFormedB]

@[local fun_prop]
private theorem boolValEpsB_polytime {α : Type} {encIn : α ↪ List Bool}
    {invK eps val : α → ℚ} {b : α → Bool}
    (hi : ComputableInPolyTime invK encIn encRat)
    (he : ComputableInPolyTime eps encIn encRat)
    (hb : ComputableInPolyTime b encIn encBool)
    (hv : ComputableInPolyTime val encIn encRat) :
    ComputableInPolyTime (fun x => boolValEpsB (invK x) (eps x) (b x) (val x)) encIn encBool := by
  polytime [boolValEpsB]

@[local fun_prop]
private theorem satGateB_polytime {α : Type} {encIn : α ↪ List Bool}
    {invK eps : α → ℚ} {g : α → GCircuitGate} {xs : α → List ℚ}
    (hi : ComputableInPolyTime invK encIn encRat)
    (he : ComputableInPolyTime eps encIn encRat)
    (hg : ComputableInPolyTime g encIn encGCircuitGate)
    (hxs : ComputableInPolyTime xs encIn (encList encRat)) :
    ComputableInPolyTime (fun x => satGateB (invK x) (eps x) (g x) (xs x)) encIn encBool := by
  polytime [satGateB]

private theorem verifyPoly3Decoded_polytime {α : Type} {encIn : α ↪ List Bool}
    {S : α → GCircuitCode} {w : α → List Bool} {xs : α → List ℚ}
    (hS : ComputableInPolyTime S encIn encGCircuit)
    (hw : ComputableInPolyTime w encIn encBits)
    (hxs : ComputableInPolyTime xs encIn (encList encRat)) :
    ComputableInPolyTime (fun x => verifyPoly3Decoded (S x) (w x) (xs x)) encIn encBool := by
  have _ : ComputableInPolyTime (fun x => encList encRat (xs x)) encIn encBits :=
    (of_eq (f := fun z => encList encRat z) (encIn := encList encRat)
      (encOut := encBits) fun _ => rfl).comp hxs
  have _ : ComputableInPolyTime (fun x => ((S x).numNodes : ℚ)) encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp (encGCircuit_numNodes_polyTime hS))
  polytime [verifyPoly3Decoded]

private theorem verifyPoly3GCircuit_polytime :
    ComputableInPolyTime verifyPoly3GCircuit (encProd encGCircuit encBits) encBool := by
  have hdec : ComputableInPolyTime (fun p : GCircuitCode × List Bool => ratListDecoder.decode p.2)
      (encProd encGCircuit encBits) (encList encRat) :=
    ratListDecoder.computableInPolyTime.comp (snd encGCircuit encBits)
  have _ := verifyPoly3Decoded_polytime (fst encGCircuit encBits) (snd encGCircuit encBits) hdec
  polytime [verifyPoly3GCircuit]

end Verification

/-- **`Poly3GCircuit` is in `FNP`** under `encGCircuit`. -/
theorem Poly3GCircuit_mem_FNP : Poly3GCircuit ∈ FNP encGCircuit := by
  rw [mem_FNP_iff_exists_bounded]
  refine ⟨gcircuitWitnessPoly, verifyPoly3GCircuit, verifyPoly3GCircuit_polytime, fun S w => ?_⟩
  rw [verifyPoly3GCircuit_eq_true_iff]
  by_cases hwb : S.wellFormedB = true
  · simp only [Poly3GCircuit, hwb, ite_true]
  · have hwf : S.wellFormedB = false := Bool.eq_false_iff.mpr hwb
    simp only [Poly3GCircuit, hwf, Bool.false_eq_true, ite_false]
    exact ⟨fun hw => ⟨by subst hw; simp, hw⟩, fun h => h.2⟩

/-! ### Inline boundary and non-vacuity witnesses -/

section Witnesses

-- 4-node acyclic generalized circuit: v0 = 1/4, v1 = (1/2)*v0 = 1/8, v2 = min(v0+v1, 1/4) = 1/4,
-- v3 = (v1 < v0) = 1/4.
private def sample4GCircuit : GCircuitCode :=
  ⟨4, [
    ⟨.const, 0, 0, 0, 1 / 4⟩,
    ⟨.mulConst, 0, 0, 1, 1 / 2⟩,
    ⟨.add, 0, 1, 2, 0⟩,
    ⟨.lt, 1, 0, 3, 0⟩
  ]⟩

private lemma length_encRat_unitFrac_le (n : ℕ) (hn : n ≠ 0) :
    (encRat ((1 : ℚ) / (n : ℚ))).length ≤ 2 * (1 : ℕ).size + n.size + 3 := by
  have hdiv : (1 : ℚ) / (n : ℚ) = Rat.divInt 1 (n : ℤ) := by
    simp [Rat.divInt_eq_div]
  have hnZ : (n : ℤ) ≠ 0 := by positivity
  refine length_encRat_le _ ?_ ?_
  · rw [hdiv]; exact (Rat.natAbs_num_divInt_le 1 _ hnZ).trans (by decide)
  · rw [hdiv]; exact (Rat.den_divInt_le 1 _ hnZ).trans (by rw [Int.natAbs_natCast])

-- Passing 4-node witness `[1/4, 1/8, 1/4, 1/4]`.
private example :
    Poly3GCircuit sample4GCircuit (encList encRat [1 / 4, 1 / 8, 1 / 4, 1 / 4]) := by
  have hwf : sample4GCircuit.WellFormed := by
    refine ⟨by decide, by decide, fun g hg => ?_⟩
    simp only [sample4GCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [sample4GCircuit, GCircuitGate.WellFormed]
  rw [poly3GCircuit_of_wellFormed hwf]
  have hlen : (encList encRat [1 / 4, 1 / 8, 1 / 4, 1 / 4]).length ≤
      gcircuitWitnessPoly.eval (encGCircuit sample4GCircuit).length := by
    have h4 : 4 ≤ (encGCircuit sample4GCircuit).length :=
      sample4GCircuit.numNodes_le_length_encGCircuit
    have h14 : (encRat (1 / 4 : ℚ)).length ≤ 10 :=
      (length_encRat_unitFrac_le 4 (by decide)).trans (by decide)
    have h18 : (encRat (1 / 8 : ℚ)).length ≤ 10 :=
      (length_encRat_unitFrac_le 8 (by decide)).trans (by decide)
    rw [length_encList, gcircuitWitnessPoly_eval]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  refine ⟨hlen, [1 / 4, 1 / 8, 1 / 4, 1 / 4], rfl, rfl, fun v hv => ?_, fun g hg => ?_⟩
  · simp only [sample4GCircuit] at hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [sample4GCircuit]
  · simp only [sample4GCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      norm_num [sample4GCircuit, SatGate, SatGateWith, BoolValEps]

-- Failing 4-node witness `[1/4, 1/8, 0, 1/4]` (node 2 violates `add`).
private example :
    ¬ Poly3GCircuit sample4GCircuit (encList encRat [1 / 4, 1 / 8, 0, 1 / 4]) := by
  have hwf : sample4GCircuit.WellFormed := by
    refine ⟨by decide, by decide, fun g hg => ?_⟩
    simp only [sample4GCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [sample4GCircuit, GCircuitGate.WellFormed]
  rw [poly3GCircuit_of_wellFormed hwf]
  rintro ⟨-, xs, henc, -, hsat⟩
  have hxs : xs = [1 / 4, 1 / 8, 0, 1 / 4] := ((encList encRat).injective henc).symm
  subst hxs
  have hadd := hsat.2 ⟨.add, 0, 1, 2, 0⟩ (by simp [sample4GCircuit])
  norm_num [sample4GCircuit, SatGate, SatGateWith] at hadd

-- 4-node cyclic fixed-point circuit: v0 = 1/8, v1 = min(v0 + v2, 1/4), v2 = (1/2) * v1,
-- cycle `v1 -> v2 -> v1` with exact fixed point `[1/8, 1/4, 1/8, 0]`.
private def cyclic4GCircuit : GCircuitCode :=
  ⟨4, [
    ⟨.const, 0, 0, 0, 1 / 8⟩,
    ⟨.add, 0, 2, 1, 0⟩,
    ⟨.mulConst, 1, 0, 2, 1 / 2⟩
  ]⟩

private example :
    Poly3GCircuit cyclic4GCircuit (encList encRat [1 / 8, 1 / 4, 1 / 8, 0]) := by
  have hwf : cyclic4GCircuit.WellFormed := by
    refine ⟨by decide, by decide, fun g hg => ?_⟩
    simp only [cyclic4GCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [cyclic4GCircuit, GCircuitGate.WellFormed]
  rw [poly3GCircuit_of_wellFormed hwf]
  have hlen : (encList encRat [1 / 8, 1 / 4, 1 / 8, 0]).length ≤
      gcircuitWitnessPoly.eval (encGCircuit cyclic4GCircuit).length := by
    have h4 : 4 ≤ (encGCircuit cyclic4GCircuit).length :=
      cyclic4GCircuit.numNodes_le_length_encGCircuit
    have h0 : (encRat (0 : ℚ)).length ≤ 10 :=
      (length_encRat_le (0 : ℚ) (A := 1) (B := 1) (by norm_num) (by norm_num)).trans (by decide)
    have h14 : (encRat (1 / 4 : ℚ)).length ≤ 10 :=
      (length_encRat_unitFrac_le 4 (by decide)).trans (by decide)
    have h18 : (encRat (1 / 8 : ℚ)).length ≤ 10 :=
      (length_encRat_unitFrac_le 8 (by decide)).trans (by decide)
    rw [length_encList, gcircuitWitnessPoly_eval]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    nlinarith
  refine ⟨hlen, [1 / 8, 1 / 4, 1 / 8, 0], rfl, rfl, fun v hv => ?_, fun g hg => ?_⟩
  · simp only [cyclic4GCircuit] at hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
      norm_num [cyclic4GCircuit]
  · simp only [cyclic4GCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> norm_num [cyclic4GCircuit, SatGate, SatGateWith]

-- Malformed circuit (`numNodes = 2 < 4`) accepts `[]` and rejects non-empty words.
private example : Poly3GCircuit ⟨2, []⟩ [] := by
  simp [Poly3GCircuit, GCircuitCode.wellFormedB]

private example : ¬ Poly3GCircuit ⟨2, []⟩ [true] := by
  simp [Poly3GCircuit, GCircuitCode.wellFormedB]

-- Boundary witness for the Class `L` subtraction self-collision guard (`g.in2 ≠ g.out`):
-- a 4-node `.sub` gate with `in2 = out = 1` is malformed and therefore accepts `[]`.
private example :
    let S : GCircuitCode := ⟨4, [⟨.sub, 0, 1, 1, 0⟩]⟩
    ¬ S.WellFormed ∧ Poly3GCircuit S [] := by
  have hnot : ¬ (⟨4, [⟨.sub, 0, 1, 1, 0⟩]⟩ : GCircuitCode).WellFormed := by
    intro h
    have hg := h.2.2 ⟨.sub, 0, 1, 1, 0⟩ List.mem_cons_self
    simp [GCircuitGate.WellFormed] at hg
  exact ⟨hnot, (poly3GCircuit_of_not_wellFormed hnot []).mpr rfl⟩

end Witnesses

end Cslib.Complexity
