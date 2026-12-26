/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.Explicit
public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction.Properties
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Foundations.Data.Fintype.Assignment
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.Nat.Radix

/-!
# Explicit array factor tables and tensor-network correspondence

This module provides a concrete array-backed representation `FactorTable R V` of weighted
finite-domain constraints, together with exact bridges to both `Cslib.Logic.PL.CSP` (over any
finite domain `D` of size `d`) and `Cslib.Circuits.Frontier.ExplicitTensorNetwork` /
`Cslib.Circuits.Frontier.TensorNetwork` (at domain size `d = 2`).

Constraint scopes are arbitrary lists of variables: repeated variables inside a scope (for example
`[v, v]`), empty scopes (`[]`), isolated declared variables, and disconnected constraint components
are all handled uniformly by evaluating mixed-radix least-significant-digit indices
(`Nat.ofDigits`) against an assignment `σ : V → ℕ`.

## Main definitions

* `Cslib.Logic.PL.CSP.lsbDecode`: fixed-width least-significant-digit mixed-radix decoding from
  indices `< d ^ len` to `List ℕ` tuples below `d`, paired with Mathlib's `Nat.ofDigits`.
* `Cslib.Logic.PL.CSP.FactorTable`: factor table pairing `scope : List V` with `entries : Array R`.
* `Cslib.Logic.PL.CSP.FactorTable.contractionOn`, `Cslib.Logic.PL.CSP.FactorTable.contraction`:
  partition functions of lists of factor tables over declared or occurring variables.
* `Cslib.Logic.PL.CSP.FactorTable.ofCSP`: compile `CSP Rel V` into well-formed `FactorTable`s.
* `Cslib.Logic.PL.CSP.FactorTable.toExplicitTensorNetwork`,
  `Cslib.Logic.PL.CSP.FactorTable.ofExplicitTensorNetwork`: round-trip conversions with
  `ExplicitTensorNetwork`.
* `Cslib.Logic.PL.CSP.FactorTable.ofDescribedNetwork`: tabulate arbitrary vertex evaluators.

## Main results

* `Cslib.Logic.PL.CSP.lsbDecode_ofDigits`, `Cslib.Logic.PL.CSP.ofDigits_lsbDecode`: radix
  round-trip identities; `ofDigits_two_eq_lsbValue` recovers `Cslib.BitString.lsbValue`.
* `Cslib.Logic.PL.CSP.FactorTable.evalAt_tabulate`: evaluate an array built from a local weight.
* `Cslib.Logic.PL.CSP.FactorTable.contractionOn_ofCSP`,
  `Cslib.Logic.PL.CSP.FactorTable.contraction_ofCSP`: exact agreement with
  `CSP.partitionFunctionOn` and `CSP.partitionFunction` over any finite domain.
* `Cslib.Logic.PL.CSP.FactorTable.contraction_toExplicitTensorNetwork`,
  `Cslib.Logic.PL.CSP.FactorTable.contractionOn_ofExplicitTensorNetwork`: exact agreement at
  `d = 2` with `ExplicitTensorNetwork.contraction` (including repeated ports, empty scopes,
  isolated edges, and disconnected vertices).
* `Cslib.Logic.PL.CSP.FactorTable.contractionOn_ofDescribedNetwork`: materializing the local
  tables preserves the contraction for any evaluator.
-/

public section

namespace Cslib.Logic.PL.CSP

open Cslib.Circuits.Frontier

/-! ### Mixed-radix least-significant-digit indexing -/

section Radix

/-- Decode `idx` into `len` base-`d` digits in least-significant-digit-first order. -/
@[expose] def lsbDecode (d : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, idx => (idx % d) :: lsbDecode d len (idx / d)

/-- Evaluating `Nat.ofDigits` on an all-zero coordinate tuple yields `0`. -/
theorem ofDigits_map_zero {V : Type*} (d : ℕ) (xs : List V) :
    Nat.ofDigits d (xs.map fun _ => 0) = 0 := by
  rw [List.map_const', Nat.ofDigits_replicate_zero]

@[simp]
theorem length_lsbDecode (d len idx : ℕ) : (lsbDecode d len idx).length = len := by
  induction len generalizing idx with
  | zero => rfl
  | succ len ih => simp [lsbDecode, ih]

/-- Every decoded digit is strictly below a positive radix `d`. -/
theorem mem_lsbDecode_lt {d : ℕ} (hd : 0 < d) (len idx x : ℕ)
    (hx : x ∈ lsbDecode d len idx) : x < d := by
  induction len generalizing idx with
  | zero => simp [lsbDecode] at hx
  | succ len ih =>
      simp only [lsbDecode, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt _ hd
      · exact ih _ hx

/-- Decoding `Nat.ofDigits d xs` at length `xs.length` recovers `xs` when digits are below `d`. -/
theorem lsbDecode_ofDigits {d : ℕ} :
    ∀ xs : List ℕ, (∀ x ∈ xs, x < d) → lsbDecode d xs.length (Nat.ofDigits d xs) = xs
  | [], _ => rfl
  | x :: xs, h => by
      have hx : x < d := h x (by simp)
      have hxs : ∀ y ∈ xs, y < d := fun y hy => h y (by simp [hy])
      have hdiv : (x + d * Nat.ofDigits d xs) / d = Nat.ofDigits d xs := by
        rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le x) hx),
          Nat.div_eq_of_lt hx, Nat.zero_add]
      have hmod : (x + d * Nat.ofDigits d xs) % d = x := by
        rw [Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      simp [lsbDecode, Nat.ofDigits_cons, hmod, hdiv, lsbDecode_ofDigits xs hxs]

/-- Encoding the first `len` decoded digits recovers `idx` when `idx < d ^ len`. -/
theorem ofDigits_lsbDecode {d len idx : ℕ} (h : idx < d ^ len) :
    Nat.ofDigits d (lsbDecode d len idx) = idx := by
  induction len generalizing idx with
  | zero =>
      simp only [pow_zero] at h
      have : idx = 0 := by omega
      subst this
      rfl
  | succ len ih =>
      have hdiv : idx / d < d ^ len := by
        rw [pow_succ'] at h
        by_cases hd : d = 0
        · subst hd; simp at h
        · exact Nat.div_lt_of_lt_mul h
      rw [lsbDecode, Nat.ofDigits_cons, ih hdiv]
      exact Nat.mod_add_div idx d

/-- At radix `2`, `Nat.ofDigits` on `Bool.toNat` digits equals `Cslib.BitString.lsbValue`. -/
theorem ofDigits_two_eq_lsbValue : ∀ bs : List Bool,
    Nat.ofDigits 2 (bs.map Bool.toNat) = BitString.lsbValue bs
  | [] => rfl
  | b :: bs => by
      rw [List.map_cons, Nat.ofDigits_cons, ofDigits_two_eq_lsbValue bs, BitString.lsbValue]

end Radix

/-! ### Explicit factor tables -/

/-- A weighted constraint factor represented by an ordered variable scope and an explicit table
of ring entries indexed in base-`d` least-significant-digit order. -/
structure FactorTable (R V : Type*) where
  /-- Ordered variable list of the factor (may contain duplicates or be empty). -/
  scope : List V
  /-- Flat array of weights of expected length `d ^ scope.length`. -/
  entries : Array R
  deriving DecidableEq, Repr

namespace FactorTable

section Evaluation

variable {R V W : Type*}

/-- A factor table is well-formed at domain size `d` when it stores all `d ^ scope.length`
entries. -/
@[expose] def WellFormed (d : ℕ) (f : FactorTable R V) : Prop :=
  f.entries.size = d ^ f.scope.length

/-- Evaluate a factor table at a `ℕ`-valued assignment `σ`, looking up its LSB base-`d` index
with `0` outside bounds. -/
@[expose] def evalAt (d : ℕ) [Zero R] (f : FactorTable R V) (σ : V → ℕ) : R :=
  f.entries.getD (Nat.ofDigits d (f.scope.map σ)) 0

/-- All variables occurring in a list of factor tables. -/
@[expose] def vars [DecidableEq V] (factors : List (FactorTable R V)) : Finset V :=
  (factors.flatMap FactorTable.scope).toFinset

/-- Contract a list of factor tables over domain `{0, ..., d - 1}` for declared variables
`declared`, fixing variables outside `declared` to `0`. -/
@[expose] def contractionOn [Semiring R] [DecidableEq V] (d : ℕ)
    (factors : List (FactorTable R V)) (declared : Finset V) : R :=
  ∑ σ : declared → Fin d,
    (factors.map fun f => f.evalAt d fun v => if h : v ∈ declared then (σ ⟨v, h⟩).val else 0).prod

/-- Contract a list of factor tables over its occurring variables `FactorTable.vars`. -/
@[expose] def contraction [Semiring R] [DecidableEq V] (d : ℕ)
    (factors : List (FactorTable R V)) : R :=
  contractionOn d factors (vars factors)

/-- Factor evaluation depends only on values assigned to `f.scope`. -/
theorem evalAt_congr {d : ℕ} [Zero R] {f : FactorTable R V} {σ τ : V → ℕ}
    (h : ∀ v ∈ f.scope, σ v = τ v) : f.evalAt d σ = f.evalAt d τ := by
  simp only [evalAt]
  congr 2
  exact List.map_congr_left h

/-- Tabulating a local weight on fixed-width digit lists recovers its value on the ordered
scope, including repeated ports. Only the digits used by the scope must be in range. -/
theorem evalAt_tabulate [Zero R] (d : ℕ) (scope : List V) (g : List ℕ → R) (σ : V → ℕ)
    (hlt : ∀ v ∈ scope, σ v < d) :
    evalAt d ⟨scope, Array.ofFn fun i : Fin (d ^ scope.length) =>
      g (lsbDecode d scope.length i.val)⟩ σ = g (scope.map σ) := by
  have hd : ∀ k ∈ scope.map σ, k < d := List.forall_mem_map.mpr hlt
  have hi : Nat.ofDigits d (scope.map σ) < d ^ scope.length := by
    simpa using Nat.ofDigits_lt_base_pow_length_of_pos _ hd
  rw [evalAt, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
  exact congrArg g (by simpa using lsbDecode_ofDigits _ hd)

private theorem prod_map_evalAt_congr {d : ℕ} [Monoid R] [Zero R]
    {factors : List (FactorTable R V)} {σ τ : V → ℕ}
    (h : ∀ f ∈ factors, ∀ v ∈ f.scope, σ v = τ v) :
    (factors.map fun f => f.evalAt d σ).prod = (factors.map fun f => f.evalAt d τ).prod := by
  congr 1
  exact List.map_congr_left fun f hf => evalAt_congr (h f hf)

/-- The empty factor list contracts to `d ^ declared.card` over `declared`. -/
theorem contractionOn_nil [Semiring R] [DecidableEq V] (d : ℕ) (declared : Finset V) :
    contractionOn d ([] : List (FactorTable R V)) declared = (d : R) ^ declared.card := by
  simp [contractionOn, nsmul_eq_mul]

/-- Enlarging the declared universe multiplies `contractionOn` by `d ^ (T \ S).card` whenever
all factor variables already lie in `S`. -/
theorem contractionOn_eq_card_pow_mul_of_subset [Semiring R] [DecidableEq V] (d : ℕ)
    {factors : List (FactorTable R V)} {S T : Finset V}
    (hvars : vars factors ⊆ S) (hST : S ⊆ T) :
    contractionOn d factors T = ((d : R) ^ (T \ S).card) * contractionOn d factors S := by
  unfold contractionOn
  rw [show (d : R) = Fintype.card (Fin d) by simp]
  refine ForMathlib.Fintype.sum_piFinset_eq_card_pow_mul hST fun σ τ h =>
    prod_map_evalAt_congr fun f hf v hv => ?_
  have hvS := hvars (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨f, hf, hv⟩))
  simp [hvS, hST hvS, h v hvS]

/-- Disconnected lists of factor tables multiply over a commutative semiring. -/
theorem contractionOn_append_of_disjoint [CommSemiring R] [DecidableEq V] (d : ℕ)
    {fs₁ fs₂ : List (FactorTable R V)} {d₁ d₂ : Finset V}
    (hdisj : Disjoint d₁ d₂) (h₁ : vars fs₁ ⊆ d₁) (h₂ : vars fs₂ ⊆ d₂) :
    contractionOn d (fs₁ ++ fs₂) (d₁ ∪ d₂) =
      contractionOn d fs₁ d₁ * contractionOn d fs₂ d₂ := by
  unfold contractionOn
  refine ForMathlib.Fintype.sum_piFinsetUnion_mul (fun _ => Fin d) hdisj fun _ _ => ?_
  rw [List.map_append, List.prod_append]
  have hmem {fs : List (FactorTable R V)} {f v} (hf : f ∈ fs) (hv : v ∈ f.scope) :
      v ∈ vars fs := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨f, hf, hv⟩)
  refine congrArg₂ (· * ·) (prod_map_evalAt_congr fun f hf v hv => ?_)
    (prod_map_evalAt_congr fun f hf v hv => ?_)
  · simp [h₁ (hmem hf hv), Equiv.piFinsetUnion_left]
  · simp [h₂ (hmem hf hv), Equiv.piFinsetUnion_right]

/-- Disconnected factor tables multiply over `contraction`. -/
theorem contraction_append_of_disjoint [CommSemiring R] [DecidableEq V] (d : ℕ)
    {fs₁ fs₂ : List (FactorTable R V)} (hdisj : Disjoint (vars fs₁) (vars fs₂)) :
    contraction d (fs₁ ++ fs₂) = contraction d fs₁ * contraction d fs₂ := by
  have hvars : vars (fs₁ ++ fs₂) = vars fs₁ ∪ vars fs₂ := by
    ext v; simp [vars]
  rw [contraction, hvars, contraction, contraction]
  exact contractionOn_append_of_disjoint d hdisj Finset.Subset.rfl Finset.Subset.rfl

/-- Relabeling factor scopes through a variable equivalence preserves `contractionOn`. -/
@[expose] def relabel (e : V → W) (f : FactorTable R V) : FactorTable R W :=
  { scope := f.scope.map e, entries := f.entries }

@[simp]
theorem relabel_scope (e : V → W) (f : FactorTable R V) :
    (relabel e f).scope = f.scope.map e := rfl

@[simp]
theorem relabel_entries (e : V → W) (f : FactorTable R V) :
    (relabel e f).entries = f.entries := rfl

theorem contractionOn_relabel_equiv [Semiring R] [DecidableEq V] [DecidableEq W] (d : ℕ)
    (e : V ≃ W) (factors : List (FactorTable R V)) (declared : Finset V) :
    contractionOn d (factors.map (relabel e)) (declared.map e.toEmbedding) =
      contractionOn d factors declared := by
  unfold contractionOn
  refine Fintype.sum_equiv
    (Equiv.piCongrLeft' (fun _ => Fin d) (Equiv.subtypeEquiv e fun _ => by simp).symm) _ _
    fun σ => ?_
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun f _ => ?_)
  simp only [Function.comp_def, evalAt, relabel, List.map_map]
  congr 2
  exact List.map_congr_left fun v _ => by by_cases hv : v ∈ declared <;> simp [hv]

end Evaluation

/-! ### Bridge from `CSP` over any finite domain -/

section CSPBridge

variable {Rel V D R : Type*}

/-- Compile one constraint into an explicit factor table at domain size `d` using bijection
`e : D ≃ Fin d`. -/
@[expose] def ofConstraint [Inhabited D] (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R)
    (c : Constraint Rel V) : FactorTable R V :=
  { scope := c.scope
    entries := Array.ofFn fun i : Fin (d ^ c.scope.length) =>
      let args := (lsbDecode d c.scope.length i.val).map fun k =>
        if hk : k < d then e.symm ⟨k, hk⟩ else default
      wt c.rel args }

/-- Compile an entire CSP instance into a list of explicit factor tables. -/
@[expose] def ofCSP [Inhabited D] (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R)
    (F : CSP Rel V) : List (FactorTable R V) :=
  F.map (ofConstraint d e wt)

theorem wellFormed_ofConstraint [Inhabited D] (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R)
    (c : Constraint Rel V) : (ofConstraint d e wt c).WellFormed d := by
  simp [WellFormed, ofConstraint]

@[simp]
theorem vars_ofCSP [DecidableEq V] [Inhabited D] (d : ℕ) (e : D ≃ Fin d)
    (wt : Rel → List D → R) (F : CSP Rel V) :
    vars (ofCSP d e wt F) = F.vars.toFinset := by
  simp [vars, ofCSP, List.flatMap_map, ofConstraint, CSP.vars]

/-- Evaluating `ofConstraint` at `fun v => (e (σ v)).1` recovers the original constraint weight,
preserving arbitrary repeated variables and empty scopes. -/
theorem evalAt_ofConstraint [Zero R] [Inhabited D] (d : ℕ) (e : D ≃ Fin d)
    (wt : Rel → List D → R) (c : Constraint Rel V) (σ : V → D) :
    (ofConstraint d e wt c).evalAt d (fun v => (e (σ v)).val) = wt c.rel (c.scope.map σ) := by
  refine (evalAt_tabulate d c.scope (fun digits => wt c.rel (digits.map fun k =>
    if hk : k < d then e.symm ⟨k, hk⟩ else default)) (fun v => (e (σ v)).val)
    (fun v _ => (e (σ v)).isLt)).trans ?_
  simp [List.map_map, Function.comp_def]

/-- Contracting `ofCSP` over `declared` (containing `F.vars.toFinset`) equals
`F.partitionFunctionOn wt declared`. -/
theorem contractionOn_ofCSP [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R) {F : CSP Rel V} {declared : Finset V}
    (hvars : F.vars.toFinset ⊆ declared) :
    contractionOn d (ofCSP d e wt F) declared = F.partitionFunctionOn wt declared := by
  let eAssign : (declared → Fin d) ≃ (declared → D) :=
    Equiv.piCongrRight fun _ => e.symm
  rw [contractionOn, partitionFunctionOn]
  refine Fintype.sum_equiv eAssign _ _ fun σ => ?_
  rw [ofCSP, List.map_map]
  change (F.map fun c => (ofConstraint d e wt c).evalAt d
    (fun v => if h : v ∈ declared then (σ ⟨v, h⟩).val else 0)).prod =
    F.weight wt (fun v => if h : v ∈ declared then e.symm (σ ⟨v, h⟩) else default)
  rw [CSP.weight]
  congr 1
  refine List.map_congr_left fun c hc => ?_
  rw [← evalAt_ofConstraint d e wt c]
  refine evalAt_congr fun v hv => ?_
  simp [hvars (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩))]

/-- Contracting `ofCSP` over its occurring variables equals `F.partitionFunction wt`. -/
theorem contraction_ofCSP [Semiring R] [DecidableEq V] [Fintype D] [Inhabited D]
    (d : ℕ) (e : D ≃ Fin d) (wt : Rel → List D → R) (F : CSP Rel V) :
    contraction d (ofCSP d e wt F) = F.partitionFunction wt := by
  rw [contraction, vars_ofCSP, partitionFunction_eq_partitionFunctionOn]
  exact contractionOn_ofCSP d e wt Finset.Subset.rfl

end CSPBridge

/-! ### Bridge to `ExplicitTensorNetwork` and `TensorNetwork` at `d = 2` -/

section TensorBridge

variable {R : Type*}

/-- Convert a list of factor tables on `ℕ`-named variables into an `ExplicitTensorNetwork R`
with `m` declared edges `0, ..., m - 1`. -/
@[expose] def toExplicitTensorNetwork (m : ℕ) (factors : List (FactorTable R ℕ)) :
    ExplicitTensorNetwork R :=
  { numEdges := m
    vertices := factors.map fun f => (f.scope, f.entries.toList) }

/-- Convert an `ExplicitTensorNetwork R` into a list of `FactorTable R ℕ` tables. -/
@[expose] def ofExplicitTensorNetwork (net : ExplicitTensorNetwork R) : List (FactorTable R ℕ) :=
  net.vertices.map fun v => { scope := v.1, entries := v.2.toArray }

/-- Reindex the edge bits once for any representation of the vertex tables. Out-of-range
ports read the zero digit, just as they read the default bit in a described network. -/
private theorem contractionOn_tables {T : Type*} [CommSemiring R] (eval : T → List Bool → R)
    (net : DescribedNetwork T) (rows : List ℕ × T → Array R)
    (hrows : ∀ v ∈ net.vertices, ∀ bs : List Bool, bs.length = v.1.length →
      eval v.2 bs = (rows v).getD (BitString.lsbValue bs) 0) :
    contractionOn 2 (net.vertices.map fun v => ⟨v.1, rows v⟩) (Finset.range net.numEdges) =
      DescribedNetwork.contraction eval net := by
  let e : Fin net.numEdges ≃ Finset.range net.numEdges :=
    Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_range.symm)
  let assign := e.arrowCongr finTwoEquiv.symm
  have digit (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [contractionOn, DescribedNetwork.contraction]
  refine (Fintype.sum_equiv assign _ _ fun x => ?_).symm
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun v hv => ?_)
  rw [hrows v hv _ (by simp [DescribedNetwork.wordBits]), ← ofDigits_two_eq_lsbValue,
    DescribedNetwork.wordBits, List.map_map, Function.comp_apply, evalAt]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, List.getD_ofFn_eq_dite]
  by_cases hi : i < net.numEdges
  · rw [dite_eq_left hi, dite_eq_left (Finset.mem_range.mpr hi)]
    exact (digit _).symm
  · simp [hi]

/-- Contracting an `ExplicitTensorNetwork R` equals `FactorTable.contractionOn 2` of
`ofExplicitTensorNetwork` on `Finset.range net.numEdges`. -/
theorem contractionOn_ofExplicitTensorNetwork [CommSemiring R]
    (net : ExplicitTensorNetwork R) :
    contractionOn 2 (ofExplicitTensorNetwork net) (Finset.range net.numEdges) =
      net.contraction := by
  rw [← DescribedNetwork.contraction_entry]
  refine contractionOn_tables ExplicitTensorNetwork.entry net (fun v => v.2.toArray) ?_
  intro v _ bs _
  simp [ExplicitTensorNetwork.entry, List.getD_eq_getElem?_getD]

/-- Contracting `toExplicitTensorNetwork m factors` equals `FactorTable.contractionOn 2` on
`Finset.range m`. -/
theorem contraction_toExplicitTensorNetwork [CommSemiring R] (m : ℕ)
    (factors : List (FactorTable R ℕ)) :
    (toExplicitTensorNetwork m factors).contraction =
      contractionOn 2 factors (Finset.range m) := by
  have h := (contractionOn_ofExplicitTensorNetwork (toExplicitTensorNetwork m factors)).symm
  rw [h]
  congr 1
  simp only [ofExplicitTensorNetwork, toExplicitTensorNetwork, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

/-- Materialize the vertex functions on all words of their respective port lengths. -/
@[expose] def ofDescribedNetwork {T : Type*} (eval : T → List Bool → R)
    (net : DescribedNetwork T) : List (FactorTable R ℕ) :=
  net.vertices.map fun v =>
    { scope := v.1
      entries := Array.ofFn fun i : Fin (2 ^ v.1.length) =>
        eval v.2 ((lsbDecode 2 v.1.length i.val).map fun k => decide (k ≠ 0)) }

/-- Tabulating any vertex evaluator preserves the contraction, even for repeated or empty
port lists. -/
theorem contractionOn_ofDescribedNetwork {T : Type*} [CommSemiring R]
    (eval : T → List Bool → R) (net : DescribedNetwork T) :
    contractionOn 2 (ofDescribedNetwork eval net) (Finset.range net.numEdges) =
      DescribedNetwork.contraction eval net := by
  refine contractionOn_tables eval net (fun v => Array.ofFn fun i : Fin (2 ^ v.1.length) =>
    eval v.2 ((lsbDecode 2 v.1.length i.val).map fun k => decide (k ≠ 0))) ?_
  intro v _ bs hlen
  rw [← hlen, ← ofDigits_two_eq_lsbValue]
  have hbit : (fun k : ℕ => decide (k ≠ 0)) ∘ Bool.toNat = id := by
    funext b
    cases b <;> rfl
  simpa only [evalAt, List.map_map, hbit, List.map_id] using
    (evalAt_tabulate 2 bs (fun digits => eval v.2 (digits.map fun k => decide (k ≠ 0)))
      Bool.toNat (fun b _ => Bool.toNat_lt b)).symm

/-- Contracting an arbitrary `TensorNetwork R Bool V E` matches `FactorTable.contractionOn 2`
of its explicit table representation. -/
theorem contraction_tensorNetwork_eq_factorTable {V E : Type*} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] [CommSemiring R] {n m : ℕ}
    (N : TensorNetwork R Bool V E) (ev : V ≃ Fin n) (ee : E ≃ Fin m) :
    N.contraction =
      contractionOn 2 (ofExplicitTensorNetwork (N.toExplicit ev ee)) (Finset.range m) := by
  rw [← TensorNetwork.contraction_toExplicit N ev ee]
  exact (contractionOn_ofExplicitTensorNetwork (N.toExplicit ev ee)).symm

end TensorBridge

end FactorTable

end Cslib.Logic.PL.CSP
