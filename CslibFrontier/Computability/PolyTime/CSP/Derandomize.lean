/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Computability.PolyTime.PessimisticEstimator
public import CslibFrontier.Logics.Propositional.CSP.Derandomize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time conditional-expectations derandomization for bounded-arity Boolean CSPs

Certifies deterministic multi-tape Turing polynomial-time computability (`ComputableInPolyTime`)
of the method of conditional expectations (`Cslib.Logic.PL.CSP.derandomizeState`) for any
bounded-arity Boolean CSP language whose predicate evaluator `sem` is computable in polynomial
time, given an instance `F : CSP Rel ℕ` and a rational randomized assignment table
`gTable : List (ℕ × ℚ)` (defaulting unlisted variables to mean `0`, the uniform bit)
[O'Donnell, Exercise 7.21][ODonnell2014].

On instances whose constraint scopes have length at most `k` and distinct variables,
`derandomizeCSP k sem (F, gTable)` coincides with `F.derandomizeState sem (lookupMean gTable)`
(`derandomizeCSP_eq_derandomizeState`) and produces an assignment achieving at least
`F.expectedSatFraction sem (fun v => (lookupMean gTable v : ℝ))` (`derandomizeCSP_polyTime_spec`).
Specializing to `gTable = []` yields certified deterministic polynomial-time `7 / 8`-approximation
for Max-E3-Sat (`derandomizeMaxE3Sat_polyTime_spec`, complementing Johnson's CNF-encoded algorithm
`Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx` on the generic `CSP` representation) and
`1 / 2`-approximation for Max-3-Lin (`derandomizeMax3Lin_polyTime_spec`)
[O'Donnell, Exercises 7.20(b) and 7.21][ODonnell2014].

## Main definitions

* `Cslib.Complexity.CSP.encAssign`, `Cslib.Complexity.CSP.encBoolAssign`,
  `Cslib.Complexity.CSP.encMeanTable`: framed association-list encodings for domain-`D` variable
  assignments `List (ℕ × D)`, Boolean assignments `List (ℕ × Bool)`, and rational mean tables
  `List (ℕ × ℚ)`.
* `Cslib.Complexity.CSP.lookupMean`: read a variable's rational mean from an association list
  `gTable : List (ℕ × ℚ)`, defaulting to `0`.
* `Cslib.Complexity.CSP.cspDerandomizeGreedyInput`: `PolyTimeGreedyInput` bundle for bounded-arity
  Boolean CSP conditional-expectations derandomization.
* `Cslib.Complexity.CSP.derandomizeCSP`: deterministic bounded-arity CSP derandomizer.
* `Cslib.Complexity.CSP.derandomizeMaxE3Sat`, `Cslib.Complexity.CSP.derandomizeMax3Lin`:
  uniform-assignment specializations for Max-E3-Sat (`k = 3`, `MaxCSP.clauseSem`) and Max-3-Lin
  (`k = 3`, `CSP.paritySem`).

## Main results

* `Cslib.Complexity.CSP.derandomizeCSP_eq_derandomizeState`: agreement with
  `CSP.derandomizeState` on all arity-`≤ k` instances.
* `Cslib.Complexity.CSP.computableInPolyTime_derandomizeCSP`,
  `Cslib.Complexity.CSP.derandomizeCSP_polyTime_spec`: multi-tape Turing `ComputableInPolyTime`
  and value guarantee for Exercise 7.21.
* `Cslib.Complexity.CSP.expectedSatFraction_zero_le_satFraction_derandomizeCSP`: shared
  empty-table (`gTable = []`) uniform-assignment value guarantee for `derandomizeCSP`.
* `Cslib.Complexity.CSP.derandomizeMaxE3Sat_polyTime_spec`,
  `Cslib.Complexity.CSP.derandomizeMax3Lin_polyTime_spec`: certified deterministic polynomial-time
  `7 / 8`-approximation for Max-E3-Sat and `1 / 2`-approximation for Max-3-Lin.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Computability Cslib.BitString
open Turing.MultiTapeTM ComputableInPolyTime

variable {Rel : Type}

/-- Framed association-list encoding of a domain-`D` variable assignment `List (ℕ × D)` with binary
variable indices (`encNat`) and domain encoding `encD`. -/
abbrev encAssign {D : Type} (encD : D ↪ List Bool) : List (ℕ × D) ↪ List Bool :=
  encList (encProd encNat encD)

/-- Framed association-list encoding of a Boolean variable assignment `List (ℕ × Bool)` with
binary variable indices (`encNat`) and Boolean values (`encBool`). -/
abbrev encBoolAssign : List (ℕ × Bool) ↪ List Bool :=
  encAssign encBool

/-- Framed association-list encoding of a rational randomized-assignment mean table
`List (ℕ × ℚ)` with binary variable indices (`encNat`) and binary rationals (`encRat`). -/
abbrev encMeanTable : List (ℕ × ℚ) ↪ List Bool :=
  encAssign encRat

/-- Read a variable's rational mean from an association list `gTable : List (ℕ × ℚ)`, defaulting
to `0` (uniform random bit) for unlisted variables. -/
@[expose] def lookupMean (gTable : List (ℕ × ℚ)) (v : ℕ) : ℚ :=
  (gTable.lookup v).getD 0

/-- Bit-string enumeration capped at a fixed constant arity `k`. -/
@[expose] def enumListCapped (k n : ℕ) : List (List Bool) :=
  enumList (min n k)

/-- Capped rational constraint satisfaction probability, agreeing with `Constraint.satProbQ`
whenever `c.scope.length ≤ k`. -/
@[expose] def constraintSatProbBoundedQ (k : ℕ) (sem : Rel → List Bool → Bool)
    (g : ℕ → ℚ) (c : Constraint Rel ℕ) : ℚ :=
  let μs := c.scope.map g
  ((enumListCapped k c.scope.length).map fun a =>
    if sem c.rel a then
      ((μs.zip a).map fun p => (1 + (if p.2 then (-1 : ℚ) else 1) * p.1) / 2).prod
    else 0).sum

/-- Capped expected number of violated constraints under `CSP.partialMean (lookupMean gTable) s`. -/
@[expose] def expectedUnsatBoundedQ (k : ℕ) (sem : Rel → List Bool → Bool)
    (gTable : List (ℕ × ℚ)) (s : List (ℕ × Bool)) (F : CSP Rel ℕ) : ℚ :=
  (F.map fun c =>
    1 - constraintSatProbBoundedQ k sem (CSP.partialMean (lookupMean gTable) s) c).sum

/-- `PolyTimeGreedyInput` bundle for bounded-arity Boolean CSP conditional-expectations
derandomization. -/
@[expose] def cspDerandomizeGreedyInput (k : ℕ) (sem : Rel → List Bool → Bool) :
    PolyTimeGreedyInput (CSP Rel ℕ × List (ℕ × ℚ)) ℕ (List (ℕ × Bool)) ℚ where
  rounds p := p.1.distinctVars
  init _ := []
  branch _ v b s := (v, b) :: s
  estimate p s := expectedUnsatBoundedQ k sem p.2 s p.1

/-- Deterministic conditional-expectations derandomizer for arity-`≤ k` Boolean CSP instances
paired with a rational randomized assignment table. -/
@[expose] def derandomizeCSP (k : ℕ) (sem : Rel → List Bool → Bool)
    (input : CSP Rel ℕ × List (ℕ × ℚ)) : List (ℕ × Bool) :=
  (cspDerandomizeGreedyInput k sem).run input

private theorem constraintSatProbBoundedQ_eq_of_le {k : ℕ} (sem : Rel → List Bool → Bool)
    (g : ℕ → ℚ) {c : Constraint Rel ℕ} (hc : c.scope.length ≤ k) :
    constraintSatProbBoundedQ k sem g c = c.satProbQ sem g := by
  simp only [constraintSatProbBoundedQ, Constraint.satProbQ, enumListCapped, Nat.min_eq_left hc]

private theorem expectedUnsatBoundedQ_eq_of_le {k : ℕ} (sem : Rel → List Bool → Bool)
    (gTable : List (ℕ × ℚ)) (s : List (ℕ × Bool)) {F : CSP Rel ℕ}
    (hk : ∀ c ∈ F, c.scope.length ≤ k) :
    expectedUnsatBoundedQ k sem gTable s F =
      F.expectedUnsatQ sem (CSP.partialMean (lookupMean gTable) s) := by
  simp only [expectedUnsatBoundedQ, CSP.expectedUnsatQ]
  exact congrArg List.sum <| List.map_congr_left fun c hc => by
    rw [constraintSatProbBoundedQ_eq_of_le sem _ (hk c hc)]

/-- On every arity-`≤ k` CSP instance, `derandomizeCSP k sem (F, gTable)` equals
`F.derandomizeState sem (lookupMean gTable)`. -/
theorem derandomizeCSP_eq_derandomizeState {k : ℕ} (sem : Rel → List Bool → Bool)
    {F : CSP Rel ℕ} (hk : ∀ c ∈ F, c.scope.length ≤ k) (gTable : List (ℕ × ℚ)) :
    derandomizeCSP k sem (F, gTable) = F.derandomizeState sem (lookupMean gTable) := by
  have heq : (fun s => expectedUnsatBoundedQ k sem gTable s F) =
      (fun s => F.expectedUnsatQ sem (CSP.partialMean (lookupMean gTable) s)) :=
    funext fun s => expectedUnsatBoundedQ_eq_of_le sem gTable s hk
  simp only [derandomizeCSP, PolyTimeGreedyInput.run, cspDerandomizeGreedyInput,
    CSP.derandomizeState, heq]

private theorem computableInPolyTime_enumListCapped :
    ∀ k : ℕ, ComputableInPolyTime (enumListCapped k) encUnary (encList (encList encBool))
  | 0 => by
    have heq : enumListCapped 0 = fun _ => [[]] := by
      funext n
      simp [enumListCapped]
    rw [heq]
    exact const [[]]
  | k + 1 => by
    have ih := computableInPolyTime_enumListCapped k
    have hite : ComputableInPolyTime
        (fun n : ℕ => if n ≤ k then enumListCapped k n else enumList (k + 1))
        encUnary (encList (encList encBool)) := by
      polytime
    refine hite.of_enc_eq fun n => congrArg (encList (encList encBool)) ?_
    simp only [enumListCapped]
    split_ifs with hle
    · rw [Nat.min_eq_left (Nat.le_succ_of_le hle), Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega)]

private theorem computableInPolyTime_partialMean :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℚ) × List (ℕ × Bool)) × ℕ =>
        CSP.partialMean (lookupMean p.1.1) p.1.2 p.2)
      (encProd (encProd encMeanTable encBoolAssign) encNat)
      encRat := by
  have h : ComputableInPolyTime
      (fun p : (List (ℕ × ℚ) × List (ℕ × Bool)) × ℕ =>
        (p.1.2.lookup p.2).elim ((p.1.1.lookup p.2).elim (0 : ℚ) fun q => q)
          fun b => if b then (-1 : ℚ) else 1)
      (encProd (encProd encMeanTable encBoolAssign) encNat)
      encRat := by
    polytime
  refine h.of_enc_eq fun p => congrArg encRat ?_
  unfold CSP.partialMean lookupMean
  cases p.1.2.lookup p.2 with
  | none =>
    cases p.1.1.lookup p.2 <;> rfl
  | some b => rfl

private theorem computableInPolyTime_expectedUnsatBoundedQ (k : ℕ)
    (encRel : Rel ↪ List Bool) (sem : Rel → List Bool → Bool)
    (hsem : ComputableInPolyTime (fun p : Rel × List Bool => sem p.1 p.2)
      (encProd encRel (encList encBool)) encBool) :
    ComputableInPolyTime
      (fun p : (CSP Rel ℕ × List (ℕ × ℚ)) × List (ℕ × Bool) =>
        expectedUnsatBoundedQ k sem p.1.2 p.2 p.1.1)
      (encProd (encProd (encCSP encRel encNat) encMeanTable) encBoolAssign)
      encRat := by
  have henum := computableInPolyTime_enumListCapped k
  have hmean := computableInPolyTime_partialMean
  have hterm : ComputableInPolyTime
      (fun q : ((List (ℕ × ℚ) × List (ℕ × Bool)) × Constraint Rel ℕ) × List Bool =>
        if sem q.1.2.rel q.2 then
          (((q.1.2.scope.map (CSP.partialMean (lookupMean q.1.1.1) q.1.1.2)).zip q.2).map
            fun r => (1 + (if r.2 then (-1 : ℚ) else 1) * r.1) / 2).prod
        else 0)
      (encProd (encProd (encProd encMeanTable encBoolAssign) (encConstraint encRel encNat))
        (encList encBool))
      encRat := by
    polytime
  have hconstraint : ComputableInPolyTime
      (fun q : (List (ℕ × ℚ) × List (ℕ × Bool)) × Constraint Rel ℕ =>
        1 - constraintSatProbBoundedQ k sem (CSP.partialMean (lookupMean q.1.1) q.1.2) q.2)
      (encProd (encProd encMeanTable encBoolAssign) (encConstraint encRel encNat))
      encRat := by
    unfold constraintSatProbBoundedQ
    polytime
  unfold expectedUnsatBoundedQ
  polytime

private theorem length_encAssign_cons_le
    (p : CSP Rel ℕ × List (ℕ × ℚ)) (s : List (ℕ × Bool)) (v : ℕ) (b : Bool)
    (hv : v ∈ p.1.distinctVars) :
    (encBoolAssign ((v, b) :: s)).length ≤
      (encBoolAssign s).length +
        (4 * (encList encNat p.1.distinctVars).length + 12) := by
  have hv_len : (encNat v).length ≤ (encList encNat p.1.distinctVars).length :=
    SizedListEncoding.length_elem_le p.1.distinctVars v hv
  have hb_len : (encBool b).length = 1 := by cases b <;> rfl
  enc_len [encBoolAssign, encAssign]

/-- **Exercise 7.21 polynomial-time certificate** [O'Donnell, Exercise 7.21][ODonnell2014]:
for any fixed arity bound `k` and polynomial-time relation semantics `sem`, deterministic
conditional-expectations derandomization `derandomizeCSP k sem` is computable in polynomial time
on multi-tape Turing machines. -/
theorem computableInPolyTime_derandomizeCSP (k : ℕ) (encRel : Rel ↪ List Bool)
    (sem : Rel → List Bool → Bool)
    (hsem : ComputableInPolyTime (fun p : Rel × List Bool => sem p.1 p.2)
      (encProd encRel (encList encBool)) encBool) :
    ComputableInPolyTime (derandomizeCSP k sem)
      (encProd (encCSP encRel encNat) encMeanTable) encBoolAssign := by
  have hrounds : ComputableInPolyTime
      (fun p : CSP Rel ℕ × List (ℕ × ℚ) => p.1.distinctVars)
      (encProd (encCSP encRel encNat) encMeanTable)
      (encList encNat) := by
    fun_prop
  have hbranch : ComputableInPolyTime
      (fun q : ((((CSP Rel ℕ × List (ℕ × ℚ)) × List (ℕ × Bool)) × ℕ) × Bool) =>
        (cspDerandomizeGreedyInput k sem).branch q.1.1.1 q.1.2 q.2 q.1.1.2)
      (PolyTimeGreedyInput.encBranchInput
        (encProd (encCSP encRel encNat) encMeanTable) encBoolAssign encNat)
      encBoolAssign := by
    unfold PolyTimeGreedyInput.encBranchInput cspDerandomizeGreedyInput
    fun_prop
  have hest := computableInPolyTime_expectedUnsatBoundedQ k encRel sem hsem
  exact (cspDerandomizeGreedyInput k sem).computableInPolyTime_run hrounds (const [])
    hbranch hest (by fun_prop)
    (growth := fun p => 4 * (encList encNat p.1.distinctVars).length + 12)
    (by growth_poly [hrounds]) length_encAssign_cons_le

/-- **Exercise 7.21 combined specification** [O'Donnell, Exercise 7.21][ODonnell2014]:
`derandomizeCSP k sem` runs in polynomial time on multi-tape Turing machines, and on every
arity-`≤ k` distinct-variable CSP instance `F` and valid rational randomized assignment `gTable`
(`|lookupMean gTable v| ≤ 1`), outputs a deterministic assignment achieving value at least
`F.expectedSatFraction sem (fun v => (lookupMean gTable v : ℝ))`. -/
theorem derandomizeCSP_polyTime_spec (k : ℕ) (encRel : Rel ↪ List Bool)
    (sem : Rel → List Bool → Bool)
    (hsem : ComputableInPolyTime (fun p : Rel × List Bool => sem p.1 p.2)
      (encProd encRel (encList encBool)) encBool) :
    ComputableInPolyTime (derandomizeCSP k sem)
        (encProd (encCSP encRel encNat) encMeanTable) encBoolAssign ∧
      ∀ (F : CSP Rel ℕ) (gTable : List (ℕ × ℚ)),
        (∀ c ∈ F, c.scope.length ≤ k ∧ c.scope.Nodup) →
        (∀ v, |lookupMean gTable v| ≤ 1) →
        F.expectedSatFraction sem (fun v => (lookupMean gTable v : ℝ)) ≤
          F.satFraction sem
            (fun v => ((derandomizeCSP k sem (F, gTable)).lookup v).getD false) := by
  refine ⟨computableInPolyTime_derandomizeCSP k encRel sem hsem, fun F gTable hF hg => ?_⟩
  rw [derandomizeCSP_eq_derandomizeState sem (fun c hc => (hF c hc).1) gTable]
  exact CSP.expectedSatFraction_le_satFraction_derandomize sem hg (fun c hc => (hF c hc).2)

/-- Starting `derandomizeCSP k sem` from the empty mean table `[]` (the uniform randomized
assignment `0`) achieves at least `F.expectedSatFraction sem 0` on every arity-`≤ k`
distinct-variable instance. -/
theorem expectedSatFraction_zero_le_satFraction_derandomizeCSP {k : ℕ}
    (sem : Rel → List Bool → Bool) {F : CSP Rel ℕ}
    (hF : ∀ c ∈ F, c.scope.length ≤ k ∧ c.scope.Nodup) :
    F.expectedSatFraction sem 0 ≤
      F.satFraction sem (fun v => ((derandomizeCSP k sem (F, [])).lookup v).getD false) := by
  rw [derandomizeCSP_eq_derandomizeState sem (fun c hc => (hF c hc).1) []]
  have hder := CSP.expectedSatFraction_le_satFraction_derandomize sem (F := F)
    (g := lookupMean []) (fun _ => by simp [lookupMean]) (fun c hc => (hF c hc).2)
  have h0 : (fun v : ℕ => (lookupMean [] v : ℝ)) = 0 := funext fun _ => by simp [lookupMean]
  rwa [h0] at hder

/-- Deterministic polynomial-time `7 / 8`-approximation for Max-E3-Sat via conditional
expectations starting from the uniform randomized assignment (`gTable = []`). -/
@[expose] def derandomizeMaxE3Sat (F : CSP (List Bool) ℕ) : List (ℕ × Bool) :=
  derandomizeCSP 3 MaxCSP.clauseSem (F, [])

/-- Deterministic polynomial-time `1 / 2`-approximation for Max-3-Lin via conditional
expectations starting from the uniform randomized assignment (`gTable = []`). -/
@[expose] def derandomizeMax3Lin (F : CSP Bool ℕ) : List (ℕ × Bool) :=
  derandomizeCSP 3 CSP.paritySem (F, [])

private theorem computableInPolyTime_clauseSem :
    ComputableInPolyTime (fun p : List Bool × List Bool => MaxCSP.clauseSem p.1 p.2)
      (encProd (encList encBool) (encList encBool)) encBool := by
  unfold MaxCSP.clauseSem
  polytime

private theorem computableInPolyTime_paritySem :
    ComputableInPolyTime (fun p : Bool × List Bool => CSP.paritySem p.1 p.2)
      (encProd encBool (encList encBool)) encBool := by
  have hfold : ComputableInPolyTime
      (fun l : List Bool => l.foldl Bool.xor false) (encList encBool) encBool :=
    (foldl_spec id' (const false) (by fun_prop)
      (invariant := fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (size := fun _ => 1) (.const 1) (fun _ _ b _ _ => by cases b <;> simp)).1
  unfold CSP.paritySem
  polytime

/-- **Deterministic polynomial-time `7 / 8`-approximation for Max-E3-Sat**
[O'Donnell, Exercises 7.20(b) and 7.21][ODonnell2014]. -/
theorem derandomizeMaxE3Sat_polyTime_spec :
    ComputableInPolyTime derandomizeMaxE3Sat (encCSP (encList encBool) encNat) encBoolAssign ∧
      ∀ F : CSP (List Bool) ℕ,
        (∀ c ∈ F, c.rel.length = 3 ∧ c.scope.length = 3 ∧ c.scope.Nodup) →
        7 / 8 ≤ F.satFraction MaxCSP.clauseSem
          (fun v => ((derandomizeMaxE3Sat F).lookup v).getD false) :=
  ⟨(computableInPolyTime_derandomizeCSP 3 (encList encBool) MaxCSP.clauseSem
      computableInPolyTime_clauseSem).comp (id'.prod (const [])),
    fun _ hF => (CSP.seven_eighths_le_expectedSatFraction_clauseSem_zero
      (fun c hc => ⟨(hF c hc).1, (hF c hc).2.1⟩)).trans
      (expectedSatFraction_zero_le_satFraction_derandomizeCSP MaxCSP.clauseSem
        (fun c hc => ⟨(hF c hc).2.1.le, (hF c hc).2.2⟩))⟩

/-- **Deterministic polynomial-time `1 / 2`-approximation for Max-3-Lin**
[O'Donnell, Exercises 7.20(b) and 7.21][ODonnell2014]. -/
theorem derandomizeMax3Lin_polyTime_spec :
    ComputableInPolyTime derandomizeMax3Lin (encCSP encBool encNat) encBoolAssign ∧
      ∀ F : CSP Bool ℕ,
        (∀ c ∈ F, c.scope ≠ [] ∧ c.scope.length ≤ 3 ∧ c.scope.Nodup) →
        1 / 2 ≤ F.satFraction CSP.paritySem
          (fun v => ((derandomizeMax3Lin F).lookup v).getD false) :=
  ⟨(computableInPolyTime_derandomizeCSP 3 encBool CSP.paritySem
      computableInPolyTime_paritySem).comp (id'.prod (const [])),
    fun _ hF => (CSP.half_le_expectedSatFraction_paritySem_zero (fun c hc => (hF c hc).1)).trans
      (expectedSatFraction_zero_le_satFraction_derandomizeCSP CSP.paritySem
        (fun c hc => ⟨(hF c hc).2.1, (hF c hc).2.2⟩))⟩

end Cslib.Complexity.CSP
