/-
Copyright (c) 2026 Phillipp Schoppmann, Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.CantorZassenhaus
public import CslibFrontier.Computability.PolyTime.FieldOps.RothRuckenstein
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OptionBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Sample-driven zero-error Roth-Ruckenstein root finding in binary field size

This module replaces the unary field enumeration in `FieldOps.RothRuckenstein` with the
sample-driven Cantor-Zassenhaus univariate root finder `FieldOps.czRootsOfSamples`, yielding
zero-error bivariate root finding over arbitrary represented fields in polynomial time in the
binary field cardinality `q : encNat`:

1. **Deterministic sample-driven core (`rrStepOfSamples`, `rrLevelsOfSamples`,
   `rrRootsOfSamples`)**: expands each Roth-Ruckenstein frontier node using
   `ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2)`, propagating `none` if any univariate
   root-finding call fails to split completely. An unconditional width guard
   `next.length ≤ Q.length` at each level never triggers on lawful finite fields and guarantees
   unconditional polynomial-time bounds without requiring a `FieldOps.Lawful` assumption.
2. **Zero-error exactness and deterministic splitting (`Lawful.rrLevelsOfSamples_perm`,
   `Lawful.rrRootsOfSamples_perm`, `Lawful.eval_eq_zero_of_mem_rrRootsOfSamples`,
   `Lawful.rrRootsOfSamples_spec`, `Lawful.rrRootsOfSamples_ne_none_of_separates`)**: on every
   `some roots`, the output is a duplicate-free permutation of the exact Roth-Ruckenstein root list
   (with every returned row having length `k` and decoding to an exact root `Q(X, f(X)) = 0` of
   degree `< k`). Whenever `samples` separates every pair of distinct roots along the exact
   Roth-Ruckenstein tree, `rrRootsOfSamples` succeeds (`≠ none`).
3. **Characteristic-2 deterministic `F₂`-basis completeness
   (`Lawful.rrRootsOfSamples_charTwo_of_span_eq_top`)**: over any finite field `F` of
   characteristic `2`, any sample list spanning `F` over `ZMod 2` causes `rrRootsOfSamples` to
   succeed deterministically with zero error.
4. **Unconditional binary-`q` polynomial-time certificates (`IsPolyTime.rrLevelsOfSamples`,
   `IsPolyTime.rrRootsOfSamples`)**: certified `ComputableInPolyTime` in binary field cardinality
   `q : encNat`, unary `k : encUnary`, and coefficient table `Q : encCoeffTable encα`.
5. **Strict PPT binary-prime bivariate root finding (`zmodBinOpsRRRootsCZ`)**: draws one shared
   sample list of size `rounds` from `ProbComp.sampleModNat (Nat.log 2 p + 5) p` via
   `OracleComp.replicate` and maps `(zmodBinOps p).rrRootsOfSamples p`. Certified `IsPPTOn` in
   binary `p : encNat`, zero-error exact on every supported `some`, with tree-wide union-bound
   failure probability at most `k * deg_Y(Q) ^ 2 * (3 / 4) ^ rounds` across all primes `p`
   (including `p = 2`).

## Main definitions

* `Cslib.FieldOps.rrStepOfSamples`, `Cslib.FieldOps.rrLevelsOfSamples`,
  `Cslib.FieldOps.rrRootsOfSamples`: sample-driven zero-error Roth-Ruckenstein frontier and root
  finding over `FieldOps`.
* `Cslib.FieldOps.encRRFrontier`: framed encoding for Roth-Ruckenstein frontier lists.
* `Cslib.FieldOps.zmodBinOpsRRRootsCZ`: strict PPT binary-prime bivariate root finder over `ZMod p`.

## Main results

* `Cslib.FieldOps.Lawful.rrLevelsOfSamples_perm`, `Cslib.FieldOps.Lawful.rrRootsOfSamples_perm`,
  `Cslib.FieldOps.Lawful.length_rrRootsOfSamples_le`,
  `Cslib.FieldOps.Lawful.eval_eq_zero_of_mem_rrRootsOfSamples`,
  `Cslib.FieldOps.Lawful.rrRootsOfSamples_spec`,
  `Cslib.FieldOps.Lawful.rrRootsOfSamples_ne_none_of_separates`: exact correspondence, output
  bound, zero-error exactness, and tree-wide deterministic splitting criterion.
* `Cslib.FieldOps.Lawful.rrRootsOfSamples_charTwo_of_span_eq_top`: deterministic completeness over
  characteristic-2 spanning bases.
* `Cslib.FieldOps.IsPolyTime.rrLevelsOfSamples`, `Cslib.FieldOps.IsPolyTime.rrRootsOfSamples`:
  unconditional polynomial-time certificates in binary `q : encNat`.
* `Cslib.FieldOps.isPPTOn_zmodBinOpsRRRootsCZ`, `Cslib.FieldOps.zmodBinOpsRRRootsCZ_sound`,
  `Cslib.FieldOps.zmodBinOpsRRRootsCZ_spec`, `Cslib.FieldOps.zmodBinOpsRRRootsCZ_none_le`: strict
  PPT certificate, zero-error soundness/exactness, and tree-wide failure-probability bound.

## References

* Adapted from `CslibFrontier/Computability/PolyTime/FieldOps/RothRuckenstein.lean` by Phillipp
  Schoppmann (Apache-2.0, commit `288704cd7b081bc08b7eda76bcff2e62d87097e6`) and
  `CslibFrontier/Computability/PolyTime/FieldOps/CantorZassenhaus.lean` by Edward Lockhart and
  Samuel Schlesinger (adapted from `CslibFrontier/Algorithms/Algebra/CantorZassenhaus.lean` by
  Edward Lockhart, Apache-2.0, commit `9ec6563f4c6325fb19155c722c9ac191dba1e4aa`) in
  `https://github.com/cslib-community/cslib-frontier`, lifting breadth-first Roth-Ruckenstein root
  finding from unary field enumeration to sample-driven Cantor-Zassenhaus splitting, binary-`q`
  polynomial-time certificates, characteristic-2 spanning-basis completeness, and strict PPT
  binary-prime sampling.
* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed-Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [D. G. Cantor and H. Zassenhaus, *A New Algorithm for Factoring Polynomials over Finite
  Fields*][CantorZassenhaus1981]
-/

public section

namespace Cslib.FieldOps

open Cslib.ForMathlib.Polynomial
  (coeffsBelow_eq_ofFn ofCoeffList_coeffsBelow_of_degree_lt)
open Cslib.Probability Polynomial Turing.MultiTapeTM
open scoped ENNReal Polynomial.Bivariate

/-! ### Deterministic sample-driven Roth-Ruckenstein operations -/

section Defs

variable {α : Type} [DecidableEq α]

/-- Single breadth-first Roth-Ruckenstein frontier expansion step driven by `samples` via
`FieldOps.czRootsOfSamples`. Propagates `none` if any frontier node fails to split completely. -/
@[expose] def rrStepOfSamples (ops : FieldOps α) (q : ℕ) (samples : List α)
    (frontier : List (List α × List (List α))) :
    Option (List (List α × List (List α))) :=
  let children := frontier.map fun p =>
    (ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2)).map fun roots =>
      roots.map fun β => (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))
  if children.all Option.isSome then
    some (children.flatMap fun o => o.getD [])
  else none

/-- Iterated `k`-step sample-driven Roth-Ruckenstein frontier over `ops`.

At each step, every frontier node's `X = 0` slice is solved with `ops.czRootsOfSamples q samples`,
propagating `none` if any node fails to split or if the next frontier width exceeds `Q.length`
(an unconditional size guard that never triggers on lawful finite fields). -/
@[expose] def rrLevelsOfSamples (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) (k : ℕ) : Option (List (List α × List (List α))) :=
  let step (acc : Option (List (List α × List (List α)))) :
      Option (List (List α × List (List α))) :=
    acc.bind fun frontier =>
      (ops.rrStepOfSamples q samples frontier).bind fun next =>
        if next.length ≤ Q.length then some next else none
  step^[k] (some (if ops.bivIsZero Q then [] else [([], ops.stripX Q)]))

/-- Zero-error sample-driven Roth-Ruckenstein bivariate root finder over `ops`.

Runs `k` breadth-first levels via `ops.rrLevelsOfSamples q samples Q k` and returns `some roots`
consisting of all ascending length-`k` coefficient lists whose final shifted table has zero
`Y^0`-row, or `none` if any univariate root-finding call along the tree failed to split. -/
@[expose] def rrRootsOfSamples (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) (k : ℕ) : Option (List (List α)) :=
  (ops.rrLevelsOfSamples q samples Q k).map fun frontier =>
    (frontier.filter fun p => ops.rowIsZero (p.2.getD 0 [])).map Prod.fst

/-- Framed encoding of a Roth-Ruckenstein breadth-first frontier list `(prefix, table)` over
element encoding `encα`. -/
abbrev encRRFrontier {α : Type} (encα : α ↪ List Bool) :
    List (List α × List (List α)) ↪ List Bool :=
  encList (encProd (encList encα) (encCoeffTable encα))

end Defs

/-! ### Unfolding equations and unconditional structural invariants -/

section Structural

variable {α : Type} [DecidableEq α]

/-- Expanding an empty frontier succeeds with `some []`. -/
@[simp, scoped grind =]
theorem rrStepOfSamples_nil (ops : FieldOps α) (q : ℕ) (samples : List α) :
    ops.rrStepOfSamples q samples [] = some [] := rfl

/-- `ops.rrStepOfSamples q samples frontier` returns `none` iff some frontier node's `X = 0` slice
causes `ops.czRootsOfSamples q samples` to return `none`. -/
theorem rrStepOfSamples_eq_none_iff (ops : FieldOps α) (q : ℕ) (samples : List α)
    (frontier : List (List α × List (List α))) :
    ops.rrStepOfSamples q samples frontier = none ↔
      ∃ p ∈ frontier, ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2) = none := by
  dsimp only [rrStepOfSamples]
  split_ifs with hall
  · simp only [false_iff, not_exists, not_and]
    intro p hp hnone
    have hmem := List.all_eq_true.mp hall _ (List.mem_map_of_mem hp)
    simp [hnone] at hmem
  · simp only [true_iff]
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, not_forall] at hall
    obtain ⟨p, hp, hns⟩ := hall
    refine ⟨p, hp, ?_⟩
    cases hcz : ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2) with
    | none => rfl
    | some _ => simp [hcz] at hns

private theorem rrStepOfSamples_eq_some_iff (ops : FieldOps α) (q : ℕ) (samples : List α)
    (frontier next : List (List α × List (List α))) :
    ops.rrStepOfSamples q samples frontier = some next ↔
      (∀ p ∈ frontier, ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2) ≠ none) ∧
      next = frontier.flatMap fun p =>
        ((ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2)).getD []).map fun β =>
          (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β)) := by
  have hflat : ∀ l : List (List α × List (List α)),
      (l.map fun p => (ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2)).map fun roots =>
          roots.map fun β => (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))).flatMap
        (fun o => o.getD []) =
        l.flatMap fun p =>
          ((ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2)).getD []).map fun β =>
            (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β)) := fun l => by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    cases ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2) <;> rfl
  dsimp only [rrStepOfSamples]
  split_ifs with hall
  · have hne : ∀ p ∈ frontier, ops.czRootsOfSamples q samples (ops.evalZeroPoly p.2) ≠ none := by
      intro p hp hnone
      have := List.all_eq_true.mp hall _ (List.mem_map_of_mem hp)
      simp [hnone] at this
    rw [Option.some.injEq, hflat, eq_comm]
    exact (and_iff_right hne).symm
  · constructor
    · intro h
      exact nomatch h
    · rintro ⟨hne, _⟩
      exfalso
      apply hall
      refine List.all_eq_true.mpr fun o ho => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
      obtain ⟨roots, hsome⟩ := Option.ne_none_iff_exists'.mp (hne p hp)
      simp [hsome]

/-- Level `0` of `ops.rrLevelsOfSamples` initializes to `[]` if `ops.bivIsZero Q` holds, and
`[([], ops.stripX Q)]` otherwise. -/
@[simp, scoped grind =]
theorem rrLevelsOfSamples_zero (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) :
    ops.rrLevelsOfSamples q samples Q 0 =
      some (if ops.bivIsZero Q then [] else [([], ops.stripX Q)]) := rfl

/-- One breadth-first step of `ops.rrLevelsOfSamples`, applying `rrStepOfSamples` and checking
the unconditional frontier-width guard `next.length ≤ Q.length`. -/
@[simp, scoped grind =]
theorem rrLevelsOfSamples_succ (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) (k : ℕ) :
    ops.rrLevelsOfSamples q samples Q (k + 1) =
      (ops.rrLevelsOfSamples q samples Q k).bind fun frontier =>
        (ops.rrStepOfSamples q samples frontier).bind fun next =>
          if next.length ≤ Q.length then some next else none := by
  simp only [rrLevelsOfSamples, Function.iterate_succ_apply']

private theorem rrLevelsOfSamples_eq_some_nil_of_bivIsZero (ops : FieldOps α) (q : ℕ)
    (samples : List α) {Q : List (List α)} (hz : ops.bivIsZero Q = true) (k : ℕ) :
    ops.rrLevelsOfSamples q samples Q k = some [] := by
  induction k with
  | zero => simp [hz]
  | succ k ih => simp [ih]

/-- `ops.rrLevelsOfSamples q samples [] k = some []`. -/
@[simp, scoped grind =]
theorem rrLevelsOfSamples_nil (ops : FieldOps α) (q : ℕ) (samples : List α) (k : ℕ) :
    ops.rrLevelsOfSamples q samples [] k = some [] :=
  rrLevelsOfSamples_eq_some_nil_of_bivIsZero ops q samples (by simp [bivIsZero]) k

/-- `ops.rrRootsOfSamples q samples [] k = some []`. -/
@[simp, scoped grind =]
theorem rrRootsOfSamples_nil (ops : FieldOps α) (q : ℕ) (samples : List α) (k : ℕ) :
    ops.rrRootsOfSamples q samples [] k = some [] := by
  simp [rrRootsOfSamples]

private theorem rrLevelsOfSamples_invariants (ops : FieldOps α) (q : ℕ) (samples : List α)
    {Q : List (List α)} {m : ℕ} {P₁ P₂ : α → Prop} (hnorm : ∀ a, P₁ (ops.norm a))
    (hadd : ∀ u v, P₂ (ops.add u v)) (hQ : ∀ r ∈ Q, r.length ≤ m ∧ ∀ a ∈ r, P₂ a)
    {s : ℕ} {frontier : List (List α × List (List α))}
    (hsome : ops.rrLevelsOfSamples q samples Q s = some frontier) :
    frontier.length ≤ Q.length ∧
      ∀ p ∈ frontier, p.1.length = s ∧ (∀ β ∈ p.1, P₁ β) ∧ p.2.length ≤ Q.length ∧
        ∀ r ∈ p.2, r.length ≤ m + s * Q.length ∧ ∀ a ∈ r, P₂ a := by
  induction s generalizing frontier with
  | zero =>
    rw [rrLevelsOfSamples_zero, Option.some.injEq] at hsome
    subst hsome
    by_cases hz : ops.bivIsZero Q = true
    · simp [hz]
    · have hQpos : 1 ≤ Q.length := by
        cases Q with
        | nil => simp [bivIsZero] at hz
        | cons _ _ => simp
      rw [ite_eq_right hz]
      simp only [List.length_singleton, hQpos, true_and, List.mem_singleton, forall_eq,
        List.length_nil, List.not_mem_nil, false_implies, implies_true, zero_mul, add_zero]
      exact ⟨by simp [stripX], rows_stripX ops Q hQ⟩
  | succ s ih =>
    rw [rrLevelsOfSamples_succ] at hsome
    cases hprev : ops.rrLevelsOfSamples q samples Q s with
    | none => simp [hprev] at hsome
    | some L =>
      rw [hprev, Option.bind_some] at hsome
      cases hstep : ops.rrStepOfSamples q samples L with
      | none => simp [hstep] at hsome
      | some next =>
        rw [hstep, Option.bind_some] at hsome
        split_ifs at hsome with hlen
        injection hsome with hfr
        subst hfr
        obtain ⟨_, hL⟩ := ih hprev
        obtain ⟨hne, hnext_eq⟩ := (rrStepOfSamples_eq_some_iff ops q samples L next).mp hstep
        refine ⟨hlen, fun p' hp' => ?_⟩
        rw [hnext_eq, List.mem_flatMap] at hp'
        obtain ⟨p, hp, hp'mem⟩ := hp'
        obtain ⟨roots, hcz⟩ := Option.ne_none_iff_exists'.mp (hne p hp)
        rw [hcz, Option.getD_some, List.mem_map] at hp'mem
        obtain ⟨β, hβ, rfl⟩ := hp'mem
        obtain ⟨h1, h2, h3, h4⟩ := hL p hp
        obtain ⟨h5, h6⟩ := rows_shiftY ops β hadd fun r hr => (h4 r hr).1
        refine ⟨by simp [h1], fun b hb => (List.mem_append.mp hb).elim (h2 b) fun hb =>
          List.mem_singleton.mp hb ▸ ops.mem_czRootsOfSamples_closed hnorm _ _ _ _ hcz hβ,
          by simpa [stripX, h5] using h3, fun r hr => ?_⟩
        obtain ⟨hr1, hr2⟩ := rows_stripX ops _ h6 r hr
        exact ⟨by rw [add_one_mul]; omega, hr2⟩

/-- Unconditional frontier-width bound: every `some frontier` returned by `ops.rrLevelsOfSamples`
has length at most `Q.length`. -/
theorem length_rrLevelsOfSamples_le (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) (k : ℕ) {frontier : List (List α × List (List α))}
    (hsome : ops.rrLevelsOfSamples q samples Q k = some frontier) :
    frontier.length ≤ Q.length :=
  (rrLevelsOfSamples_invariants ops q samples (m := (Q.map List.length).sum)
    (P₁ := fun _ => True) (P₂ := fun _ => True) (fun _ => trivial) (fun _ _ => trivial)
    (fun _ hr => ⟨List.le_sum_of_mem (List.mem_map_of_mem hr), fun _ _ => trivial⟩) hsome).1

/-- Unconditional output-count bound: every `some roots` returned by `ops.rrRootsOfSamples` has
at most `Q.length` rows. -/
theorem length_rrRootsOfSamples_le_rows (ops : FieldOps α) (q : ℕ) (samples : List α)
    (Q : List (List α)) (k : ℕ) {roots : List (List α)}
    (hsome : ops.rrRootsOfSamples q samples Q k = some roots) :
    roots.length ≤ Q.length := by
  rw [rrRootsOfSamples, Option.map_eq_some_iff] at hsome
  obtain ⟨frontier, hfr, rfl⟩ := hsome
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (ops.length_rrLevelsOfSamples_le q samples Q k hfr)

/-- Every root row in `some roots` returned by `ops.rrRootsOfSamples` has length `k` and entries
satisfying any predicate closed under `ops.norm`. -/
theorem mem_rrRootsOfSamples_closed (ops : FieldOps α) {P : α → Prop}
    (hnorm : ∀ a, P (ops.norm a)) (q : ℕ) (samples : List α) (Q : List (List α)) (k : ℕ)
    {roots : List (List α)} (hsome : ops.rrRootsOfSamples q samples Q k = some roots)
    {cs : List α} (hcs : cs ∈ roots) :
    cs.length = k ∧ ∀ a ∈ cs, P a := by
  rw [rrRootsOfSamples, Option.map_eq_some_iff] at hsome
  obtain ⟨frontier, hfr, rfl⟩ := hsome
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcs
  obtain ⟨h1, h2, _, _⟩ := (rrLevelsOfSamples_invariants ops q samples
    (m := (Q.map List.length).sum) (P₁ := P) (P₂ := fun _ => True) hnorm (fun _ _ => trivial)
    (fun _ hr => ⟨List.le_sum_of_mem (List.mem_map_of_mem hr), fun _ _ => trivial⟩) hfr).2 p
    (List.mem_filter.mp hp).1
  exact ⟨h1, h2⟩

end Structural

/-! ### Algebraic correspondence, zero-error exactness, and splitting criterion -/

namespace Lawful

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
variable {ops : FieldOps α} {toField : α → F} {q₀ : ℕ}

/-- When `Q` decodes to the zero bivariate polynomial, `ops.rrLevelsOfSamples` always returns
`some []`. -/
theorem rrLevelsOfSamples_eq_some_nil_of_zero (h : ops.Lawful toField q₀) (q : ℕ)
    (samples : List α) {Q : List (List α)} (hQ : bivariateOfCoeffs toField Q = 0) (k : ℕ) :
    ops.rrLevelsOfSamples q samples Q k = some [] :=
  rrLevelsOfSamples_eq_some_nil_of_bivIsZero ops q samples ((h.bivIsZero_eq_true_iff Q).mpr hQ) k

/-- When `Q` decodes to the zero bivariate polynomial, `ops.rrRootsOfSamples` always returns
`some []`. -/
theorem rrRootsOfSamples_eq_some_nil_of_zero (h : ops.Lawful toField q₀) (q : ℕ)
    (samples : List α) {Q : List (List α)} (hQ : bivariateOfCoeffs toField Q = 0) (k : ℕ) :
    ops.rrRootsOfSamples q samples Q k = some [] := by
  simp [rrRootsOfSamples, h.rrLevelsOfSamples_eq_some_nil_of_zero q samples hQ k]

private theorem rrStepOfSamples_perm [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {enumF : List F} (hnodup : enumF.Nodup) (hfull : ∀ β : F, β ∈ enumF)
    {samples : List α} {L next : List (List α × List (List α))}
    {L_F : List (List F × F[X][Y])}
    (hL_perm : (L.map fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)).Perm L_F)
    (hL_ne : ∀ u ∈ L_F, Cslib.Code.RothRuckenstein.evalZeroPoly u.2 ≠ 0)
    (hstep : ops.rrStepOfSamples (Fintype.card F) samples L = some next) :
    (next.map fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)).Perm
      (L_F.flatMap fun u =>
        (enumF.filter fun β =>
          decide ((Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval β = 0)).map fun β =>
          (u.1 ++ [β], Cslib.Code.RothRuckenstein.stripX
            (Cslib.Code.RothRuckenstein.shiftY u.2 β))) := by
  let mapN : List α × List (List α) → List F × F[X][Y] :=
    fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)
  let expandF : List F × F[X][Y] → List (List F × F[X][Y]) := fun u =>
    (enumF.filter fun β =>
      decide ((Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval β = 0)).map fun β =>
      (u.1 ++ [β], Cslib.Code.RothRuckenstein.stripX (Cslib.Code.RothRuckenstein.shiftY u.2 β))
  obtain ⟨hne, hnext_eq⟩ :=
    (rrStepOfSamples_eq_some_iff ops (Fintype.card F) samples L next).mp hstep
  rw [hnext_eq, List.map_flatMap]
  have hcongr : ∀ p ∈ L,
      ((((ops.czRootsOfSamples (Fintype.card F) samples (ops.evalZeroPoly p.2)).getD []).map
        fun β => (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))).map mapN).Perm
        (expandF (mapN p)) := by
    intro p hp
    obtain ⟨roots, hcz⟩ := Option.ne_none_iff_exists'.mp (hne p hp)
    have hpe : ofCoeffList ((ops.evalZeroPoly p.2).map toField) ≠ 0 := by
      rw [h.toRingLawful.ofCoeffList_evalZeroPoly]
      exact hL_ne (mapN p) (hL_perm.mem_iff.mp (List.mem_map_of_mem hp))
    obtain ⟨hr_nd, hr_iff⟩ := h.czRootsOfSamples_spec hpe hcz
    have hroots_perm : (roots.map toField).Perm
        (enumF.filter fun β =>
          decide ((Cslib.Code.RothRuckenstein.evalZeroPoly (mapN p).2).eval β = 0)) := by
      rw [List.perm_ext_iff_of_nodup hr_nd (hnodup.filter _)]
      intro r
      rw [hr_iff r, h.toRingLawful.ofCoeffList_evalZeroPoly, List.mem_filter,
        decide_eq_true_eq, iff_and_self]
      exact fun _ => hfull r
    have hmap_eq : (roots.map fun β => (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))).map mapN =
        (roots.map toField).map fun β =>
          ((mapN p).1 ++ [β], Cslib.Code.RothRuckenstein.stripX
            (Cslib.Code.RothRuckenstein.shiftY (mapN p).2 β)) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun β _ => ?_
      simp only [Function.comp_apply, mapN, List.map_append, List.map_singleton,
        h.bivariateOfCoeffs_stripX, h.toRingLawful.bivariateOfCoeffs_shiftY]
    rw [hcz, Option.getD_some, hmap_eq]
    exact hroots_perm.map _
  exact (List.Perm.flatMap_left L hcongr).trans (by
    rw [← List.flatMap_map]
    exact List.Perm.flatMap_right expandF hL_perm)

/-- **Exact frontier correspondence (up to permutation)**: whenever
`ops.rrLevelsOfSamples (Fintype.card F) samples Q s = some frontier`, the decoded frontier is a
permutation of `Cslib.Code.RothRuckenstein.rrLevels enumF (bivariateOfCoeffs toField Q) s` for
any duplicate-free exhaustive enumeration `enumF` of `F`. -/
theorem rrLevelsOfSamples_perm [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {enumF : List F} (hnodup : enumF.Nodup) (hfull : ∀ β : F, β ∈ enumF)
    {samples : List α} {Q : List (List α)} {s : ℕ}
    {frontier : List (List α × List (List α))}
    (hsome : ops.rrLevelsOfSamples (Fintype.card F) samples Q s = some frontier) :
    (frontier.map fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)).Perm
      (Cslib.Code.RothRuckenstein.rrLevels enumF (bivariateOfCoeffs toField Q) s) := by
  by_cases hQ : bivariateOfCoeffs toField Q = 0
  · have hnil := h.rrLevelsOfSamples_eq_some_nil_of_zero (Fintype.card F) samples hQ s
    rw [hnil, Option.some.injEq] at hsome
    subst hsome
    rw [List.map_nil, hQ, Cslib.Code.RothRuckenstein.rrLevels_zero_poly]
  induction s generalizing frontier with
  | zero =>
    rw [rrLevelsOfSamples_zero, Option.some.injEq] at hsome
    subst hsome
    have hnz : ops.bivIsZero Q ≠ true := fun ht => hQ ((h.bivIsZero_eq_true_iff Q).mp ht)
    rw [ite_eq_right hnz, Cslib.Code.RothRuckenstein.rrLevels_zero, ite_eq_right hQ,
      List.map_singleton, List.map_nil, h.bivariateOfCoeffs_stripX Q]
  | succ s ih =>
    rw [rrLevelsOfSamples_succ] at hsome
    cases hprev : ops.rrLevelsOfSamples (Fintype.card F) samples Q s with
    | none => simp [hprev] at hsome
    | some L =>
      rw [hprev, Option.bind_some] at hsome
      cases hstep : ops.rrStepOfSamples (Fintype.card F) samples L with
      | none => simp [hstep] at hsome
      | some next =>
        rw [hstep, Option.bind_some] at hsome
        split_ifs at hsome
        injection hsome with hfr
        subst hfr
        rw [Cslib.Code.RothRuckenstein.rrLevels_succ]
        exact h.rrStepOfSamples_perm hnodup hfull (ih hprev)
          (Cslib.Code.RothRuckenstein.rrLevels_degree_inv hnodup _ s).1 hstep

/-- **Exact root-list correspondence (up to permutation)**: whenever
`ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots`, the decoded root list is a
permutation of `Cslib.Code.RothRuckenstein.rrRoots enumF (bivariateOfCoeffs toField Q) k`. -/
theorem rrRootsOfSamples_perm [Fintype F] [DecidableEq F] (h : ops.Lawful toField q₀)
    {enumF : List F} (hnodup : enumF.Nodup) (hfull : ∀ β : F, β ∈ enumF)
    {samples : List α} {Q : List (List α)} {k : ℕ} {roots : List (List α)}
    (hsome : ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots) :
    (roots.map (List.map toField)).Perm
      (Cslib.Code.RothRuckenstein.rrRoots enumF (bivariateOfCoeffs toField Q) k) := by
  rw [rrRootsOfSamples, Option.map_eq_some_iff] at hsome
  obtain ⟨frontier, hfr, rfl⟩ := hsome
  rw [h.map_filter_rowIsZero_fst frontier, Cslib.Code.RothRuckenstein.rrRoots_eq]
  exact ((h.rrLevelsOfSamples_perm hnodup hfull hfr).filter _).map Prod.fst

/-- Output list-size bound: any `some roots` returned by `ops.rrRootsOfSamples` over a finite field
`F` contains at most `(bivariateOfCoeffs toField Q).natDegree` candidate roots. -/
theorem length_rrRootsOfSamples_le [Fintype F] (h : ops.Lawful toField q₀)
    {samples : List α} {Q : List (List α)} {k : ℕ} {roots : List (List α)}
    (hsome : ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots) :
    roots.length ≤ (bivariateOfCoeffs toField Q).natDegree := by
  classical
  have hperm := h.rrRootsOfSamples_perm (Finset.nodup_toList (Finset.univ : Finset F))
    (fun β => Finset.mem_toList.mpr (Finset.mem_univ β)) hsome
  rw [← List.length_map (f := List.map toField), hperm.length_eq]
  exact Cslib.Code.RothRuckenstein.length_rrRoots_le (Finset.nodup_toList _) _ k

/-- **Unconditional zero-error soundness**: every `cs ∈ roots` returned in `some roots` by
`ops.rrRootsOfSamples` has length `k` and decodes to a univariate polynomial `P` of degree `< k`
satisfying `(bivariateOfCoeffs toField Q).eval P = 0`. -/
theorem eval_eq_zero_of_mem_rrRootsOfSamples [Fintype F] (h : ops.Lawful toField q₀)
    {samples : List α} {Q : List (List α)} {k : ℕ} {roots : List (List α)}
    (hsome : ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots)
    {cs : List α} (hcs : cs ∈ roots) :
    cs.length = k ∧
      (ofCoeffList (cs.map toField)).degree < k ∧
      (bivariateOfCoeffs toField Q).eval (ofCoeffList (cs.map toField)) = 0 := by
  classical
  have hperm := h.rrRootsOfSamples_perm (Finset.nodup_toList (Finset.univ : Finset F))
    (fun β => Finset.mem_toList.mpr (Finset.mem_univ β)) hsome
  have hmem := hperm.mem_iff.mp (List.mem_map_of_mem hcs)
  obtain ⟨hlen, heval⟩ := Cslib.Code.RothRuckenstein.eval_eq_zero_of_mem_rrRoots hmem
  rw [List.length_map] at hlen
  exact ⟨hlen, (degree_ofCoeffList_lt _).trans_le (by rw [List.length_map, hlen]), heval⟩

/-- **Zero-error exactness and duplicate-freeness** of `FieldOps.rrRootsOfSamples`: whenever
`ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots` for a nonzero bivariate
polynomial `Q`, `roots` decodes without duplicates to length-`k` rows representing the exact set of
all univariate polynomials `P : F[X]` of degree `< k` with `(bivariateOfCoeffs toField Q).eval P =
0`. -/
theorem rrRootsOfSamples_spec [Fintype F] (h : ops.Lawful toField q₀)
    {samples : List α} {Q : List (List α)} {k : ℕ} {roots : List (List α)}
    (hQ : bivariateOfCoeffs toField Q ≠ 0)
    (hsome : ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots) :
    (roots.map (List.map toField)).Nodup ∧
      (∀ cs ∈ roots, cs.length = k) ∧
      ∀ P : F[X], P ∈ roots.map (fun cs => ofCoeffList (cs.map toField)) ↔
        P.degree < k ∧ (bivariateOfCoeffs toField Q).eval P = 0 := by
  classical
  set enumF : List F := (Finset.univ : Finset F).toList
  have hnd : enumF.Nodup := Finset.nodup_toList _
  have hfull : ∀ β : F, β ∈ enumF := fun β => Finset.mem_toList.mpr (Finset.mem_univ β)
  have hperm := h.rrRootsOfSamples_perm hnd hfull hsome
  refine ⟨hperm.nodup_iff.mpr (Cslib.Code.RothRuckenstein.nodup_rrRoots hnd _ k),
    fun cs hcs => (h.eval_eq_zero_of_mem_rrRootsOfSamples hsome hcs).1, fun P => ⟨?_, ?_⟩⟩
  · intro hP
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hP
    exact (h.eval_eq_zero_of_mem_rrRootsOfSamples hsome hcs).2
  · rintro ⟨hP_deg, hP_eval⟩
    have hmemF : (List.ofFn fun i : Fin k => P.coeff i.val) ∈
        Cslib.Code.RothRuckenstein.rrRoots enumF (bivariateOfCoeffs toField Q) k := by
      rw [Cslib.Code.RothRuckenstein.mem_rrRoots_iff hfull hQ, List.length_ofFn]
      refine ⟨rfl, ?_⟩
      rwa [← coeffsBelow_eq_ofFn, ofCoeffList_coeffsBelow_of_degree_lt hP_deg]
    obtain ⟨cs, hcs, hcs_eq⟩ := List.mem_map.mp (hperm.mem_iff.mpr hmemF)
    refine List.mem_map.mpr ⟨cs, hcs, ?_⟩
    rw [hcs_eq, ← coeffsBelow_eq_ofFn, ofCoeffList_coeffsBelow_of_degree_lt hP_deg]

private theorem rrLevelsOfSamples_ne_none_of_separates [Fintype F] [DecidableEq F]
    (h : ops.Lawful toField q₀) {samples : List α} {Q : List (List α)} {k : ℕ}
    (hsep : ∀ s < k,
      ∀ u ∈ Cslib.Code.RothRuckenstein.rrLevels (Finset.univ : Finset F).toList
        (bivariateOfCoeffs toField Q) s,
      ∀ r₁ r₂ : F, (Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval r₁ = 0 →
        (Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval r₂ = 0 → r₁ ≠ r₂ →
        ∃ a ∈ samples, CZSeparates (Fintype.card F) (toField a) r₁ r₂) :
    ops.rrLevelsOfSamples (Fintype.card F) samples Q k ≠ none := by
  by_cases hQ : bivariateOfCoeffs toField Q = 0
  · simp [h.rrLevelsOfSamples_eq_some_nil_of_zero (Fintype.card F) samples hQ k]
  set enumF : List F := (Finset.univ : Finset F).toList
  have hnd : enumF.Nodup := Finset.nodup_toList _
  have hfull : ∀ β : F, β ∈ enumF := fun β => Finset.mem_toList.mpr (Finset.mem_univ β)
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev_ne := ih fun s hs => hsep s (Nat.lt_succ_of_lt hs)
    obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hprev_ne
    have hL_perm := h.rrLevelsOfSamples_perm hnd hfull hL
    have hstep_ne : ops.rrStepOfSamples (Fintype.card F) samples L ≠ none := by
      rw [ne_eq, rrStepOfSamples_eq_none_iff]
      rintro ⟨p, hp, hnone⟩
      have hmem : (p.1.map toField, bivariateOfCoeffs toField p.2) ∈
          Cslib.Code.RothRuckenstein.rrLevels enumF (bivariateOfCoeffs toField Q) k :=
        hL_perm.mem_iff.mp (List.mem_map_of_mem hp)
      exact h.czRootsOfSamples_ne_none_of_separates (fun r₁ r₂ hr₁ hr₂ hne => by
        rw [h.toRingLawful.ofCoeffList_evalZeroPoly] at hr₁ hr₂
        exact hsep k (Nat.lt_succ_self k) _ hmem r₁ r₂ hr₁ hr₂ hne) hnone
    obtain ⟨next, hnext⟩ := Option.ne_none_iff_exists'.mp hstep_ne
    have hnext_perm := h.rrStepOfSamples_perm hnd hfull hL_perm
      (Cslib.Code.RothRuckenstein.rrLevels_degree_inv hnd _ k).1 hnext
    have hlen : next.length ≤ Q.length := by
      rw [← List.length_map (f := fun p => (p.1.map toField, bivariateOfCoeffs toField p.2)),
        hnext_perm.length_eq, ← Cslib.Code.RothRuckenstein.rrLevels_succ]
      exact ((Cslib.Code.RothRuckenstein.length_rrLevels_le hnd _ (Nat.succ_pos k)).trans
        (natDegree_bivariateOfCoeffs_le toField Q)).trans (Nat.sub_le _ _)
    rw [rrLevelsOfSamples_succ, hL, Option.bind_some, hnext, Option.bind_some, ite_eq_left hlen]
    simp

/-- **Tree-wide deterministic splitting criterion**: if `samples` separates every pair of distinct
roots of every univariate slice `evalZeroPoly u.2` across levels `s < k` of the exact
Roth-Ruckenstein tree for `Q`, then `ops.rrRootsOfSamples (Fintype.card F) samples Q k` succeeds
(`≠ none`). -/
theorem rrRootsOfSamples_ne_none_of_separates [Fintype F] [DecidableEq F]
    (h : ops.Lawful toField q₀) {samples : List α} {Q : List (List α)} {k : ℕ}
    (hsep : ∀ s < k,
      ∀ u ∈ Cslib.Code.RothRuckenstein.rrLevels (Finset.univ : Finset F).toList
        (bivariateOfCoeffs toField Q) s,
      ∀ r₁ r₂ : F, (Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval r₁ = 0 →
        (Cslib.Code.RothRuckenstein.evalZeroPoly u.2).eval r₂ = 0 → r₁ ≠ r₂ →
        ∃ a ∈ samples, CZSeparates (Fintype.card F) (toField a) r₁ r₂) :
    ops.rrRootsOfSamples (Fintype.card F) samples Q k ≠ none := by
  obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp (h.rrLevelsOfSamples_ne_none_of_separates hsep)
  simp [rrRootsOfSamples, hL]

/-- **Characteristic-2 deterministic `F₂`-basis completeness** for `FieldOps.rrRootsOfSamples`:
over any finite field `F` of characteristic `2`, any sample list whose decoded elements span `F`
over `ZMod 2` causes `ops.rrRootsOfSamples (Fintype.card F) samples Q k` to return `some roots`
containing the exact duplicate-free list of length-`k` coefficient rows of all degree-`< k` roots
of every nonzero bivariate polynomial `Q`. -/
theorem rrRootsOfSamples_charTwo_of_span_eq_top [Fintype F] [Algebra (ZMod 2) F]
    (h : ops.Lawful toField q₀) {samples : List α} {Q : List (List α)} {k : ℕ}
    (hspan : Submodule.span (ZMod 2) {x : F | ∃ a ∈ samples, toField a = x} = ⊤)
    (hQ : bivariateOfCoeffs toField Q ≠ 0) :
    ∃ roots, ops.rrRootsOfSamples (Fintype.card F) samples Q k = some roots ∧
      (roots.map (List.map toField)).Nodup ∧
      (∀ cs ∈ roots, cs.length = k) ∧
      ∀ P : F[X], P ∈ roots.map (fun cs => ofCoeffList (cs.map toField)) ↔
        P.degree < k ∧ (bivariateOfCoeffs toField Q).eval P = 0 := by
  classical
  have hne : ops.rrRootsOfSamples (Fintype.card F) samples Q k ≠ none :=
    h.rrRootsOfSamples_ne_none_of_separates fun _ _ _ _ r₁ r₂ _ _ hr => by
      obtain ⟨x, ⟨a, ha, rfl⟩, hsep⟩ := czSeparates_of_span_eq_top_charTwo hspan hr
      exact ⟨a, ha, hsep⟩
  obtain ⟨roots, hsome⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨roots, hsome, h.rrRootsOfSamples_spec hQ hsome⟩

end Lawful

/-! ### Unconditional polynomial-time certificates (binary field cardinality `q : encNat`) -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α}
variable {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}

private theorem rrStepOfSamples_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {samples : γ → List α}
    {frontier : γ → List (List α × List (List α))}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hsamples : ComputableInPolyTime samples encIn (encList encα))
    (hfrontier : ComputableInPolyTime frontier encIn (encRRFrontier encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).rrStepOfSamples (q x) (samples x) (frontier x))
      encIn (encSilentOption (encRRFrontier encα)) := by
  unfold FieldOps.rrStepOfSamples
  polytime

attribute [local fun_prop] rrStepOfSamples_pt

private abbrev rrLevelsOfSamplesSize (E k b : ℕ) : ℕ :=
  E * (2 * (2 * (k * (2 * (b + E) + 1)) +
    E * (2 * ((E + k * E) * (2 * (b + E) + 1)) + 1) + 2) + 1) + 1

private theorem encOption_rrLevelsOfSamples_le [DecidableEq α] {ops : FieldOps α} {q : ℕ}
    {samples : List α} {Q : List (List α)} {b k i : ℕ}
    (hnorm : ∀ a, (encα (ops.norm a)).length ≤ b)
    (hadd : ∀ u v, (encα (ops.add u v)).length ≤ b) (hi : i ≤ k) :
    (encSilentOption (encRRFrontier encα) (ops.rrLevelsOfSamples q samples Q i)).length ≤
      rrLevelsOfSamplesSize (encCoeffTable encα Q).length k b := by
  obtain ⟨hQlen, hQrows⟩ := encCoeffTable_bounds (encα := encα) Q
  refine length_encOption_le (encRRFrontier encα) fun frontier hsome => ?_
  obtain ⟨hlen, hnodes⟩ := rrLevelsOfSamples_invariants ops q samples
    (m := (encCoeffTable encα Q).length)
    (P₁ := fun a => (encα a).length ≤ b + (encCoeffTable encα Q).length)
    (P₂ := fun a => (encα a).length ≤ b + (encCoeffTable encα Q).length)
    (fun a => (hnorm a).trans (Nat.le_add_right _ _))
    (fun u v => (hadd u v).trans (Nat.le_add_right _ _))
    (fun r hr => ⟨(hQrows r hr).1, fun a ha => ((hQrows r hr).2 a ha).trans (Nat.le_add_left _ _)⟩)
    hsome
  refine length_encList_le_mul _ (hlen.trans hQlen) fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hnodes p hp
  have hp1 := length_encList_le_mul encα (h1.trans_le hi) h2
  have hp2 := length_encCoeffTable_le (h3.trans hQlen) fun r hr =>
    ⟨(h4 r hr).1.trans (Nat.add_le_add_left (Nat.mul_le_mul hi hQlen) _), (h4 r hr).2⟩
  enc_len

/-- Unconditional compositional polynomial-time certificate for `FieldOps.rrLevelsOfSamples` in
binary field cardinality `q : encNat`, unary level count `k : encUnary`, and coefficient table
`Q : encCoeffTable encα`. -/
theorem rrLevelsOfSamples [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {samples : γ → List α} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hsamples : ComputableInPolyTime samples encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).rrLevelsOfSamples (q x) (samples x) (Q x) (k x))
      encIn (encSilentOption (encRRFrontier encα)) := by
  obtain ⟨B, hB, hnorm_le, hadd_le, _, _⟩ := h.elemBound
  exact iterateWith (encPar := encIn) (par := id) (count := k)
    (init := fun x =>
      some (if (ops (s x)).bivIsZero (Q x) then [] else [([], (ops (s x)).stripX (Q x))]))
    (step := fun x acc =>
      acc.bind fun frontier =>
        ((ops (s x)).rrStepOfSamples (q x) (samples x) frontier).bind fun next =>
          if next.length ≤ (Q x).length then some next else none)
    id' hk (by polytime) (by polytime)
    (bound := fun x => rrLevelsOfSamplesSize (encCoeffTable encα (Q x)).length (k x) (B (s x)))
    (by
      have := hB.comp hs.polyBounded_length
      dsimp only [rrLevelsOfSamplesSize]
      growth_poly)
    fun x i hi => encOption_rrLevelsOfSamples_le (hnorm_le (s x)) (hadd_le (s x)) hi

/-- Unconditional compositional polynomial-time certificate for `FieldOps.rrRootsOfSamples` in
binary field cardinality `q : encNat`, unary coefficient bound `k : encUnary`, and coefficient
table `Q : encCoeffTable encα`. -/
@[fun_prop]
theorem rrRootsOfSamples [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {samples : γ → List α} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hq : ComputableInPolyTime q encIn encNat)
    (hsamples : ComputableInPolyTime samples encIn (encList encα))
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).rrRootsOfSamples (q x) (samples x) (Q x) (k x))
      encIn (encSilentOption (encCoeffTable encα)) := by
  have hlev := h.rrLevelsOfSamples hs hq hsamples hQ hk
  unfold FieldOps.rrRootsOfSamples
  polytime

end IsPolyTime

/-! ### Binary-prime strict PPT bivariate root finding over `ZMod p` -/

section ZModBinPPT

/-- Randomized binary-prime Cantor-Zassenhaus Roth-Ruckenstein bivariate root finder over `ZMod p`
using `FieldOps.zmodBinOps p`. Draws one shared list of `rounds` independent approximately uniform
residues modulo `p` from `ProbComp.sampleModNat (Nat.log 2 p + 5) p` and runs the deterministic
zero-error bivariate root finder `FieldOps.rrRootsOfSamples p`. -/
@[expose] noncomputable def zmodBinOpsRRRootsCZ (p rounds : ℕ) (Q : List (List ℕ)) (k : ℕ) :
    ProbComp (Option (List (List ℕ))) :=
  (fun samples => (zmodBinOps p).rrRootsOfSamples p samples Q k) <$>
    OracleComp.replicate rounds (ProbComp.sampleModNat (Nat.log 2 p + 5) p)

/-- Uniform strict PPT certificate for `zmodBinOpsRRRootsCZ` with binary prime modulus `p : encNat`,
unary round count `rounds : encUnary`, binary coefficient table `Q : encCoeffTable encNat`, and
unary degree bound `k : encUnary`. -/
@[fun_prop]
theorem isPPTOn_zmodBinOpsRRRootsCZ {γ : Type} {encIn : γ ↪ List Bool}
    {p rounds k : γ → ℕ} {Q : γ → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encNat)
    (hrounds : ComputableInPolyTime rounds encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encNat))
    (hk : ComputableInPolyTime k encIn encUnary) :
    IsPPTOn encIn (encSilentOption (encCoeffTable encNat))
      (fun x => zmodBinOpsRRRootsCZ (p x) (rounds x) (Q x) (k x)) := by
  have hw : ComputableInPolyTime (fun x => Nat.log 2 (p x) + 5) encIn encUnary := by polytime
  have hrep := (isPPTOn_sampleModNat hw hp).replicate hrounds
  exact hrep.map_with
    (f := fun x samples => (zmodBinOps (p x)).rrRootsOfSamples (p x) samples (Q x) (k x))
    (zmodBinOps_isPolyTime.rrRootsOfSamples
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))

/-- **Unconditional zero-error soundness** of `zmodBinOpsRRRootsCZ`: every `some roots` in the
support has at most `(bivariateOfCoeffs Nat.cast Q).natDegree` rows, and every `cs ∈ roots` has
length `k` and decodes to a degree-`< k` root of `Q`. -/
theorem zmodBinOpsRRRootsCZ_sound {p : ℕ} [Fact p.Prime] (rounds : ℕ)
    {Q : List (List ℕ)} {k : ℕ} {roots : List (List ℕ)}
    (hmem : some roots ∈ (ProbComp.eval (zmodBinOpsRRRootsCZ p rounds Q k)).support) :
    roots.length ≤ (bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q).natDegree ∧
      ∀ cs ∈ roots, cs.length = k ∧
        (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))).degree < k ∧
        (bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q).eval
          (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) = 0 := by
  rw [zmodBinOpsRRRootsCZ, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨samples, _, hsome⟩ := hmem
  have hsome' : (zmodBinOps p).rrRootsOfSamples (Fintype.card (ZMod p)) samples Q k = some roots :=
    by simpa [ZMod.card] using hsome
  exact ⟨(zmodBinOps_lawful (p := p)).length_rrRootsOfSamples_le hsome',
    fun _ hcs => (zmodBinOps_lawful (p := p)).eval_eq_zero_of_mem_rrRootsOfSamples hsome' hcs⟩

/-- **Zero-error exactness** of `zmodBinOpsRRRootsCZ`: every `some roots` in the support decodes
without duplicates to length-`k` rows representing the exact set of all degree-`< k` roots of every
nonzero bivariate polynomial `Q` over `ZMod p`. -/
theorem zmodBinOpsRRRootsCZ_spec {p : ℕ} [Fact p.Prime] (rounds : ℕ)
    {Q : List (List ℕ)} {k : ℕ} {roots : List (List ℕ)}
    (hQ : bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q ≠ 0)
    (hmem : some roots ∈ (ProbComp.eval (zmodBinOpsRRRootsCZ p rounds Q k)).support) :
    (roots.map (List.map (Nat.cast : ℕ → ZMod p))).Nodup ∧
      (∀ cs ∈ roots, cs.length = k) ∧
      ∀ P : (ZMod p)[X], P ∈ roots.map (fun cs => ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))) ↔
        P.degree < k ∧ (bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q).eval P = 0 := by
  rw [zmodBinOpsRRRootsCZ, ProbComp.eval_map, PMF.mem_support_map_iff] at hmem
  obtain ⟨samples, _, hsome⟩ := hmem
  exact (zmodBinOps_lawful (p := p)).rrRootsOfSamples_spec hQ (by simpa [ZMod.card] using hsome)

private noncomputable def rrTreeBadPairs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (QF : F[X][Y]) (k : ℕ) : Finset (F × F) :=
  (Finset.range k).biUnion fun s =>
    let Ls := Cslib.Code.RothRuckenstein.rrLevels (Finset.univ : Finset F).toList QF s
    (Finset.univ : Finset (Fin Ls.length)).biUnion fun i =>
      (Finset.univ.filter fun r : F =>
        (Cslib.Code.RothRuckenstein.evalZeroPoly Ls[i].2).eval r = 0).offDiag

private theorem card_rrTreeBadPairs_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {QF : F[X][Y]} {d : ℕ} (hdeg : QF.natDegree ≤ d) (k : ℕ) :
    (rrTreeBadPairs QF k).card ≤ k * d ^ 2 := by
  refine Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ => d ^ 2) fun s _ => ?_).trans (by simp)
  set Ls := Cslib.Code.RothRuckenstein.rrLevels (Finset.univ : Finset F).toList QF s
  obtain ⟨hne, hsum⟩ :=
    Cslib.Code.RothRuckenstein.rrLevels_degree_inv (Finset.nodup_toList _) QF s
  refine (Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun i _ => ?_).trans <|
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin Ls.length => (Cslib.Code.RothRuckenstein.evalZeroPoly Ls[i].2).natDegree)
      fun _ _ => Nat.zero_le _).trans ?_
  · set q := Cslib.Code.RothRuckenstein.evalZeroPoly Ls[i].2
    have hr : (Finset.univ.filter fun r : F => q.eval r = 0).card ≤ q.natDegree :=
      Polynomial.card_filter_eval_eq_zero_le (hne _ (List.getElem_mem i.isLt)) Finset.univ
    rw [Finset.offDiag_card]
    exact (Nat.sub_le _ _).trans (by simpa only [sq] using Nat.mul_le_mul hr hr)
  · rw [← List.sum_ofFn, show List.ofFn (fun i : Fin Ls.length =>
        (Cslib.Code.RothRuckenstein.evalZeroPoly Ls[i].2).natDegree) =
      Ls.map (fun u => (Cslib.Code.RothRuckenstein.evalZeroPoly u.2).natDegree) from
        List.ext_getElem (by simp) fun _ _ _ => by simp]
    exact Nat.pow_le_pow_left (hsum.trans hdeg) 2

/-- **Tree-wide failure-probability bound** of `zmodBinOpsRRRootsCZ`: for every prime `p`
(including `p = 2`) and every bivariate coefficient table `Q` over `ZMod p` of `Y`-degree at most
`d`, `zmodBinOpsRRRootsCZ p rounds Q k` returns `none` with probability at most
`k * d ^ 2 * (3 / 4) ^ rounds`. -/
theorem zmodBinOpsRRRootsCZ_none_le {p d : ℕ} [Fact p.Prime] (rounds : ℕ)
    (Q : List (List ℕ)) (k : ℕ)
    (hdeg : (bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q).natDegree ≤ d) :
    (ProbComp.eval (zmodBinOpsRRRootsCZ p rounds Q k)).toOuterMeasure {none} ≤
      (k * d ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ rounds := by
  classical
  set QF : (ZMod p)[X][Y] := bivariateOfCoeffs (Nat.cast : ℕ → ZMod p) Q
  rw [zmodBinOpsRRRootsCZ, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  set allPairs := rrTreeBadPairs QF k
  set ν := ProbComp.eval (OracleComp.replicate rounds (ProbComp.sampleModNat (Nat.log 2 p + 5) p))
  calc
    ν.toOuterMeasure ((fun samples => (zmodBinOps p).rrRootsOfSamples p samples Q k) ⁻¹' {none})
      ≤ ν.toOuterMeasure (⋃ ab ∈ (allPairs : Set (ZMod p × ZMod p)),
          {samples | ∀ a ∈ samples, ¬ CZSeparates p (a : ZMod p) ab.1 ab.2}) := by
        refine MeasureTheory.measure_mono fun samples hnone => ?_
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq, exists_prop, not_exists,
          not_and, not_forall, not_not] at hnot
        have hok := (zmodBinOps_lawful (p := p)).rrRootsOfSamples_ne_none_of_separates
          (samples := samples) (Q := Q) (k := k) fun s hs u hu r₁ r₂ hr₁ hr₂ hne => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
            have hmem : (r₁, r₂) ∈ allPairs := by
              simp only [allPairs, rrTreeBadPairs, Finset.mem_biUnion, Finset.mem_range,
                Finset.mem_univ, Finset.mem_offDiag, Finset.mem_filter, true_and]
              exact ⟨s, hs, ⟨i, hi⟩, hr₁, hr₂, hne⟩
            simpa only [ZMod.card] using hnot (r₁, r₂) hmem
        exact hok (by simpa [ZMod.card] using hnone)
    _ ≤ ∑ ab ∈ allPairs,
          ν.toOuterMeasure {samples | ∀ a ∈ samples, ¬ CZSeparates p (a : ZMod p) ab.1 ab.2} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _ab ∈ allPairs, ((3 : ℝ≥0∞) / 4) ^ rounds :=
        Finset.sum_le_sum fun ab hab => by
          simp only [allPairs, rrTreeBadPairs, Finset.mem_biUnion, Finset.mem_offDiag] at hab
          rcases hab with ⟨_, _, _, _, _, _, hne⟩
          exact toOuterMeasure_replicate_not_czSeparates_le rounds hne
    _ ≤ (k * d ^ 2 : ℝ≥0∞) * ((3 : ℝ≥0∞) / 4) ^ rounds := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_rrTreeBadPairs_le hdeg k

end ZModBinPPT

end Cslib.FieldOps
